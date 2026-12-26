import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311895646339))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552966797))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (leaf 44532435656719) (.fork (leaf 82209907429036952849072140) (leaf 88520417992841)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 7822230218758660702340))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233365) (leaf 84628054252200188107210772))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407060603027))))) (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 88521223397525) (leaf 121506572230805)) (.fork (leaf 121506572230797) (leaf 88521223348365)))) (.fork (.fork (leaf 121506840682637) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))) (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 1335331) (leaf 21442960056323))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 94019318472835))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528894275619)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 101716168335525))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104447402149) (.fork (leaf 101716705222823) (leaf 97318121824393))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104984289445) (leaf 128105521160357)))) (.fork (.fork (leaf 128105521225897) (.fork (leaf 128105521160329) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))))) (.fork (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 90067113590792198824411146))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147)))) (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 130303739125925))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 97318524510351) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 1466419))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 101716973740181))))) (.fork (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 101717107957927)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 68723570810909) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216607263) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 35738356260913)) (.fork (leaf 35738356162593) (leaf 70922862583857))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5302198343) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 6107521035))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62127843418129)) (.fork (leaf 62128917192721) (leaf 123709085556937)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8855378520966094717072) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605361344659) (leaf 51133264076821)) (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 134704738771141) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (leaf 1761367) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 136904298930389))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690034719) (.fork (leaf 69825498701855) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664186958) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 1843297))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 128108608643271))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 1925227) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735727) (leaf 140203773485231))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084202545) (.fork (leaf 62129856716849) (leaf 62129722695761))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251)))) (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))))) (.fork (.fork (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3178765))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3277077))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326229) (.fork (leaf 3277079) (leaf 3424537))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315)))) (.fork (.fork (leaf 3277083) (.fork (leaf 3359007) (leaf 3522847))) (.fork (.fork (leaf 3227941) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3162439))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3227993)) (.fork (leaf 3178845) (leaf 3195229))))) (.fork (.fork (.fork (leaf 3244381) (.fork (leaf 3277149) (leaf 3342685))) (.fork (.fork (leaf 3211615) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3391851) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3408241))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90119) (.fork (leaf 1138823) (leaf 9664782352))) (.fork (.fork (leaf 10201653272) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12080701492)))) (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1105999))) (.fork (.fork (leaf 16644104312) (leaf 16912539772)) (.fork (leaf 17046757502) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 12886040640) (leaf 15033524320)) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 95667175669776))) (.fork (.fork (leaf 102264245534736) (leaf 105562780467216)) (.fork (leaf 116557896908816) (leaf 123154966773776))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 139647641436176) (leaf 95667712540696))) (.fork (.fork (leaf 102264782405656) (leaf 105563317338136)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (.fork (leaf 139648178307096) (leaf 102265185058846))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 102266124582956))))) (.fork (.fork (.fork (leaf 139649520484396) (.fork (leaf 102266258800686) (leaf 105564793733166))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266661453876))) (.fork (.fork (leaf 105565196386356) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 138550545711156))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 105565599039546) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426)))) (.fork (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 139650862661696) (.fork (leaf 16912449615) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 125359358771296)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.upC 7 0 [6, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 17 2 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 2 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 45 5 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,5100638211,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,81369497767949,151738241945614,327691245096975,433244361363472,433247582588946,50583172648980,59379265671189,332092513292310,340888606314519,340889143185432,464034445496345,85771840229402,94567933251611,94568470122524,376077273894941,21208797214,19596021791,23354118176,27649085473,53959954467,62015639588,459649822396454,477242008440871,442056560644137,512428528144426,459649820430379,512430675628076,477242006474797,512426378563630,24427991087,398961164933269543421546545,58794086450,55033827379,63089512500,63086891061,34536232497912903700535,204529834561592,459650896138297,486040249208890,521224621297723,486039175204924,521223547293757,521227842523198,486039173369919,521223545458752,25503961154,29798928452,21206896710,477245766996039,490440443531336,477245765029961,490439904563274,208932176760907,204533591281740,208931637792845,490441517404238,490440978436175,244119770468432,512434434576465,543221297156178,512434432610387,525628574109780,525628572143701,525630184984662,521231599505495,525629646016600,31947657305,33021399130,31409672283,33021464669,31947067486,31946543199,31945494624,33020809313,33020285026,33019236451,26577834084,26576785509,22281818214,66311589991,67385331816,65774129257,65773604970,65772556395,67385397356,66311000173,66310475886,66309427311,67384742000,67384217713,67383169138,60941766771,60940718196,56645750901,302267762492004626020765814,274910391472247,266113224183928,266113223659641,266113222611066,274909317206139,274909316681852,274909315633277,257312835670142,257312834621567,257308539654272,556419732115585,547622564827266,547622564302979,547622563254404,556418657849477,556418657325190,556418656276615,538822176313480,538822175264905,538817880297610,279308438048907,266113761120396,266113760596109,279307900129422,560817778692239,547623101763728,547623101239441,547623100190866,560817241297043,560817240772756,560817239724181,543220758712470,543216463745175,279309511921816,274910928015513,274910927491226,279308974526619,279308974002332,560818852565149,556420268658846,556420268134559,560818315169952,560818314645665,3723878398533908715133967536291,2416744297419774144177620947108,295012731564574974149791910,27451673835331179581609,309522645737434884140306602,295005647204103767823323309,3367337155829698736959615799470,33588581533914097254983533853282482,251482546378130106297258164,25962752021863695240977312612389046,23909610725211147210937,4026765499,6174249148,36780085438,38390698176,40538181826,44833149124,4026896584,7248122058,11543089356,37853958350,38390829264,41612054738,45907022036,116561923903701,116561923379414,402469848453335,398071264547032,398071264022745,402469311058138,402469310533851,31289353326164871090396,33650536567599693697245,394124871286943072905269470,33945864629959086248159,200133935993056,186939257491681,472847183614178,481643276636387,468448598135012,481643813507301,481642737668326,508035851194599,516831944216808,503637265715433,25962752060549764190503219527389419,2337514919485463383937099796718,2476167837747515523381427867889,2525699946428766109927489310962,37635807919851809476852,111947714805,110876397815,473913975381508598435877115,494455678061052546466844925,2297839181240535331792960917759,22068380863841420033864592079065351,295012731600610359648588041,2060145022143449308805405741322,117296390357397353511685126152612004619517305622795,113021456653,116243075342,301056917940763964056211728,2416744296976998214624686018834,2060145021258005580073207730451,36750364204313750999319,295010370147117758516138265,85080409585223917500413821525277937946,278084965896596592349352220,30830500685095895032031022117589282,102286266659,113023684900,2436495720376259463441191375141,297423793991242605182685478,28042366043830084112680,229723062631056051436032297,102284431660,3773395991840173693419877044525,478750269027835068952154414,484784271504135513069195568,308304126367774272855937330,2525627403204806843238224007475,2198811231504886504404969623860,27747218134252147839286,2535609513438380717716632736055,37783417958417406103865,8600633083084024076584563507335486,308303240906006947791933762,470287788290532664729211204,20771653705709708188292620749050184,67797605706495997883648211980384342348,309522645683378482124132685,301055294375075096216506704,27009186215327559356756,70456386216624327301416111297609929048,102823268697,461828407236833154376339802,3763492480381354750471275680091,111948763484,301056475002715806500065630,20771653702081897369456455469699429,37783526058004213338471,102286004585,111950074218,4129922732009881355041239863659,102284038509,309522645737421677652578670,2535602259293131203978389131631,114095001969,3723878399419406515654096589170,2535609513438380746302056534387,2357267556681259363553881133428,1881880445346907620353327534453,3179184781543543384335481311609,2515715418195150098764623778172,2079960525695456527984223687037,309522645467170513758949758,297430878405763610013012353,2535609513438380695724521132420,2436495720376259463441191571845,2466273982050450724810612576646,308303240906033336071000455,37634654943360616010121,2535609513438380711117683921290,696981374102783336584288512231770889916812,3763492480381408740881655828877,302266581756288516842918286,309522645611314291016176015,37193104116044647141780,2476152119350389026202514788758,101212262807,85080896432399607344424866670119424409,4120019211105230444888229417370,301058836456188620449812892,2357267557714295065874019062173,24989077542822864908519858592584094,70456386216624323759461067773664432546,372358007887384040822149540,115170382246,2436495720376259463445487063463,461828554846790351815905705,30992789678531565930457468298039723,30506011840789780536677421982454188,479948568225676996370370990,101210689967,70457359891139638563532955323616924082,110873776563,3733781910583005487027845075381,116242682294,3773381483992360453135567294903,1938453072505124126963317885607733932200376,696982703574227489305465605738508566008249,308312981777792938081489338,2535607095586705433272448356795,3783299521304960605267365433789,114097164735,4209150892753042071183292895680,37635771961429442105794,253228318989209752806616308309103350217,3723877189608053071699988222410,101209379275,276871759909884336914338253,3723878398533908688737902825936,3763492480676610742045980365265,4248750463800889492696113746387,3773381488715303467134850044372,5709671416650001142840271284790201343992959447,3367345621852282965716307153368,25962752021863695313052498836361690,301050571432061101766021595,3763492480381408725488492253660,2466271570988042082564615311837,213351479155282403686396023352931914213,30506011840789780536712618435154406,298640689452888005488021991,162184964378319173067663356096038965736,3763492480381408776077034000873,257528946742000473762337259,305885979562621034839183853,114094019054,113020539375,110873252336,295005647186089369313841649,241814238730091270764696050,2535602258997712979467032629747,1822468994867658184605565194740,4169536812676645655884194386422,2357267557714277040480393302519,372366714822651027402134008,2535607095586705494845100036601,2416686261748444168401519415803,116241764860,30506011840787714231125196656087549,5397335743342004957008384139956039195459457534,2060141394480492692990155166207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 205412444070616278719136250859500949674732035524092884645844623677712308909378320765606484135552067892074652161023313005485025643705870680090318854104775598481576368118590770385376319206492292390356414331361357294345624801829880476193210855610527924235511230032828768668631421524715173314247059954936005357246943173530379406810656819465151081370429772028735889599463265744021118806386250962427253402885801836668654472576553039750826828088057648478953777238184904478273288247275798079005698366614735221810519547301396436639113402772441240836539848482061099611246500954370654489105291010351125641013193143517829171585068210800010334387641603043915080136152514383694871853223930283787049950495214955710064841501668481121797044104717313464051342070791226975852481579990358732260904209143714515312953354190128859753442681273238243016212776075456897071999080760499314921649032216822256366814081238684659668401656111739188009019041089504630533990707428650508404872284232620209517958977705256685919133935594535341456332019973897352995578621586102623102220984397170428185180484724913578417355676172405939159068397428835534795570755913467130735949576401898636738203315673221829460957094347825011038424231519682550019624600348843183302215849766282201880472421126768075571754215439873943797364877490588114895805777247927130816016297867758604264910624333149020897442030816488112121271757745951299062486285569815671606711730996152265397786477456978736953889732209698778307827732404278755112350432581610486526160249554789020421969878801996666777283870971680592511321009125422828985264907891667576043472493651847945194070023451639252587355872905106466035785098039673321995293544098133333318679832699245027583642204643555322934950189788881239816580463888106343715207780959441617445434277489538010623786112199253880669581390059398499942981558274829914254247646962397103689675175887644524792372260195442476367968277411599094518386961910307202936727737692573938441034018173295409043426541199768637202657502145933964912950725803805260713387037753967905089078881220056115711266918235130754891970445855010138241580607155524629743096635349271833208220357536121992136673508949948478945646783610033973183729026919656369268513333696132215572946945049681657082214451056414142319322192554291596975592783853673411663786017312157260586897495866825577625380329904124411482499107882462797816418192955261254345486046884752581064256862849426408591654120866853119344170533288196900195504524769475204619995791599813544113003828952551780216450319428119461935550875388931420724759468703599608840050396860064379651650285212486948930037536950462571109738522682814290062061712336899046711637461505938880751860483063463367578196912951543273164430241515811285238067812991664776967191463084410355199825314781977504201451550725356837565616204954082799483705001985333932287466210611840509783304085156094367724776849725503172766970524935777993990571092889243166351497643323327771733623145907130954987189031976187924247583607029966301031922046665166195162221733821111301825837969023915583292255331255324990474404785955124846664212037083455002569240439712766791056072001352223452757152659057986309128619416851562581678350270416796528595892027016189551740765137583248053187761480644044265717709645427338938149889653258630474938240509122197834753575957533246568823017064842326303075801034042611213441437135602883089130048117475399679635236079373213777314182506510843876313761863260516578390343651619658270987650139642972558753644598556044590509283041461713390172336297197627515985088631087656305756648264647131863308706208848997628538744094210455747142436840215677542547348669314610623640104011572129417275446689126815926213229983821977903017068237060653058734222065633272974652297029056198499542846084540665128534982747371999594621128488382597614705602278655899400044674634168227866991032024778039150810224481868992373401824516598346984670431365590627029660491439574952508482281165450496921638181784121134669586859429169119087789514487008682226336020175733436087256956866451716732521209846083461130172729275292470143707458788540749287329534470445052444901517135678225100365302234955231083948935561990639050639360694783969433488507498008707213825302596354594036051454113303823128208850499734958661384015936837570790853202052169463743446515714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [251482103818419518187278848,2535607095586795566837647446529,309522350535497500080345602,34831632655246777520644,3050424501049698372594478256646,111949287943,2466271563903663596975080739336,696981374102783355927101626065837685215754,301057360662648111433388560,696981372074324490308988527741520248082966,3733733552221550857218802979352,32470161148251430588954,30992789678531565876407676504609307,454574999821002989960434205,3783299521304906568672933286430,696981374102783361978372380764608531010081,116241961506,3723878398533872701733869457955,307094608108371947339878949,36601258895891119215144,32321614270791040504362,680645826567375713745676341840716476748331,2436488466673677744489534001708,37191554706249824997934,34240472037204135481904,37486702611429177889330,459410703171527897864081974,33060384698677232177721,2466254643221887598878313484858,2377097571032919202356698878524,2377133843235266650885569974845,301058983453621070770016830,308312538371308845818253887,278084522940507657128972864,2377115705658155273134339330625,2218658173032152669816417489474,2466258271770738349567987487299,2515764992124405432543969350212,2278072040624558996555669770821,170161387157173929478132861205995131462,170161387127454900299108231414214890055,2466254643222374060205836931657,3763492480381408751883483222603,32174472690159508329037,34535655966782998516302,34535655962384952005199,31583672463447323906640,309522645737445879256584785,36159672105764133966420,360275538129065881879253589,360268454363168795297649238,340930363831955191593767511,442485446296811935570006616,285340291935918021595533915,295005647186089374683271772,308303240906033340366492253,279289906697023172663087710,30506011840789780194313689543512671,3783298311641415378067088446048,8600633083084024328786146398638689,30911660032861337989466484223644258,35049271596843900279592537636475491,696981374102595161235098419262847787504228,493256788495342665231176293,493257378863210619048628838,4129915476241102157048018440808,113023029865,475123491568991181428036204,106578481773,484794898125908214825685616,489630601404366731524510322,109798986355,282920816586834132208521845,282920816586834130061038198,282920816586834126302941815,282920816586834134356005496,282920816586834128450425465,282920816586834128987296378,282920816586834136503489147,2317687329479345252833615614589,2515777080644479552719444316798,34536232493510022730367,2317694585100622562435784315521,2456355958758781299522675741314,2317687329479453365614562579075,30255578934535570723460,34682797512225863111301,4863953572553265800,27451890034504525222539,27451601773342047933070,27451890003718199644817,37783417951811477475987,1257898213499720155471990952597,9817716331555491812103613364081304,18661797764309604744737698552287897,1842265155458869506522899485342,285340734711818994744169125,308303093296032159240262313,388084079742198385351594666,302264220284781501363098283,302264663006639271734514349,3819512132756705969,2525695107773648276458404778678,37487134910811498943160,26043881732822558899625518589285052,308312981777792936201654973,34240327906621554660031,252573927969500865359264574892102456000,256319725251937743998358210,85080734133505068915752721102109676229,249913038346299138246847887147439755976,155537688445777277236388497035341140682,295011698492852656843920076,460619628919076135833965261,696981374102832883205835612903788915725008,27156778182317086839506,156867889997223168094324776972974887636,2179039251643550627919248626389,169496610900009478621891790992784036566,18256337770557713761610021663281880,1328619228024931396194344133141005342675673,11151717557364347468132089246422650823326372571,2436488466673677744489534296796,2466254644403037738517286163166,411048357058066173695496928,270827721143586542874301155,696981374102783355927101626065837685740260,16950613574683404086865992612748328347095569125,3763492480381300689674970960614,277154422952952319775224271699651990249,277153449070441320806481346283101098732,91546620655,1743228743095269751715900166896,277153449228916991009379161167478526706,2416730997464582686614689026803,2228558059927122110506181628661,5709682307679990462751960078178052320597381879,29856974723800044570495395517993720,1842276038448171659950460375806,80427868072397680304756257846635303682,277153449228916991009307096971806905094,36306615475246240862984,37783490024808610927370,80426732138609165279380033112810230545,658865095573719212305854200108931993080597,309522350535433726526886678,305890702469599640033039127,2337458098201018016701543387928,26043881727984345999176293940335391,19148892559436573398894741836927776,31560479239759029987970100188418850,2832520458062155433599218324272,26043881727981984815934859117728566,86969874559950958148065879035509270727963099796326,308313129279648350223536999,1125473186273193690495435806302118689965776031868654443,2416730997464618722024078578540,295010370147122172668810093,309522645611320897482625903,3733781917667456045622029194096,1393966070788669390434534026821494370014068,10527198674531458089248001979605707642384487291,2069121502376488532258625379062502541661054,960849642022673975948665483648829238637248178561422223,87770778545209803524221997455406486875473689562260463336467449744658306945722580795555260057412146086,1812557013401037635675843236775,1812557014286535394409430160296,140913016020254863531525712509391082411,31878856388623303709614,2307797108824817486477393728432,1897368296785448254683987054155844824837821060083503214810669128879844108283614141,418003358160683781725454337836536235840713698279743684709804676037,4107742508908417990,151546839986534190515044399367785550793,2436553755900015493231129433043,11419266602074200938909577917991763968499258326,18662045389796671472433365094568920,8544917890190745384387859629883614890628138498778622364024146311728326303307281314894949566288894,20771663611648759500192424784630783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 27448181405471590629031632704488611996372054205520431944534385902829155208892200228667669522637755241938684477717512475226098273007489402605807758176426832923491430074673791089077231588649681274015624006964416700002174866831272177161137110280273999082892207857684369880939765153382801867596902067791711832082832479446422453501184717031358801228428335179426536751748252029160116385380831754101635987707410454471763761086461015903525225268457273402507247110853288360389147907899914092514213371886780832311486894475970270822915762769024778228672032590602751484748926748139336243854327685734119105204547738172091678419436764085117915301604710444033229798375114842580784293753375890017490923480986998363729370098290377364426228075865354809348760112069213692823496097808116435384728799679865518785428946570403083730910657367758975363165992733749882758267962453173928858651817850346498615007271936324822052556295742826809702629764746968432491020425295423208427757831150061603522851645171723191449586084809811939425695546386301532064994521506565551809600448828621162596317144794578828997098900789487835246553955357343131866923849017626524320462186508673692652252143169095152752255795785110815455706769639452058837944136649622520692312313283788708382204854294254226613585796403175973900122857588393451890431760857587071428944384698952853230212412841173693167107066277464552707532299796434850191184299693650180850704815155089063423435081648321649445710348155454998293550192282346098439277913234811193536755570678617927994808967208120241445395085579039976956945869645198479270284517135789439905124399902639950164696100170845137182241416367957891342354273654276469960928269459689306450505494262346485691013155749798623271984177363904824411612309242127049721955686319925109596843915305975697870513302539814833962983198449089450886936141380578607813139724950634107564056784831931869271834915443762289325594742390601734815155829063501119713110232340247796149219475944819041732312240024983645590399040194858448179663199403159881079335474760839476790716712992593312690857800425523378618093313650435525671843989022340000178819708192752060350260486553513379825413737404341062340427933112131827066114671773794916026470916593936362206243411546791356170096908396397988349657022912055812888778389974439496229858533302137260553194581410230785926372326166861117141765083104099029114926987235175159685216042728228320487530492237236630621136634988473533375051713208131118550023153396892659544949528333335130424969943428917986943180531147525784800800893751816711311660989740602324424815345754553538049541991622048382058655826869136546922885775421909414752815342886217422755309634605110019635074579178911907784759370303905974800328969722746563385266557442680150737576338323080939572093269925262128684975977294810125168687750643566313421322877420257385388507385111130430595159571023662489743957209526155953283699335978881036351071043969258469601403223778446364765989304258227278513301941096846232647445340319738228591704166415625925052450255822884738583849051870996240287626936382542714463004533965354119966473660714414659615940223131015537569909298420329171507188519047235599453334121910948540963160100876507958766311305984651243797886465893802183466110646372437181438222096743212904805463546034378178938813527930775786098848524854993793584745390660227421223364138844052251876542222141404024580065703141259624145588314512263098037240610896489003324163698732737278596180007590232975364210690312906323243648987995791172004844902973935403515988758997772922550540656038028021623169640157201207922368)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [35450820501967225824531750288106656780908761003764093255088496092799538197,1822468997229237788991648175126,116930122716780278592142328245045078202223567016992,618774197729188039111452808499094287407424730807013664252688503859,2297837972314715717163786212588,213351398025643988636217745103993672954,85080896432399607344587011642351162620,691536856150918708141710012686691271152907,2218658173031648205083621791049,4327492737056178193522075188724851563206380867788336504394669888902509,11419370051900536257519622781550177465797514620,45677323562231731524274072920384882694458347558269,127329198869885115265298184155141044653048383464963197903541198375207965553783857451341309,89892967113845389944885804367596113245243107513855]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8594453099661268722046389424346118973163251003833177264680118725213252157000966635049148841072194538267557099033638170520634414276594344048600470313981719658979898911918531466198832506055199007641505832727533916088984540161686227207699698351733975827297798820154927107982251035379755323655092783119298358305856218639947949775767329242429653227237679328893289887126834659192101563554138937041086646510307859329019434761655726872480753593888551749207456360569584475657171321658128981942996815858414177426352553829314031784295756667859367460598246303435906692534957000152730029327934007033860743966790189008846698531098619272097544029824989760950618878452289908822584043714249073144310477275261439169059857434288356289434929734158401827378241295305798075440815063906693810527896229264667533512626226367208471633456514335414643230405306282973292467858438332593723611740843195482664448503393231135509635196878331222454620063818949899284166924971517877485390800788503893092667211702092775602775939361134192638632702152750728323477186017426637262896083637850554336183593751102229034321044253134122372423386038989231976313734916975732414503975770705605295977825234002384733523465888061978809921296582203414339792578189449394051886657217346372909539708177765989291200273555323113018163063272677325379913215048256570869103343169270478550129399962568931252753240982630422850931170513204080981482315491829474907712371390888647816682082189001545815869839523061202325278655907253446393972496953116644709430032940096654768436332675519095198364946346890697505757312137610703487424922291198981067779787318821343637685327530193350935364888238592070027522821612292616468365185587438881349557763225213934734815019214127365387537421551430067333841667700086033847173431186564361280575601699188549521290381290583622990697111199173716332069107789552647352461921735403201242817528831777774085494996223580756850804532785958737060604026347059109619660331104367538244922814600127500850549299512950105271006478545006907107657207615315647231125372624907274962625968174970355926164158442157747631082515014445881692879285587557065233250505968063229871914056906587885532976756303553697297536142118709669060417596261059944458546048619722758289673628672005570944049417792667026990977442290414589472097943501886200665940217170895600521961044243432350541721422106804880501268566383194189623680614135322673764977542895291921586547875825008785747503196083273959929298961967821001154750395403548753375910243596767044975060286698280811073188716057972529403403732904345183768858237337504474820891083194029291884551807705412612816565723519491014296933750448855585178340554927232217472186593941116067168367539268592510903565625570845536556677041199314124736907974743726752450817888169765039482355390879307109841951792561891347016294254167597883020952000)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17363723549675898017784243936892537,309522645467177120492656261,37045314008291889780360,2436495720228595432264582239890,18823967907038138101692802439321235,2297896001934901052658784933524,295012731672674566862411413,1743228744423435342615979431576,32911838036754411624122,295010370201160965587343096,1328615238961551985240533201467905381570297,85080409585200949090504828480282990338,1897365582024313064930263111299521181219206473447486609563678464667918262713947907,309522645467177110828193541,164178806342233996663005610312785008412,144902403829043057225597377790586197789,27452052210267646138143,20771683409009863266485343301343015,1285060426603059688528044073344819240179497,224885882604043194320361258,34831632655242214119212,2436495720228595419067758450481,277154422952952319775224271699652515655,44998973622335706202823992549148779977580516788914991712966476,121361319973714695045390680319453561648133571073287445824407676907964261449369395264001895,1339506269842891825582891323307040767285135,10170152575934817297807161879746291270785177492,15543218847948031511256749298973311170719720344382105544779983828815838649777992439716,85080409565393908461938744081897002923,11419277493768398014228211043446582351907198901,28189921929233952085952,15543115089184958993967402127609798118000306657187987909641345793977077995163737855966,297428959638095568348846049,696982703574217583366856150860193460918243,215326980007060276033825775994861577668454690044760960586995189792528665614331,2357267556533577324573147830268,25962752079892577376412466640623614,20690504250582622959083716660238335]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 46056143193348696976037393524691616957923665040361268176390192647909206006296043435603632958221355261554836021895902266667390584141822485766132333164125946453635657494233884892531301055490062743372013359328898672027137066563317667247840308427235478556325155592961487962388768194844567737626152142574641723689074524813516558123987087888343025160806801949486238641832032240149621530532472110462813232627454504568254380595944677673350109174770496814724752661185513506903717398400969144753644923371887086458500924973263517505861559070140608986886554316366353335905330263407508956237294299284254196800550381398780638407035985191502097088216953480196097476076262069024719435086647603750797753759716656227470934111879879828462714723059631833553200951408029061153720642450502634296969894579013681285996882797060661197421935295324136671277464987857307329028023020076007938575621952349440700180125596249561881675052746088526856703352035846775308966170426270027692095343289169551001351289901798349515496349257716664544040222644331208815474950029563462258910285072534130936740375758089947143576032070801999931620851119387043721054304996215095107563798857163729729923850727434315433233382906947291660682626164085216971191522957417676470210189110514997662650406339358665661424106814966948281879952697822136907025891678429649434129891866213663665085895406981603898154994085475775523086736040851988129078339845092309518513513754557094062050906315000044438680407835417769733824979243007020927435064178251730632694720045502786106166039670333664902259841937060328883364445437185526185645157398900147920798406479798111356953495353105074140733651640936526595755992546531281567832596431402905632192422269336787293335912053967210906180103655549554532565336598509507599101376991807343569826835296701102816236508600320154933464133371419266300351794859382779552451717568662568289150138497531427912467553705270367492485147673810790009323673949541228661984865990721407678897158323989002816656187849670624424795856637531023897576283914418960848868978507154295352757711728191462431833077660737653533349982379529829356233470294797813963162523304243079931309168764996605888830997884777955326877017554792721578456338155322658203011962246994306331780059508880150317066992915496871034428455723222134232478733091257292088904913617486836089792018432758206888243979072769858986869661721406946391615163379870669345815240222356359036598686458102312356833975794360041441662644270266137314433085863004559249709953365276382120768568145061454926232039930705732710015445706051798888647142478865308322958823684451729526386640649574900417907567646265900015963808713555650207179949253278978075954895037275040346504491178515303487359284491646850201156411188504617163523462638927547393926859420803557469985180528974403657416965930559549654701988750679099844055137529102057392634536760543734855978162763285399068241441963706542078773789476044563772051370144910680172331695181427772560472757639803034156249928654619055306124568969167598710764555984092941955013319140048339210201)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295010370201167567220512890,309522645467163914541176959,2535609511666376301565629470855,27156489905753658497162,286549217611358090137770124,25962752079892577412441265270200462,1862070986719092325309359888528,1285060426603059688532028966447478678034577,209169109619915558012524691,85080734133492979066594167933251491997,19959772940112653781115855713048734,2357324384901914691888170342562,502932032605588156948682917,2693894148418124077380078540968,301058541308287839143499949,2515764992124459475739497797806,4050661917871631396599383660722,3050424501049698372587767830707,18243686561005654557808087485114705637470836920,3423140386208716990,20528116209849976385662881539889344,2278081712621411723947773073601,2416716488878863553430177355972,3723877189608053051911195859142,2297837972757563686720450599112,2456300343153096226788343453903,85080409446566170028985710829252516049,301058836456188616423282898,37634781048553328580822,1842250647316016467262979250392,3763492480381156539303864473817,2535609513438380704522493204699,2297896000754165316753297774812,308303093242002159461767390,1355848464654430051047785915155533694572768,3050387024349290319090063022305,36306507388855183972579,3367337156862716405091914094820,28558890586300848794977315641628901,170161387176995471460843857212715374824,20771653705702918777550617446258926,302264220284781517201021167,37487819605291029797108,2466258269556624620181180455158,309522350373304133230172408,25533338594227804313851,2228552016921805903403476588797,2337443590648406740186889230590,295005647204103770776639744,295010370201167567222085889,36749301299813494135045,33797732162838648166666,3723878398533872664338930374926,22717170344465970757331703403485456,27585225986602111447124855753578770,1328614575402279006253741032043989604047123,33832128924828120125821589575047444,10705468509878220485527991427042395426891045151,2317695794468839742691843316003,243021246520722781740603688,3723878398533818590357076351274,3644784427818549221708359276845,295005647150023189973276975,37634654943364911503664,213351479155282402505389974711704525109,227305210955804592599898423,37191897052389272590649,37487243005998113790269,227305210955813388692920639,1862054061462415769924861598017,224887211706512557116889411,29518339688731844581702,20041358196073485920746257659009352,297430878387744801109088585,2535609513881102575493447620938,259946208121428378947197261,302264662988605082016061774,243019918301084286475344212,454574999820965605759785301,2535602257226753569969767323990,4129922732009214690340228733271,3783298311641415384663353432408,155537931874327154052499199695538428249,3763488853161210071018967538011,10142403270453049909069244167625052,33831970449157917228006705197619549,1312287004208619690570959212860249768139102,10304702164991478743359784409110879,33832327020622881016240913838643552,33832128924828120053757393903425889,1263270388498007776488519175250531074251106,10385831800987052239343518724790627,15091123008167146522075523541244260,1388518230010332960713868449311248315390309,83086648750910034172654521025814075750,85080734143412215417198796830121138536,83085512698250258351621328679371315561,169496854308714830139764693340192053610,28272761586082182810434510554201714886653080048581906984335076587600091499,2227044420476902056935878351458190743509356,305890702577699229794441581,15091925293661563170064883855923571,37045548195469024041333,10884048715314325628377512897066519470498716031,308312981777799533271423360,37488323869906533652869,1355827192300503030087043259396666790058374,307104350925728376260303240,30994017786377898254674456477505929,2169095832940279512424387516811,272038565226472660842092940,10304702164991035156725125017770381,2505874764828293120124231489935,1862074615858022673997233527185,19797890041790804217986280237177236,232141208715512371920542102,265991427046897935565855128,232141209256012496925923741,28337333719248204765600,17201266186720526109506817352964514,1350389322679107626046644106750268573063594,2505892903733876423708277283243,1822460533715320677875035838892,156867889997223168094324783572460575150,296213834703536110908840368,155537363630096244288676376134226352562,2535607095586795531661597350323,281711742868965957671131572,2525695107773648283055474547125,2525695110135119790055116446134,3783299521305050719057461844408,2505855422014891020492617423289,159525534553737806936973685099079735741,718439137972292771229121712088502350667525020802947520,2535609513438380704520614156737,2505855422014873001692840204738,15091826258464029771319704815475140,1306833179064220114429902127707914011220423,308308849382854663074552264,2535573241530982873046192789961,2060175245436675758910058404298,18199259295180862886298241711057086235334220241,2337458098201018027696659274195,3733781917667456036819493722580,309522350283243135798516181,309522645737445878182713815,165508034357877941549655576294008363480,25962752096817538851017276697385433,2337458098201018029895682922972,28558900518836120726630953609337309,50825497298463970977945785355821475481654914528475787314731489,5709649626614249296138148410325377285687843299,22433835009961551174117,2505873560772594045336382413286,308312981777786339131890151,2832519253416520878227651762665,170161387176995471461114108379293096428,10526975426698636443575660514470868822917978607,165507790523248666357857033138774809072,297422760703314519340653042,2466199027616472814692344633843,165508845664166816709001282403216202229,301050276284162521898818038,15091826250000368280256001479612919,85080734143383198392956350007671036408,2525699947904541684425098729977,2466257056055832344490480376315,2466253429278373500602956257788,227304768089831635495459325,4278471909355921905637561997823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6138173925241293014534651181086969251719595580906796554740096279219221801555725633161763979480868274839966484297759074528347971142654125529002077185696216806163540587017598912617318777873734587578439953476861117517629541470565415013814032360755783562383860917523154451558241193428682432443847973737056582471325863206042437778453624445344111692806694948666686861803398121740639130120656731439251740247524888514512717622984084647950809885473426030175801024962686578854150851441500277749624370827975712194743515622932861998298978831054036862059252537317504060751552917294426126057104273086284753614505743061264408588432692687641592795004756524019840805950427986613948260260980090426462679756750653721886790160059966635485361117081045207023706952939348601098613019885989356709056717911447911485767273274363094408191813552541066709624799382930199347607259774570887453104699312052633647622076160574848442216477898932873633681089916306005870412486900303902136828662396958931689534932634651022760768910037173095645549783263857962520483338704126235287409433495763562046673232443353495251690939715699306928795759169772311551798317392605289067485323387028124863296655056002513372843417181122344775565826834230914498282845802641649725649857197994385912541006368380979443990831036735579159501931202373416700542579064066969694977727336602713350800569072063685091628925800825529065966944279297232559536249405368647595005522181953853757976741435234109548338025276149070618317254391965565979659373119406282409451465719267894755444096692348314114698035167376904592877883647881022501085845460147656195458503741195310930317431725561487908694856072393216208309787383061714063364098937941008898126946882277329230035750562666459334944920361168406388597802780058765243728633668329619154551579366250747352451563612326772971731084045532751629359147574934490712622199771875010638671569716846553160472264348919408305327408469287600672613403701538407038180637544776276329872309832943237817795642653853619023543379325484861112937041309106999205254360926456648972413891538265471871963865856801273808232279494223585897266737621993959825140378522265922336612764092155769530068810475347285007490198325849990488186372847259832884910453481590621095457540788576514054657694271079965952798156457053583166941645066365490523599358643154015869924319262707973976326655303301690320592143174431491674452691093537558127284668898196631607485493524232789621609578435059563119763693879121686965961303099969936777474444929287929132784441821885516700772520867868004786095662243506275801419533956846514797356387857376611181216749123039179056685915008480824327174700932766897372793943700385384222793410327879067220117753779738977640334157349399360942720291662853414353250976421770137641928533083368962540507486059426564251820507467645764864474470556147192917955435085618639297991350119005158180174498978781077358343888341801202066179404784954791734099462065561740213981356558213774739131452644671753794824623011051980666727674100817629684180393260749537752814110672885791545705701888685198549776442791818998110462426496907466556893616400273811857927393194083832887908198481716171277036669682808647752488181090731928069459916027052844596792911443053179532213763040141369021302406456888068020152218370439726097677730553589932725775501797531453880131182708714887893663210112694300795452533465119814960314730323884825385901456110451296863878467435780190582663100603408533682769988386803847223029565222197223962442245876677361125872389078760656596306134932286820945274293474677907898607398060075893936673678796259790805577434813722291365521743550153727389968709659245989715791443156674499239720541855337308026)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309522350427345129734838785,37340732067864687483399,20771693319784471363913354871380493,2525699946428766116524559079951,305892768648998296548612624,20771693325829100461986500744911378,309521759915375181712628244,224886916450593578097121814,2505855422015125207673240853015,15091905491462247314115815058250265,301050571432061099081243163,17850679645947489401656219202361886,3723878398533872686337485445664,1328619227943643253091625011587563749448227,3525789855851890215112350800422,295010370147117773816502828,10705577402894091177425476479717737599590013494,30505942506474107692912768907483703,20365847024664450312924813856676413,284124281611710407660214847,168167138960651728249619930630592469569,1012748121562419363268428543039043153304130,3971536514789850022237469547075,4040861164074389980213006899780,3922018920302993473822690974277,3971536521874408684818655943238,4011150603131540853615427918407,3931922433532717853440697571913,67965401981048390937135928958724199584247893400139,1012750780342929491594304355894836433394252,33183864288462657484598990573083213,18243686607529851760905531464284864537988110927,1012750781316604006905566364672278699121232,18243947944386998034298287286977264599871724113,1862070986719092312114951920211,302264220284781502168406612,2436487257009934314915255261781,2337458097758224101338476223068,308303093241988962637879901,2525685431496448285460955175520,64482950115789702506704360850349512051187555879468321132976751,2525695102903041231291102730864,285334240449001960394365606,38571074289807034733017698890844305397066307179738590797503279,25962752096824622490822376517245748,4561086904562347378446703153728163556497202596715841493828,75731516425604826777206075300240575734423737872135605079972691,2139382853850607218198875577187,123626804241080260204382847147564309349,162181069700058930071718311685028387727,19960198792695831695346800077249467,1822460534305670535827316448188,2466271563903627561578576092128,766340220938502814888908671486037927364250268946144246,411052931922660649335397367,763332448517174588652504309075494621222920349258947583]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 212734382925065420003283847865535977395398224721549492204416119310056080340740030249658879820197494911238636243074363840963243861260035733988979170887952996671741574700956717867024334940888488485972426152713938259488836839682928422490053494717612771647282918649168049834289004839514015383975461806919954613557815457150118396659223747353350157544621550794445184469095412093004169453633594051505684852313438987480590675693281515493336383218688220478298078017292655746636336312488616947907536423457824155850522569553572451171634272253288964832691936245400543490402119366155559625737424170298397120256981425483673409386815473287135089306049895412682887153525701457942773168312478804457329191743731133712148713062969655124290202255562685861685700933913953582632824164836609732923729166220238897696897427321795030306444943040637639562155346375570339210753038082725385246317741672126186573106757353035273345503452618993716264715480765234430026609203225495186045902670863301537896296477256860868207036127598290781266155184900359161827934693619750045343902680333568382336385818545654463586870979949724654117258604126413782579026033782768529375121117823776752418801413973126213575429063997723054047891736106600008809249199076570457665022916529418391838115659568196222376594416834374012442771085670893862658958290454847701555902345158342065676312763809042382797346273439759771089456778570018398002763037000384243773689553966343116976247919309941391623207254495514498279252495385010165786050101794151912874194145950430338358257927959837810579664530641997687679367387231937754920386247395729589049180902333405412002411226789724752721153710645047309214691841939973641103174181038889130143268181362502999578261989201897820258031878755536699531163796295958500264783297963622505284881552354636412355282423852586289311879517972514556282586830330267239202991877730745326257983952892245090544386590462245694593566612098373429498576466549404747230303857204605287154567860886927459273671523807776634407607679265571612446797706835971028835528916537270678538746481002362141423680896531731749924141785588554805672926055887055340014640385230358481717136733018647718572167093065474548977138319114760399318400838549447313844177238732234620513258812525803445064811449995147202888146152201402492202817433048004204657086097909194591566195273362411169179215753167213809864407321919921768248210924034128133339177665781028204678176294398089605240964832134959282776560395421120538076271099140892988803998266612990587483478630251025277393335620533456707196946532346669555506781719656585067932625563359102622422193245552428979265496343370214129898032226319116818385657392204580002681844995839374054585257681638857261210265024686624057829555206322961880992781792143939916513617287913676984906773916802317297970412646728275670842470351713091308549049202374399401038298647959649293949668234624929952777721353785229467415328737176347276793675984753937510864291789650274019737088339884032222461459991615246516037541976635035809498840497240965631165838922982357968475050015021069195015111469192545525414507313114832462451196369950682810951817210275915088677980119484787376569740040712543216469518)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [275662537807307869108640783,7871453868997840170675290913388886628537157745918697741336,213351479115639299944514897552012352542,32210308575502828848766356556028963,162184315222353895374032518914072779814,3549170796561996840,2129479336930903436314551295018,170161873984536520044035408511364832305,309522645611279106643565618,93181167163180001128646659514185309354859140291661,156867484299491730610544173940651924558,308310915688428876219194452,302264663042668083249224789,8296557859014696159317139563468283978646232150,1862080660191720613992047615064,227305210955793597484276825,1012736156238391615325003055817730686065762,224885882351841613845142627,718439137437096671182496522839062668092911392027876466,162181069700058930071880480860743212154,696981374102753636903678039636835883818107,37635645818847963880582,85080734133499023252970383310095785096,27452052210247781719178,526857098021566917632352698987930199820632818757344411,3763492480381246578311063051424,85080734143412216745436372754590997667,11062411092174306101507333247591457645662969033,304676757622174146640026989,85080734133499023252970383310096309618,169496772584818048273951572080535084408,93181969968227082824976769313342285488940098788738,51428270716537943585882663866946677512226502664766735110643078,1393966071680748764393665867631864338783627,170161873984513550453480762545056587152,69429624652344669026159698788033314240032203939219,301058541092115064814181780,90986952219826776075765297718142517787141005450645,36749301304219057397142,307092691520710050530139544,307092691520710045159005593,1350364064263706802552731537307188512595358,421297380602834433336233235308507544866721202058073412796480658909,20203142051941294355200210149973474,229802757456110672169636243222597070729568043570924716555938097246381529832959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19829307319973888738289888428404320389323947440384659067624520592319812293561900405508424230871654161743499087444984233959583684845411551975091684253459860805421317025099063344961306280392285257481495278626218957883647002486163513496895993719287948115184695876253492121558740726059661247458453445179551798455782798915255101256228762342190799602588184265798178549452393982825217410716224564320760163318654588204181481420693590741080891111290236075118161742885368362337633724034082919900284568175517645147521518324378386893722033918180026527946033799283350733258917159482070135042100190647949887467389427726803772053107497716801798524682288148282044288251595340407222137871409157545223007067810317616509083886852866290062761425535673496445525693276783950782756772290252906920537352449542686525486026531947081827495238557863729263794171323219900350679686187694730459783453568123672254347790249220015275042423524668185249880178728441673391808817607351391443029526360499406027177983049084786069694814050363753834061396301499371425682794782761075223042845970243377671887722131375753912886841431150867770034237613642818003084988274167472080768161468512075120738546698013586786220865541645594722889718390597896714986029001794162818140131674494879337476732363295674022694141097115428357356873971496285095161530668204680949411427528663952476404958664134752000578202185352961973561730097157180339324705364190042622909388184444837247976671729203949775033405385290751130195258188841084548559331965625101855413298122206890964698926370351747544031109654698531693519429623283813873669494105627712346358388286305933028371386566949686596605009509937274617531368966503498047667506027673013371865400499653281303727163859866751352333663014154695607259418153962760245603889694500009445422456053029773042452815604328110306362331809913988625355366842488954107184024660142995576803489707005037409703611763798245397037556452701495543891610940097812901871662349233829175413244486816077292220575854203292351611674455669413958472025438415134427994114624748958743699911696472533542229324380403675231986828030847921645306584648404055847213719894434997812349683592002767844802742446478450671418972380197852764894613529204392378300123609561646837098048158300867131706975926771186073710479920802805150364560674561156195881925246469246899914469041968444687973657221201820517451839707747186455588966317013340561648361300795306020154590338568008753096577817796873638405252874169902290598090064712913357972815665874012112241736301416470512106636562245901962556486653627284657938089510719050063176592302489384830798651720540763399683614864070126612058828019603307121187590431669782328070136143871942327005379634045065716490939353149742255870266302201569737872578515923152767482299389304185997263946979340119911224910469023757108001128807028214419645898587663405866018978618091748724813802270833962863628784535947570112401132034663822566424025542663728901598895550557975160075870329994024133298988703054673305625530230638895475100439507507258605296155088279903319200028132473134259514661665315432091134755492360886015238002022276291102120)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [301050276248096335847005730,224886768011729934823005804,307094610071945784262991469,1862084288445315304944275398261,287133369458513521128449748148562959992,6277808190210513319361388917297102884013543037766460644988,224885735786915266647891582,224884112257237610619805312,37783526016212301487746,2337507665930563710560560651908,921959814204051972555771734071733675455733049170534024,766340219555856612580010036710823394460051855575359113,766340221161510266874214902901395110090733884005949066,766340220626292382109479947504537871547173207862419083,766340220893901324491847425202966490818953545934184076,35126762546024131370637,31731696813386354171534,37340155633507915406991,305885979562621037255630480,309522350517430324744298129,766340220269480458932989977239966379184799423766732434,227303882646116099047169683,308310325320560923475386004,305890997725591199973973653,309522350535418326652198550,301049538270257989645082263,19148862829527799146794942837104280,308303093242002159461670553,259946060457416992473521818,459410260233429169751367323,1257898213499882300444222693021,154207811095947004944420293840526450334,3723869934872273547237672099487,10142413177600879592782470374497956,2227012525333085255161445475050470986948261,10142403264407387126731452154257062,20771653702081897009168485277572776,37635591797640520965801,1355809912336528111992384780069434359094964,149555918778698913789173364012107079351,37192960029470453767866,29856974723800044570451415052885695,709463690417624393806214180763170831790253670242524883,308312391463996776758845143,20447046011898444968406301624442591,232141209364057107346562786,5709671415985387303434368606771769558005456677,51426725805370403228797986832011121120686748595690102423166921,231609027700430998640590998848989305283192285100433501899853331160079510413261,151549761019989683930978828906388070354,421300193038651030415466094546971771064614955022689521019234164726,123845143272768926343980355364634014476010689653876643865251772706235245299381384952946687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 64649880872992427370673213841577812660670369284137929161475762407447744191021760978915381426770601717292731759893815870616430168809348442990135779015049383270946887096210220917806563884000788038764636089936670619907212962631974822543914516637157546672483026703013589090612485670924505159153508691559793234920224814305726077286101139958684713661389755116597050198856485747994655106371483820097768718752791342469922842188740810685723005648909472243451448398155789509480508433312829609024416676620325609926512180871282767459477195029885204581553427482704462389820832384149165906872873242370081724167849886320164221938788454906471287244692050648500186879392607322240635369266676061691736396034015407828276238729784373965272580932945636109077427526009262007139270966539519289067677769449410560719505872610895358649148461356522529860109876238604566992039478891900588297360466058232368357273071556510145377693357123115430981332194221839777878671291779363621965518053891827231563783918144097808094575992593175351158669728755011149916270169155848678621144584158047708700511374311862496123305545186364299598243495807780939501823370143227064557149265112420079540688486354031946587208319246349961048342632851007597651907207257708013985024775275725077513446915144031587211219715560772496636877778271629151117338840263608567794269052978541612830755944825468289648605937585585475518787347382664529687476603113814171392678675637917421777189047388981706317990782765492706660658071851045017711276412172636152150332115657681880328944282851931739002877499638147454273904566438569332797072267865125592910438424719827611958670346790636284688296759981966046570994229086317295987205519305867538048387173171352564809480419935958827100990159450693520932825438504529513050124883579864043954304217904997296390018856649771166636872785917331749701451771957552386924898723474425613533831906029692960996573958143504818574824338091457720916023384181915340344760748381247094203976036420955719647938592949808404048169882425583162228509137391100834740791782641529385380499128370354957403778000367338464877206044579206295100455464680715629983593389108882126656957807282775031908587696207636641862540257626015618336353021912743697322623103157850211893452833233689356413305790517161920077047508092363207749605617239968653394413990092767380536732751799980910449420799068772387639088464764212024669764211069153295022910719962795203320580453462873199478236731022880150292076155819239676121425360317430983742725629606895985124628015572354990980337097845276026773026135521234908201291020641917275353043846118085995514376179289774096830792225726991365108490846143221357373430988374475884873580146327812365893195866665046406755206270250398445291795123553746482464031776717671585917993859114801899966761837236065876862952436262910235738559806275728679853156800631609078997917867564276267737240322362706262069528410093353006893316291686582137267597488885233512710968302878853072698527158926621808100984914722586738637885257733450345780818661873181479093360557122350250883601754440016098966224180125037714163826803127878736)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [276871759891869938404860073,3723878398533872721526152503551,308310325320560923475484928,1822459324789465032247671529730,2139382855178826843498389610756,2297828300170289037179321852170,245252951014500257569193465950643167504,37635879973044040311057,295009337021345648611598633,301050276248127125394170154,37635411631660360900907,763342315838960965148804039858345610658765580168667440,33832327020622881016240913838121265,14318407026049481629844376046253218470037201205,37340155626906278732088,766340220626292382109479947499700396588529133813113145,123633133204689372086849006515409789242,93544669299027015274510791332182732938422317883707,19797493859870327288328683534033219,2525698735879272693659459166532,766340220938502814888908671481200452405606194896838985,766340218976015458017259371600437892364842443310768458,224886916378535960436416844,15254214289520547583441596983943501,224886326082681621265654094,224885145419042892235022671,276871464491727963330847056,224886326190820788880679249,766340219555856612580010036705985919501407781526053203,247857244604751304465981780,284125019517515323575509333,224883374171275467416805718,766340220893901324491847425198129015860309471884878168,224885145418976921537356121,284125019445440137351536986,479971000187099347343778141,15091786629873891736191480240677214,286549217611358059267236192,4050764683650226743725462724963,271852114908823883686699887091121955172,2268131039182451186747995201894,19148456752552440618924865037410663,2227044426805053470983677647336091870110056,15254214288311474171859979623342441,2525681811507571404653572006250,20771693319784471363878143923724651,766340220269480458932989977235128904226155349717426540,20771693325829100461951289797255533,19148862829527798786462972049236334,15254214295565028981489950917009775,3931922433533060162202924392817,156864157716901130183925566973333086578,224885145419005508839678323,156867484051903723196262032104737874292,123625019072069288980102912087125270902,156199543719008672247473663443192914296,15091123008167146522075523541246329,123626804241077839696160265297054540154,493269184995608166389326204,493269185067674557594018173,478762075232299007497544062,484806704330372153371074943,489642407608830670069899648,123628346011261584748583131484214075777,15091162627084697228513195717697922,15091162641593873603720533023465859,18599834260979230348317324145848070723873841541,2416734624242149630103517405575,301049538270257990450389386,2505855426147610270703927763339,2139382857244862179753859850636,309521760167592153471820175,278084522940507660618637712,278084522940507656860541329,278084522940507664913605010,33945864616761186132373,37783489987423336538518,276876482906941517497278871,10142403264407387126731452153733528,1393962083591578686656628887204007910384025,164842852383184686497463024529152024986,20689939689471629082809021757202844,30505942512520507894598563736068509,170161874024156645930265650454010339742,90988513271990673219315867276709242353633732207015,146230333750610921835138781114197746089,46773628239752292383868226116718351374027879915948,15091162633129326326573149868073389,2525699947904559676832570352053,20771713132869433826126925517365686,1328614575402269113613759413774803849847233,1897368295901404567820004273999653676036940668431775111215574985589792751538676222,309518217960325056939205119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 86788002078621326071873003971880506290535521056499083682289703531021818418134899086973914015018189371015488909223027795551378060799426113445103084798041428076356708562727699845440596480727554622064754254966799659636441292496695161245709610703718567026586499975497489867753435250857331325175224583606661369490317643420751460849341948692634674793675640335504221099352586276194029626988363084660822716745703657969445562581291915945055126333573684666088175114519322506494265070425650448226698095675044522688661528782627112764362521495330467607025466492101923151514880944298178267974986006996147860938123526867842632969955407975114845114092518064481097817191984587564660759716484110261269601718900923637968234722763174347099626155605966764580888313771751534789414261684808037576063082861072659433379332964874606770607941857287411147858648259336031370299222925206232628766028271683345685992651590619220536849082879710693671158304540467745919957659620462876354983539472998373469981015133814924870671958091033258815093693473434543643673222508396914774335749829493563099247440632143522711456222651327887583146558070343985739936403258843122046700666078442173239837260417707081374590106237755829177757386888803365640416329295767832332864904759937702721211107956865789867486574642197472928974466376111784444190647516576543263296526043887140574658998672686831491998095106725769024558790764276660892374409676114558735259345656448646677324711863694596624643232183968989780610423421259873189218209584056444144690194438515117676232954934576778643955201330292889386081240291083428927325329417206213773206632290917904539278018123863497161584558989586523217674701152440706933320421952540805986520742164209007099473029797338571439331302913135970292834499719476441357832138514483834977216284135858470209374974782882016847066552728187121699462324385310468245559146175832685451011718186155329750555444223999032133826070720365625939987656813777604609126612346596950565291130509780802756167066985541635583198660069311382201223887670148495793718424501947781317806397650466145523811042833394895565757500931956491616252660199423487913359564910843025420012426745539327522692468916417416250866109030609384716927837161805106335523883533604849094166676704164865537286172946274736108739900283214088862900058319892435783299453901311626222516831167030884029993443085911621700947939044077312543762714733382947623786446161961459877025709406065056364101721890049955009310924203656512411169845744370375040465376164537786450204570950596020529773110456664472734020346263601858764971929627685358502824631560225827026851666043816339480181322818326378834452882291683089537037123405018381205410926034332682979285526913956029330203996400961323294544694901862804189935824101695211537441849377077445271844038247579910845545969228707925115051457547342106467290677919687531950701835848299110920498976019270553615899796873473043078467768104206921123821743844121176643126444148506968504090527487763891581144825327027137854851807557898517865032575644104718372948747970938476547493320305004182768122079430993903477601888698908114320206697065221167662123894653737322750074729939203986201634732466551624474915576891914123176648227896273045385350832560702787097400797139325507492427927404991641912091389756418950796523445400504308831273025640496651325712405378831577452523638377356)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [308312833212951669333336697,6277676489913379300383067199348740097169650772454170436481,36454369578419421520771,34536232493510022734732,766340220135675987741806238385914594590265180681544591,766340221295314738065398641745771944767979978992526224,301056475002731208518738834,37635807906653909361556,442485446296811936375317397,18823918371300170202654585438741400,301056917670486403828229018,2535602254422145830047394374565,19148892559436278196886993324811176,170161873984513550453462717358610916268,766340221518322190050704873161129127494463594052330413,3050424504739119251528302044079,27452052210267646141361,224884112257237610619806643,37635519740046482908084,10214901106865002063890349812761331059480404921,1339495632530291669677091371290320760021948,1248284633258909017596225837026704967919903386085794755,10304702164989707567612562447836101,123633133194785851329699997956181468102,20771653638003073131394544841860043,123633133274021268284668012434512290764,89162127075862932538503485086321985666362383934415,165503977410436140100875110557945308120,3525934928721257509079558005721,2287990063768978781201242530778,2070082396070498716730705912795,304684285785520988621415388,2367224277700797065242726966237,299847992139194518105269214,670541344009165812912481171823991572406741247425586143,37192905966481296630752,170161874024156650062390383752664392674,305894244352561382026781667,51428270572848948342421444264906083799253808188528237751968743,14318407021396939443589633826994409810714862572,165508683236476939823357141791163622383,1023692991614254825015980833607012408763376,12750704648769750975927799640629075011304592986127087677082309538026466557416405163827491274138623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 24252857866220975004136622818629016893297935284095926478647820817785766864132195166137401874086987247615330651696285814469311711566690229757669896991483255521494733043160337101997751002606526877086985250006607016477634514037099542254103374262821555053279191696726835632965437364861327390719348072937233382251353679908462099807784454323966916361864422085179295444663929565031459547545483606865388861382139276122535989355213926195744876576081763491540490787321938083709218236484592337658239375056538720442631059857047126203722356945411409511209004107239606910922851442381177736651205552431990958204492812712295873465280974868920615654139143960446574986533278557799199516408458583568290286178744005712557808965581256676834382077082982489921361359747715489972308621399831766588641399060576507055480935889372770315461661330074405703480949990527146201408733483039309732693230998944065811316046294388700539462149223802831960090361514859020206557921332436821258008848448707833334552839084732300708019654245814863772515224215716010696637590714855499441429553611782721759559365819245722926976580364382983976424793605897458781945601292663467850287218301459642191496639647382720993568121423199382464680562351886553227597626716759145338878539134593674799695758733457552235863193669089728801548903451926403962986726781393796126798770061161573648274528199364398747627751946808979531778242433366197731383416952795780407941247122273966808239594037559952756209537070570724643338177858787624171179845967144085471525944169093252592321459782828314802782104723687086626025661663459028164134441363677657947100016467833304719232042907024346231340097829726231955418162297078878453206119716403032258892549068868983714103596939197341586003598938949853612365814019665597102189437848300049830551178012881485542861898430444507449227691727749630964176314517987198078238806062735819515198565263544581474192565138483207384733107548731025181759061040120762885896739460234151947588290006137175277148833585007899192360166080028824565895551692504303360550810159662738636148688732550129441424446685802782693475665904473564610755560687442588667556775006459958884752982591726831482554135543236989613170029434942451791407022792712214655741570188450837497797345839991570528487101726817121253932991633799838998271723108263284101666303009671416797070706779667135226789583140927718945347971156459524305722813687388545779944520055149771209680529119962204407244798797416406652422754380458261493729032751637653354259194209695841743988143268356808159615557180139174435407513360316111896103074379978756121338160155833142701919193713581156910327987427301070556559511256601533354361280949830246994603070641008096419829504670427648008242467028124778208298089584193206967980121413680868608366286265520603075304106889772321399605082601470345406999630699220710254107665181230593030401331662249952568240943327399225030482811127409002935916584458067482974975752043810780788116983410276000727334022810994)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231609358633769755092873553825618246755743186843129135005573270137303188382977,231610352970529315362807825392832162280689598983665682796597320536913329005939,3451248393634192012561805175125119192601093285469538107638786339251628,421293362178834951738660909993760671492121593647409769300710794670,231609359078615457520896475091967807016172181663037921980207951595508142974412,20771653687569031735567922928297425,28272909918445801491302945956128420949352960009224064485000709862255764975,9318339227223550475237936567931999407746839730454764791280,344690663530369079246521634216920884109630848067803912204053734740104330356223]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 230106712254571072717671055959301569931831393975908321384300298153737603237957818952035832025886533302674984042947940368425522288033341749742114489868672710019550465490713835856737637083244042656086044464729729383574998544251402712514694234476412842518138141246420763689187998353352502580914123472964684097201184169142321251799708632380573376554288996858644446153042950650105385763500257901282172050289789574505048576995695843385233827671635584714707321413731009701776880913229197919238267887869653653777091526266890214413147500619258717461820713539919255206270807202783661086690949531181158001714558019679069653266113851834379916090317650742944276334259364322205267768701134643418316746512440493609499842230915899777881629465766169283480939876159759425771121439105539834772812106520949876932895607380694103664779289020370563595789008387788180252334029231865914133028038715261432479943358755098949091535919578001880986856527691188688736089119801666788352532494346864373499335572020128499570227861378547266358374576059746533553259713848450725897685774174076504381894062856140418210747941418418803922527930569935928235208625597776138365001689261047742754934610673479111593642573050479178520332184175577713454206719198290409003603737424734893822110325636456981333668558275320386209545069338504816806514141584835280277437800605768781241466255120885364167218932401063673084147102675923736576565645072333726622045576120069441814243818572107721107260928429102464218639956573060153206810689993232003801580330805979706883761619094427778291596692289168461562842646029066881494906855922891569478545651070478690899773658870715307992613505598391249065012986412183358007576647698503649678337916251476229276498836820577979398273452846851987885589211411405640617434083700888427330687256672524994332408402965783389418703933995780805301694166274316357303290409872311767660854585813777859036902890549365180748959835627298514448765527686028791453763752516529659671622266595248654374077934674301023146141637828249273262325926000876080527006465342635100710278751353978207696734062232158859283618324497303467624907048882328563895034005010952664395249859410987143435189583979325409913446153492048477237554217457635955147055499608833957340598646501843347589885365092736593302889156766295229177286607529130314518682112282972022144064350298726780823637121578280770958337651799241766780278156441726257913573082503513741057712780427317324521295560372147467658398949768878572352118542305575530079813562028900381447930585633205675784676868437337706623381114901254766401124723152430155261940078506585342575615802990709258606104923212067234871103158127494939948772309192901867862751099714851831883236379710001782645918750811920110643389223744552099240990911635624575358406297292986039346209634002798763784854856785)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277847101230105617320682847564637595969038360256592487974,6277862067006871885766565253297324610707159637005832562374,51428197013062986779756242399634782691955057947070448983615443,6277760299724861260334564894315101279327626543771390715861,230707162728807560191699214241992023266649275499209429197732016461010710177763,6253330175963498767685785172697776864666442986990383540212,352193462092216011601216918929927780299144646873043710012795412790090612604384444704750489068381761813649027493931007]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10316618719017263380819850908510793121539920893075734912507919443900363400309201398962273227413701856696906725740169411185066169821417402870476647533000282245336688299721312428243989692864912020298329795990357061767093807037487109835820350983911745610846402378666343896155371828530462030139900602079827798051285122925927662548014441375195976553041378804558540972820230157427269904557522355238121556568238856836940943502739974231623352669718808210568191246553186351510645726648723620513992116436969763188596466265860860211877892477467514983785831650959662570173258831671477151216468991317087377507345008809779293685039860152297847011161697343564623920954270571123898150435247067088288487378547593909602241893347416993763501488492100355641151769859762642739449258546959324037704665007122357386516618062555743093558579234607727680873596972353347488180342428701954701028226305381980214282113511486501277045159737757878187724064341274389593918433817262978364488630425039357878464283021380056921060664894611817702557391103508784489110393840484223257561517567586715245186937749376722067793884655693720170204859227906675095402005376396052630860387414128404462667329994944986603054181910241457825846033857295100879006065762568207763098456670617073602990063221445013244261266464698732278890992250203601440698453249209055653162065514154544838652658009913696356412567284983022618273033491244536718498226201805805507500648796520169714109823659057478389768294382224954282743923410360072832400657752504991363343617457900588396019251953798464212213982260058480832517464340495635833186893451041214725714941513262977853967915849076554496098950528869046363148046746493890113427423248733616427367606315454503489470379495785844802854992345532892075446571078410424860263698477868048816836296611251383739424693269901298689269395827608683315347789731354713560403870858010680618634015109957279777364765411301220993544487699609972441647159529880893159260449539358001584966464700733562473834799651370779766659421663682223397103223230881087878298829794238960284351786428635945348679908199464848428452664312669284545949507393831791750429369316005696168936524289685030383889443334583843203381227631558373971106883644593333593108608459780862899893824756334928572280792266706550544897940108563712301710574284235181319588074532337678722224834036727861281885815034778020726272634972391778247945867691393126517996608764126993505736717279202780413517035433954496434260586188263458161927909920520541765019524682059531304791847003649776295621802809703167129532630557380123500640503126946772546844964739962795686099313138464031753794234534991155519889229704849510347761268845592171967275872503525905908106350303460076057636233459840591319271749234335944735552766037946655264681852697480)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669299027015274510788907836848998898916927610]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 123 s12 10240 (Replay.Compact.unpack 123 10240 2873756488576568488712318304475690109930844117133659432736790023091060846296710803993824538416920729158140806176354520100537609779392411903268211767094366844469051672631505813335299553912387200383224368464974154186760967195155074914914045274304015731295836872034424657552504855949130246749568465347889161719959028553709110741496062845060168586695741502114384255927980460510953866090868342238089232697706974771011836805121311437838935729865365255136941530965021472501124445982399292596997283760569363444848222499855969447547312450897242093620638217674570208893255135013744809340632905521487597249312324874911188853815706195072487570012517411324544)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180735979283409343892268944693402384990208 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10362
  rw [show get s13 10362 = 115792089237316195430350746029950126180735979283409343892268944693402384990208 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180735979283409343892268944693402384990208 : Nat).testBit i → i=40 ∨ i=44 ∨ i=56 ∨ i=58 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180735979283409343892268944693402384990208 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180735979283409343892268944693402384990208 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180735979283409343892268944693402384990208 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=56 ∨ i.val=58 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
