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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 81000834017453136196747268) (leaf 95118293082253))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 98416425328771))))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))) (.fork (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (leaf 31337759285257))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307817394313) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (.fork (leaf 120407194820755) (leaf 8043618172539877081226)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 85837127663781805736280084) (leaf 121506572230805))) (.fork (.fork (leaf 121506572230797) (leaf 121506840682637)) (.fork (leaf 121506572181645) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014166282391) (leaf 122608365609119)) (.fork (leaf 105014032031895) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022470673) (leaf 35736342749213)) (.fork (leaf 53328528793629) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 8265006124671624741008))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 98417767637123)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528894275619) (leaf 55528894275589))) (.fork (.fork (leaf 88253503491431971867082756) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 97318121824421) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128104984289447)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 128104447402121)) (.fork (leaf 101716705222821) (leaf 97318121808009))) (.fork (.fork (leaf 128104984289445) (leaf 128104984289417)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 97318390292621)) (.fork (leaf 130304007577771) (.fork (leaf 95119232770189) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304007577741))) (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026049810447))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 8855301943827497320592) (leaf 1466419))))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 33539064422427) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064504349)))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723839311925)) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751483038) (leaf 35737953509409))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 1613893)) (.fork (leaf 55530505183301) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (.fork (leaf 125908377215173) (leaf 125907571875973)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 5302198343)) (.fork (leaf 4899528711) (leaf 6912860231))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933703852103) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 44535388921869)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556881) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237829)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 122610245066955) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862875) (leaf 123710025195679)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))))) (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 1843297)) (.fork (leaf 53332689952801) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025179345)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 1859683)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 108807751456828358694338600)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856716849))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 8892402629997261095088)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))) (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315)))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204310388927) (leaf 140203773386943))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3211529) (leaf 3326217)))))) (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3293455) (leaf 3326223))) (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3522833) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3227925) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3440927)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3309861) (leaf 3326247))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (leaf 3359023)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3326265)))))) (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457357) (leaf 3211601)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3244383)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3211625) (leaf 3359083))) (.fork (.fork (leaf 3457387) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3506553)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12885426183)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12886007872) (leaf 647175)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14228217940) (leaf 15033171979)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664323600) (leaf 13892714512)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 10201194520))))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 105564659515436))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 105565196386356))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [29, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 54, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 2 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 51 1 (by decide)),(m.bitC 52 0 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,46182978195473,81367350284306,81369497767955,151742536912916,310099059052565,327691245096982,362875617185815,433244361363480,362876690927641,433245435105306,362878838411291,433247582588956,59379265671199,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,393665701318693,464034445496358,94567933251623,94568470122536,376077273894953,376077810765866,393671070552107,21208797228,19596021805,27651444782,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,195734815412282,230919187501115,230921334984764,230917037920317,459649822396478,477242008440895,512426380529728,442056560644161,477244156055618,512428528144451,459649820430404,512430675628101,512426378563654,398961164933269543421546568,55572861001,58794086474,63089053771,55033827404,63089119309,63089512526,63086891087,34536232497912903700561,178141555494994,178141553659987,239718501879892,204529832726613,239714204815446,459650896138327,486040249208920,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,32174977212080062009455,208931102888048,195736424386673,477245766996082,490440443531379,543217001664628,477245765030005,490439906529398,472846644777079,490439904563320,543216462696569,208932176760954,204533591281787,208931637792892,490441517404285,486042933760126,486042931925119,490440980271232,552013629591681,34536448719079703908482,512434434576515,525629111111812,543221297156229,512434432610438,525628574109831,543222907768968,525628572143753,239722258862218,244120305373323,525630184984716,521231601340557,552018464051342,521231599505551,525629647851664,525629646016657,552017925083282,33021399188,31410196629,31409672342,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,26576785567,66311590048,67385331873,65774129314,65773605027,65772556452,67385397413,66311000230,66310475943,66309427368,67384742057,67384217770,67383169195,60941766828,60940718253,56645750958,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312835670199,257312834621624,257308539654329,556419732115642,547622564827323,547622564303036,547622563254461,556418657849534,556418657325247,556418656276672,538822176313537,538822175264962,538817880297667,279308438048964,266113761120453,266113760596166,279307900653767,279307900129480,560817778692297,547623101763786,547623101239499,547623100190924,560817241297101,560817240772814,560817239724239,543220758712528,543216463745233,279309511921874,274910926442707,279308974526676,279308974002389,279308972953814,270508584964311,270504289997016,560818852565209,556420268658906,556420268134619,560818315170012,560818314645725,218839483159155665702949088,379611858025047785011482850,275657520292919820109484259,33946116849130403926246,295012731564574974149791976,2416686261896018120986900336873,2505817944281789580023870296299,164844231180928110042057451347925373171,309522645737434884140306676,295005647204103767823323383,311907879299243541086212345,23909610725211147211002,2416152828,4026765566,6174249215,10469216512,36780085506,38390698244,40538181894,44833149192,3490025738,4026896652,7248122126,11543089424,37853958418,38390829332,41612054806,45907022104,129756600832281,129756063437082,129756062912795,402469848453404,398071264547101,398071264022814,402469311058207,402469310533920,33650680691584670011681,31289353326164871090466,33650536567599693697315,33650680682787769553188,394124871286943072905269541,33945864629959086248230,191337842970919,200133935993128,186939257491753,472847183614250,481643276636459,468448598135084,481643813507373,472846644646190,481642737668399,226526510551344,235322603573553,222127925072178,508035851194675,516831944216884,503637265715509,516832481087798,508035312226615,2337514919485463383937099796794,2476167837747515523381427867963,2525699946428766109927489311036,110874169661,3179177518985515584926566912319,26714110299565811962177,37635807919851809476931,257527913381994995692802373,2079954478262363281442927644998,116241502535,111947714888,111947911498,110876397899,20203726429766389912307142815322449,295012141304800008190693714,473913975381508598435877203,494455678061052546466845013,2297839181240535331792960917846,22068380863841420033864592079065431,295012731600610359648588121,2139382855178826834701491671386,2476177510334592010144664064347,113021456732,102822875485,244588337016604172855012456372895224158,116243075423,301056917940763964056211809,2416744296976998214624686018915,2060145021258005580073207730532,2416735832577565334771339530597,36750364204313750999399,461828554846805749273661801,295010370147117758516138347,278084965896596592349352301,102823137647,85080896402689045516132031130746425716,270824767484555028476170614,113023684983,102284235128,2436495720376259463441191375225,297423793991242605182685562,28042366043830084112764,229723062631056051436032381,301057360662582140735721857,30550979072081988686212,2535602258997767020459779199366,102284431751,30551231273664879989130,2466273990020326973536880857484,110337495437,3773388737842498116878146539918,83086161844304760700203810415336296848,478750269027835068952154513,102285480339,3819501137640591765,101211738519,267200943162201960253231513,295004909280271238586569115,301050571450086497807700380,308304126367774272855937437,2525627403204806843238224007582,113022505375,27747218134252147839393,2535609513438380717716632736162,37783417958417406103972,3783299521305122794240196153765,8600633083084024076584563507335597,308303240906006947791933874,2466236504464184582819367489972,470287788290532664729211318,105505984951,20771653705709708188292620749050298,67797605706495997883648211980384342462,301058836672367999631790527,309522645683378482124132800,301055294375075096216506819,309522645683402684265075142,20771653687573164220604610439745992,27009186215327559356873,170161387157184808187556202357419348433,461828407236833154376339924,10304702164991478401066422056653271,111948763608,94768894425,301056475002715806500065755,25475914766627096899847914416869852,37783526058004213338590,102286004704,3773395998924588214412358717921,106577957346,111950074339,3793203041324257920268678074853,2535602259293131203978389131752,3525797111177821447951515521513,114095002090,299846219936483630902153708,2535609513438380746302056534509,309522645683378480244822510,2535609513438380739706865816047,3367340786149004507199609901552,309522645665377284733538801,2079960525695456527984223687154,165507466301828424719526007485348647413,297430878405763610013012470,2466237713242430244858865783287,2357267556533577324569389634040,2535609513438380695724521132538,37783526084398935413244,2436495720376259463441191571965,2466273982050450724810612576766,308303240906033336071000575]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46756613396253243910172914525830192459915259920555003125820761280861471219734297804172630025079778553485959818042801568689626328892124936142964597193894247647049127868966549630837359859902232976345996222333058510166817911325364991777468572236014567371122610870169637178930899850680833407726079458825870919205411802129650885253156809868157281223392738807639847070950618244331836764385044356270203274380570741161948368218509743099054895538289056919753508175783112231569188004784319866200742086390940121667172367432909638500677506341076724323687711376916140706371746357144304602721168141406962469107418597033545144226666252050951915109013584391252454629176581178192857106650309484582294579769673184142078874584167356939424300890033075519290526010319017722130148779030719721453733647155761374526824733170486969903409972896802433720232955216977867813213986799409118383346716062699523071323114616593207144869177327129428548469463137177400510480441882358576525732554384157536433373955829493435832928951469736005891237055809687722378408393983911057885198457739085357795573854450744320048732667111879605607999016537905262487720249143406299159512258635608256302619188647898231045302763244319315375703016641032648887199433475816528326927120070936806538323341283758817063904030360541167307614357812123432840556634200296330372906055581347040957324029886457110528816800246619565223946852990807296025501779499596377812932728605467852614607652505958482361309961023064823081786572368231752452303131256462182229303934254490334974400044408379939551595579554487718639586942869533792973431831320317285899967339979005538375732725819917981309410924732905990427940676715951271693271184414927758860356001062697262061253326670312909208426974039885587971000137267130976157032789239622546271206195584244255449744699293621769621366249292107714743206329147781119280476845287922017299533231806836663166534179358533405160182152120770043804428427894175691954467805919675636546975602697394870869810494416040799982658067398085868627568938459509243353246515151401918768562641006775867955936885893138224617192964206891252634461639430218904347437257388605498084698819415017429546218005767231178678442755301765979055962033843349833575166012119010525949161598775511652603964097110065608036351022579158537829048367083496116738925009443839863970962553960745709902455729242086950776597352591422262282139302316607850228089666152928985202939273587449780142608098190471890599159532205553445864380381228219039392580244115959659559419338605397819379095796309317123620620765643572789740287527041070533276924717922680868693397361400657186072098371118191565392271339039086156233886300500054342479570336211519666778154485043331577234018912292299118510523073681332814280680578851057522737681590320099296159715119087512880740121787292425785161075076970767812850889868791607408718030308372968776050561679315007584681912161836101771355090119420916820442586273641982541464277173272114271205301797334762807341394787111917307125681979641790854669872361839821126747462358674138432901016389544004646987500026865476883719148702342076108274497719840767932264804955377596735903087005197898016716823159342886098600138776024595707456289197196861318724101409156777012520885623817093945600218723516608891390678930017022605773353217811369472431084907534263867050582442216603290327515875811240977963920202464702903451575795947243231267317421900332853293545499926433135660860409813966319677860294011349554131891073833564381512525782119399700885712071674396115977908672777798924219347188650150900669018700092454157171926601885176694625179618102324306062403132325440214305057247086888342889811065710273980783825373183347585207612683362859819596620776679000046327602631859843232311555659425150655423016491086549398282584180274996377984936847366508373465565389275336473768036192716028460633047259838813718819754995360265415586346777217348619290541314381044043888408077899218081659378685220968163231847792840753676322921596259383129777303434271382208418045804173222122076848451578314189913988601947206749387940765347479225446965896749905486017641909605261092340014092912031156651849815254396438513103002961420435726848406592489286854255767210925634958671326105392061136120890835927588929361763317715462227087464148489279570581805058831105298408296280802808184848223274322012689229300015553068609434841826543433416706)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [308303093296051949375623680,37634654943360616010241,2535609513438380711117683921410,309521760131528172617110020,295011697718145550341771781,23762234693481031799306,37192671561568915329548,3763492480381408740881655829005,37487819638276377055759,307100217846256132972483089,309522645611314291016176146,691534197451538212190534726467527252087318,195869154644657168963539480,23204007592449161808782309384983066,101212262939,29856974740725743986936144111047197,244588337076039802588686110225809773086,3793203039553154298817187156511,2060145021258005580073207796256,309521759915355386745229860,301058836456188620449813030,3773395991840173693417729036842,70456386216624323759461067773664432686,309521760131547963826410031,111946928688,2535602259293131199580342620721,115170382389,37783526090996810486329,2436495720376259463445487063610,461828554846790351815905852,3367340786149004507199608328765,37635916008439206875716,30992789678531565930422283925426757,30992789678531565876414272769593927,30992789678531565930457468298039880,1938453072505124126963317885601132298506826,479948568225676996370371148,301058541254246842370396751,70452816175774495827795735522111001180,297423793991242607867564638,479958604479581744309408353,70457359891139638563532955323616924260,110873776741,115168023144,30830520495764186410572067213316714,696982703574227489305465605738508566008427,308312981777792938081489516,461828407164757958756635249,2535607095586705433272448356978,301058836672297609680687731,24502240263406274219370601326875252,4248764971648702732978275488373,3783299521304960605267365433975,2416735828444972180940004954744,114097164922,696981374102783355927101626065835537732220,2535607095586705468456820970112,227305210955793596409877121,276871759909884336914338435,276870283918123871910335108,287750321236822341767762565,116242879110,3733780710070000138483015848583,29856974740725743914825768682164873,309522055369566930322854538,3763492480676610742045980365451,28558900509164714133691705498047119,2416716485631858351272060949137,2436495720376259463445486867090,460609887939227939716797075,115169989268,28558900509164714133691707108659862,5174208487369903609687018976162391751464751771,30506011840789780536692826153063068,85080734083956028483959120700346536606,2535607095586705459660727423648,1203382022932770409148087100949122848658094,301050571432061101766021857,526603042573058243859529750585421516132359937338707213323496756025,3783299521305122734857977959305,102821303178,3783299521305122770042350048150,2080014525801965732134944946546010033034135,301049685988345562901713816,2466271570988042082564615312281,3169340499331282296842927215524,25962752021863695313034906650448815,3763492480381300654491941311409,93547345491900666583027276705551610040466179232692,162184964378319173067663356096038966197,3763492480381408776077034001334,30551267089131142353847,36749337333016075899834,3109852885197285618142229107643,67798417171261757632956485501488141247,27747218134218052375489,421290750904513030879463192426291606451189953836412850660810560491,93545338343162371904140881559276081172390945887215,305885979580639835958940656,332930529467238711757625870065394162856625645272908032085893058163889914024952,6277847115845969451617687623614252316580952943183774749690,22067737074572339454134351930070011,447626658012428991830011499400031774616519427061727805110705460223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16906890889754041453867202368462137565802582847539160746610648664970759401823003360453999084736244458789323198715327505043819340558688254768067762455043634540826270018630044476228521985243895725330615645404521575830055570299346239980499674256096123215323554320291724478649670758863083341128579862883806317586227062545869601507748819420404359171433856031263803742195210034698743430096814823343218889834168966393279342336683619084964962477522087717388517627204864192415576352269157304787672507766816160223315094912505023571391813224089430618924131861096349488428278518829183018606530363391451611503496512338001526244162595441735569935001314384241189305293259901937838148201596855673602370847428655577699404517790846034508641707481135495489567505158826538329993368638213598663407187064781336461024166131930400694362341119328737861446626017397577735056148052513825726052138699087522417211061035299649740027655823684691757078994456325384851178223762569671430589172732725877357002302622862037515459089017049235208732150465652883312547314374659435402909088421057694688591498064433233503319688547230734015442868528820438933451143685078721946750930181563895889136276045588939866420545474174217768910955785406526317606689279189888699135373943107528290874428723218154650901456082196213271191366896220108103356119155979864950259100564436578248551001504778475298212932942435228952621001884078855638529937148396105675959239990849765496772599442391692612627560442375287312661413611440139678238302207687085529418087928010606245594844503855346200245794233149602696172275470519901939895394179262032228557750852043707805245420066074445381328812279904653665988997890365180338329944654132421256503566570745984669534789081764955097646168225236937341132232505864872452187726726572558498222142779723669106531577515205143513885723834137888592476445497635795007043293952045754085253111420205028371528114408807663438609916526782781321905982052455533398059384296239882175446427278216846517410465246143603246349115791254271738117115979230629996233764181907134587737272143759035974106249378583604672751821280591117827812830304325814624518523659318882131098770295553402149206865868573818676091692676559131670478190344090546477950955609593714871153740361291443832928761066137794926407393337519157940140786113362120617255824033267384161532930737204872561310273017535146225038597907584722766052031765766146995067081995889629101656647771146345983891628445483848207368466234104781639179190480981706501621074354541421703226599391534466032079502290301693307992243826678161096509130854479841412866909206700444540049766357292629883464762239848711436449517293582495103720868259736422074752256178779395691001351753736106127195986859740407486095315590039980154296420200286037877498715082058524784624538471249716025530839738127594457652863487083491897825243901838046507039441275109902406499778996836363409440196741051875065289267821495311609775908778802057026575674659655939271264213681948896933580095365352659890647815011333575071166726231186281958557270817879728969735850786573646114763149738904589116925574950312870357402057844738233728622643971453335111754558769469374429818003120865325919398338929794898703884593471937463194299437904022589531095120546279019180297423508200649745128104908997105098502403841522002822856)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305885979562621034839184430,114094019647,309522350517430315079472192,305894981663805400258057283,113020539972,110873252979,295005647186089369313842329,253900692985116129179112611,28558900526089675536221329599468713,109799773354,2268127411667032521142139196588,461828554846790343225611437,1822468994867658184605565195438,309522350535497504375313583,24583548243775866126092999677252790,305885979562621037255627966,29856974740725743914863152077509833,295005647150034184015811801,93545338343162372147668460598737994898607699268869,2535607095586795566837647447302,67797605706496000835523644320311874827,309522350535497500080346380,34831632655246777521422,231611126127957183462288211512219814786253985228678615890899023077785059333394,3773395996563080669823899800851,696981373615926283982748220930853237167380,111949288725,2466271563903663596975080740118,301057360662648111433389335,70456386216624325530816945786311742748,32470161148251430589726,696973397761173752458366480077895551161633,3654553748068777187027413112099,379620269776376397172643108,304682956502802060767794472,3783299521304906568672933287209,26043881735241000870702729293337904,85080896283817780883480220993607144753,304674690433802035743036722,696982703574108634964908876707067675546931,696981374102783361978372380764608531010869,116241962294,114096772407,2436495720376259463439580763448,23909826915584906827066,28337117550869238256956,33649779844097590302016,36601258895891119215938,20284846164662158320711406885868869,23909718829193849738567,232140766444133314494666056,33059484033738884519243,3654553752791684163433583875411,16772098722737419833344466591986353492928370004,4540129834176255318,32321614270791040505176,3783299521305050712447506158937,46773628239752292384026725968242051041035694511454,25962752021863695313034906650056031,295009337021325854984934752,2436488466673677744489534002529,37191554706249824998755,34240472037204135482725,3793203037191682791817545258344,3773395996563116707419159270761,32026394321216353146219,25962752021863695313034906650318188,37486702611429177890158,459410703171527897864082800,421299188261089483122590088494768935542544333646422761050561975665,421300192450265540038943916126319235544858812692960625217045402995,421300192450265541500445553457222153748543645409243644872977945972,421297379940832281931180840934140996497121413413091697267674846581,421300192842632296293771709547394363907891474198191996290165249398,421300192818097400401649582036875487537114679805887873930054997367,421297380676519947168667383603213890502560265950648754042593219960,51428123617904954418592107574736224052279004979310180307441017,51428270737476877543922509976050830481960632378265909933249914,51427657640486404531007423813362134623989913282190491507889531,421297380308646178977618906419507051383257651205538876846060737916,421294166408064674394790143588856998018007392755712837039735313789,421299188334685194986829220138672381107099964122912952473317938558,421300192450265541501426808025358455630195620946142294549326075263,421294166064743763950629757009956314171916369007104131682004243840,421295371464463322899167779039557519047949421431117768103996822913,3451282950033904230421922657846654481204875448931158416176343403599234,28272909926678145190127455160604001280924647450780599697040948762795971971,3451282953047354520898887048701984830698308311150764858473215597876612,51427927416576663894997247395794410185976742031696438698055047,421299188261089490795652101334628220494515079758651655496345720201,3763492480381408751883483223435,20203716526246517828588604154877324,32174472690159508329869,34535655966782998517134,34535655962384952006031,31583672463447323907472,29517529023204852635025,30108185121534821668242,309522645737445879256585619,36750039967126250624404,31436639013189729228181,360275537912893099765470614,340930363327552033328272791,442485446296811935570007448,319167042423477278177629593,324003336069812544786797978,355439244482730615270086043,423138205676134613663028636,3451282953649882691792182600320748631145320275556404379744127744873886,285340291935918021595534751,2505817944724565500779637282208,406213243949297436000261537,257528946796054668970464674,295005647186089374683272611,308303240906033340366493092,1901697158710340250883289224613,279289906697023172663088550,297423793973223807016080808,1257898213499540007081870235049,3763491271455336935668464653738,3723878398533908730530352502187,84415795567524424396280674722102875564,454574852247050402700891566,493256788495342665231177135,493257378863210619048629680,4090253029095270880087980479922,4090301394983969988251246466484,4209126711137056274081923863990,4209143638755366494641562391992,115167761849,115168220602,113023030715,116242486716,105503954365,475112864947218479671547327,475123491568991181428037057,108725245378,489619974782594029768021444,109799380421,109798790598,109798987207,109799904712,109800363465,51427755732175102862546446356414662078225270714539749787702730,51427755732175102862546446356414662078224090122919032376399307,51427755732175102862546446356414662078222024087582776906618316,51427755732175102862546446356414662085479120780132704188765645,51427755732175102862546446356414662078219071635749062329079246,51427755732175102862546446356414662078223204679203494317921743,51427755732175102862546446356414662078223499827108673670747600,51427755732175102862546446356414681899773304263904877622990289,51427755732175102862546446356414662078219071635749062328948178,51427755732175102862546446356414662078222319235487956259444179,51427755732175102862546446356414662078219071996041434055972308,421296174957978442649980488551748911754727355859431901718358463957,421296175203219637748151586382882891134071982988938930410076116439,421296174958002392277489846910488479910798095923906908385459967448,421300192695449857146965771690515058647007972042517913968206812633,421296174957978442649980488551748911744808119509493869339893831130,421296174957978442649980488551749804289688639990044019590685922779,421298987491916662904259115218945802775056079504828861335521859036,51427755732175102862546446356414662078219071725825456413742557,51427755732175102862546446356414691803293618546947076815984094,421296174957978442649980488551748911744817790916050786373291742687,30255578934535570724320,34682797512225863112161,4863953572553266660,4863988756925355495,6277676489913379300386391243339633009257139090113384814058,6277676489913379300383067280914228922551442886405163193837,6277676489913379300386391243329713772907201057734920639984,37783417951811477476850,295011403236843491831715315,2416677798529620899475105158645,19797969280834683930549271726265847,421295371047561678059636825438824963417601664726573758126054839800,3451258267666509813433543937233506837230501127727711857793643073377785,421287737797594343250045477402728793449451458475761801601459033597,51428074527164005704835924107451864106535019567317323015919102,231610021551937846974657324639423829162776960717041036784280594405098364737023]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4388538660773922026506510558041922203376008201354491999354938334303153287821658806005946441123999002171033039664496264958920420417930079316081813358066908713152254368168570281382782883381361105441986422122437147170292124130955698357119108838924465780783785991861192298054824358966512694815767482753953755909593900514349665921282354610853323632809644992054225425490674206343142278483010271039886383868549474709658554174323308043148739505141848109265233138979147888363649410099721401162225427116932747263317345156112104540079760595551126594623967545559796380076028929084522181764422985835261522074696885709749052620300040341035352748049615873954618844444437454403875697646164694203826874153412645977616655448514926985365435967925283820182099080154805387896909141310468389618801993385737250559423539783894394738053598422882363261649239095483671832625145559452951669480881920022502779073440568442693714387771455071807498316538337945131944207369887243402788267857671350057668751321350671704157775302604352676185719795428918461831500517790082000484551884713944914615403070438813091712932857039131701299644041734458904110552791322190006272337652816649550472082673592965609022385074467850156036602910547316796812293799597915342118347906705693719325802188003682925631010545118196329612292465388603132959411589685292884178177509243108690600678590724106646482172080782038558090431980353691756757040101945661563678072305836507462839107424504493514274282252280909445284480773763415163957018454162526652836810417660584434273861516460568633878329322255575826553639189223659148744213210934126310248601068065173112653372750401520955883720312826189068032422939655090611405897088252327052815072404584261651485930039570618389880479701540612415387348243510115872485402788012638062927212332958942471367873329762331809914084664136968882993237856049879661647650182166948668838873122560995832093151703224131356160909844966281314412633347396333651074523512374361124970164135658996770959496023980526566244708113738010696087842628264598819570277409577154865912401782571153510867074425760229603640062907975732829522338148040169148297200247464496409537564230417981460228984268809472413527093245318731350033727002827858005202335711973828249604072060853217269062899848964000751583498627747223079531545810545755470183045276845482961324883184928943314522011095240740163604978098773455854393575172716613284785173397788304459530334908310428171832645356413442220087533664533380622080656773175417973683377588895506787728508566798499982659726558507710642527888301082603511965062679339818568858515749926673546606964028072877232534425315602876691939151681138267532628574377456378666718234982266064784031151697352857055966577904158273673112591246010323659281603043996881760053110866134304898782405790985744807538192220825064345913855556494933141958140233634870365335159623478075820193811574780347749735668776967901252840431808974256802153802231150946845751268305404429645800951630176005855250383234671905288394148474607439606005954851760091225606242099020896197195186634265710727371828841527517043672466063459000556090536323805871935040434760191337638336310418787403543095690110584717979806679389894308848060925686675627540263433937508978404699408037400913991571649591514988145467338742303778435382539814095544104959710104150739746542916172054470801503023758994028436657145039230206288935923100568111094027909501782765495387151777923995636300420084353746227600343198332500916354696915143066443249006779336057773265775098415123262485509475123131313528027885934775304962314807647459917804578495867972789601306736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [285340734711818994744169986,421291755240790692748385368032997558255963625096664372715787261444,308303093296032159240263176,302264220284781501363099145,302264663006639271734515211,28272545906508845605316155045181089186088607594601389013654737225948468748,1897363773436079567457003258169767334804880901537464583408329402638221766387176979,2525695107773648276458404779540,34240472021809630516759,308312981777792936201655832,34240327906621554660890,3763492480381300689674971223579,231610021363185309409938350984527150226151516360243598387216185195578152982044,286545674791597047582168607,34683139858365310703137,302267467019816075650635301,99064256038,696973397598874853089400212353379520747047,696973397598874853089400212283006481110568,2416739461273719753907621893675,27156778182317086840365,3451261559479093448039184812243413328451837059574598842131331675461167,2179039251643550627919248627248,162184639830051325739460439622682809908,51426725805370403228754428030021322138291664502279200214226485,51428270749450960458574597584893620316404991584354375581439543,28272990836142854035983036717947818054114787291204906633936241804742891064,51426725805370403228803435337809331441297777194009877527533114,231611126074022479984271149859439320869063341266290107504755328192285146224187,3724005336778040008708385936956,2416739461273719729718365951549,2238410805652363463629657445950,388084079814264776556418623,231611788789974517017670042012959543337278123332531398159336613691401723844161,2436488466673677744489534297666,85080896313483610685307660605617280581,421299188261113437499979768178942987870499136055928717951062382151,411048357058066173695497801,166173297343346817027320409715485775434,34388838702500582397520,28272990834496144005334592356947624971331917293110539584009839581148354132,3367337156862788462685952022101,279811905220486822755186768686405523031,84416120135610193865603353880189965912,10304702164988674459872449950357081,730407740523206884756173353980178480680405109604226660,2416730997464582686614689027685,2228558059927122110506181629543,83764784488043968416589407751171122871818587951989646331876980,18499736594158879659962358762182261,307092543226093552830649974,279289906678997778231400057,3451189148037892859906564803339150630315231705100703271503819911337596,51426725805370403228797990819695088638168821390450359784576639,36601637270827585771137,37191933081186291553923,549962108708018707482251286044621739857540,36306615475246240863879,51427829339857761459229330718172675552052290604936749882152585,37783490024808610928267,10304672454428764718536550725424780,309522350535433726526887565,2337458098201018016701543388814,28272963871258065907488544640726896491893628591377262207871841769534920338,3109858921414632362678089488020,2337514919485481402737951381141,304674690433802034132424342,4040787420632753455921579234969,2287986436843855914930518726298,421295572503388296903403370316206672906061394075636519343576454811,51427731245174811648208620821450348796789448336067399804917410,4107742508908418723,2436553755900015493231129433764,3451251684643919689110292555207120190663341271559421935839125498631847,1822468997229237788991648175784,295011108088942715088803501,2535609513438380746313332135607,2297837972314715717163786213048,2228552016921805903403476981434,3451269786801184476948618374496676282459025059601759709949002085963451,2535609509748491449034037270204,51427265279720844736216521180986441666196701945200259259307709,2228535091960079097015898347199,309522645467177120492656320,2238416850724183394544560215745,37045314008291889780419,127330231001707671525001521563214980437110065933164121970780493628298727059007582078637785,3451292824869298656736078189858340691275360289352699960228367381272293,1043089251758890388592028107612614539728647609208448040035652855024100699962234080619388081915,27830807180367581661112800878708477804642275138350569394266783893980944136,30506011840789780536692826153129737,41525705268014805379275611948864299793437618226286517772849938714914395923,2436553755900015486634059667220,28337495925805704812312,231609911272297396554210420232912630225669482540214601091031689954405165438752,1388479677854690310573247434998737802336034,231610242556113819196796062952489592138603660561000119192637814872604446955304,92813918153649945086874054110518015605084477429550,127620817261368756886423899642899961649,1039006226894888680765485906343426362413896771854276402869457086527427964374262460952185935700,421297581494687717864647352357988267204714577757818053445004171094,2297896001934901052658784933719,38571000715050911854559679665574746518437909539319110280648546,1043089251758890394019782304091784533783857428824245892882479304527700058152728677536794810219,855652492013282544215967610459247433027546367662335769638129508459116602128094744306551872735658380760950,21371373736688534675292270098352746601658594105402340307798554654535729444754031187848,117381701772769863990483338628538216613413003069512314465413458577864520932747618468763547,1043087759789181151991451510693481761105834921184341425133781229767822231843903584716331128766,1897347484430630499852128080369021007850797715349021951687707267150892783906461640,1743228744423435342615979431883,29856974723800044570495395249559500,315254231846731409891238670757055904869167831559836451672461305287007035541944507489868461342037891914073443121731571,1043084774999748713002842429121075354155003097693207566174108215333162683811844845535866787835,15543174383785323047555199438867322969377874559117136036081066605333328000921984440319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 304592840435462211981708866222535333727468123584524829325309051459341204390820803981461627584637669036546987297755050696287400604696354270508477202488158769103718557569875077165951217261443674239929880236974688062068169104318898695981080072211685979059313823472022686225269330766565438965764039400389820112487248330699743008250448752639805227700971006925307915495462174199108137525514328167367436746466681937339580929813547825131641587363452084562271148090697654691343464984651112611792146823315524324184442472128319528858453816599032379644304706345881576780908550644516657951071554408382076263104351184931317815027070423019489125472523534543765689183696513692014193233209504629380585039301576424593333241229322308736455362396490505270805641680465914862857402653578359493608430241883181144633778869822071700377568682553828520959868192771531861648277904462055001093663363916975666021181438658656710550498425918971582135320439510028871851174180321986312727662273946835885759527630243230999962892303235554500083664810579462477951129276978044954893614567259824882282077467333904375770411192991555891972736650969474292414524735624105214792805779754905809042292850238295749473725019913658581145612696341917518467668192758785685929177023413742675811936237342625810617926809555606057843701269807170037967389909332581457835571471885147877736951597780080692323077980841341441142154945548670898341922797435267272861558989821297276486032139223057257933726271515068047898559970834959580432745273415338861165383484975275593313281366241160320184147264081442551699610971662408096715261372785054427916154190163184432039152744686254515018943592586104099970428245850236000748497921683020937444379098440010237983734245540381659965936597670468686399853054606582364265110526458308872399541928552864627647154702119384997682975008384776022211843821278484713357766696915978151940086870874632904115065914544607062944732734949413570268894368665471894426965446288628115038615041107157488192604621235236179771424908224982476200398599706428626838367806715608269224411616197932900299584316951556514057157088266004086783277196372041501530725397849312721507108132290977794136185191146331604085380352713680057495079004195144557955195131485204701647814915813576930118991228790279610120494756668327559006561044662127717071301472974476393591269348995025973635973792457769195385181710660493227867671718966465097154700939517115720253934555087766325639809878872459095744321016000236291819177859017267842174676645159480336507559771197180343043522047228352031668516283095141444449439538148155572229820584646701655442253685622624579451867987183239791338924988211118473305460106386914740238885138981218272649400177918478386858907381944415737507915645621370220972844788297581976228636763466850533059138761502163603831851669014982388051760743245470956620343297304122090193728551090453170455040105250304974598074210305752088106444953219685812077039726652400445868069670143643972994398708176920767936512268562125092019408182382273783885746690108686978267682859756818980870444448365111469896092012233266286433116830908624588216448534987356873012275534284510953576909403063551283189354245451014170511454593907770899382395519550237042124548826637292864941778414441485744809995855746400)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1897365582024313064930263111299521181219206480758890168185277124840446018465011955,32911838036754411624692,114321883712410851132480703173998287094,25475914766627096899847911732517111,2228552016921805888008971622660,28272734687024206109202192703652607420199096864935738955430814572900391188,2129514395927336236758692272491,1897368295902011169911024278037443210067789911591903885878187511405245368739273119,127330230986886284212999017541738365157714738907592349675672724232029056745887371053373861,421296777829506159138675807507073677148173741153122554409085442471,1897365582024906190339360462772584735437406090760327910688235771501626500043479516,4697654113212472232627648425043535129733701349902778919594857216807750459504708054307108225786775992297036269,6394118513392978448819844402948660674804848655341993108419002696582705784634274015809906045118011829222456189724623981135212609167577747680050027007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 34206575452214674858860266346139773775825603727891261333379188074456075561595536098330047604564645147543874881112191442707766641675580163751807088096912748435164609874502749903020503649599067308059625886402597866071735164276582694992056292603814365107441973658165278841058239780252088501259086711018590197250898842268498152707580954080348063826932508576288363775082252262402624664770531608776786879580164440407692772842070395656723959667296101052489587993893581007536345970004402536824725687897883369865550189007729605278541763571068437618529390529666894962849324824133043235683519752197673093458427628077201575113850307148180029781243224830791701100043522986181265623252227125965631991937819230663307332967837516915358315071222407210148573744542083469136368245865068460842646805807398954306506821761571247757207025180485602255051433754194100362870659237930142260890433513432761255745124083267595167407916314171448340611863584874206560095810478984161713584432615457284147177300067082636387636821718713799743732351724635924473043854824218365949169885336034168510807735325596507810653651330604240820284311418098386874166717128686250005953948733281120913159267704630718406960064522214629919774909291003106748647097138720242331196659726935991731654679226871251128506598625205011168573719357457007639816067255202800091974863086759189799429553471278105786329480826250746884964676227694711847894085743715774695391773023720385774886142188981617880071756438964412731513545027511267343513898061589150313529298637628200387117115164353758322992653605185637106374412668637342240379004222949337049423446949948952249808330151912736613291449168698032346020562121411198751866608343998370104217473448883287898006701145224022283770057948643650801551768169193997173138786031748606090168215877305293610859332685154404653456134898947599882367026119253438565310634891375638004133993270120065217781631006416522352105902911453041071218398674393504829095761445927097738821677622761230114467638372733287789600404814611905417933765773601538140496771210982939560958053526839503771042042934317564880596355656164245829318923300561821219575861551627782257449233724206433858500761155931717792553711277761959566185279423039446844986193052785145341829674862983720396169579549412610145242321361147850483397381677009633570763235462497298493195793584960951266076841082567424008384405813118255133221266413139811392114117030683129968392476021388883824397817516383424567739658209612433988591024756600243817940503257857655629050365571351970356801642862942657115927442327212539199239643931471791073582276500716440394443837226260864865450908751319823771351509660719679625204071903363813831001008167070825362003222647281081548500234079674880288028430293036493756565223757981663977428411906615523238399128186674252)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37487080986365644446262,3451279660431228175666262652328064359648243686643230272483236559329848,6277841117842580801456754686061606197074477042494141241917,34831632655242214119999,2436495720228595419067758451264,27009258248725089688140,297428959638095568348846671,3451292826677398306419498161747006933813735605047325468090589968210512,295010370201167567220513361,295010370129103360006691411,276876482834883922386098772,2535609511666376301565629471321,51427829324890888566732886658578290101406816282680965318711951,28272950381402866019759522546820658165502644679657915524667614058173962915,13955308070362652726132898336479908,309522645683378491520424613,3109856503562993133419739552422,27156489905753658497705,210378477368560881979759274,207956493658659112690784939,168822178809387606603971444087015479981,421292157171473160079085741518628776475177970703862681378254887598,1862070986719092325309359889072,31879811277092125317810,231610242596570197457510836484353315321272187066707984083992700260168179784371,209169109619915558012525236,33101942368427631102561061720890037,227301668748550692085340854,231609579934498554818937676002426544121349662782530074874869451940089549953721,2268172147088005049414071229117,259947093583189105867266751,276876482852898333780482752,30992789678531565876414268742539969,28272707720496525065555235736939857393988359612169613447201378726634199751,2693894148418124077380078541514,28272680742444085137652631230950423128295198413196450962725765300943723213,34481304692310739782954165007096527,301058541308287839143500500,301050571432054504695732950,421300192450265542597553036023535644282959245483354559291275483863,421287737797594343250313086345111160927149887095033581941141412571,3451289536471703571450717449793925987042250236028274179864976529169116,2436487257009826217531498339038,2228556853214911784722152954591,3451282953047575101481183488474644210260284262227612324819863285930722,461828407020607583086942947,301057360770741099560049380,421299188604392429519375222281116268728190156262684976701699922665,4050661917871631396599383661291,309521760167550372834745069,3423140386208717551,37193104124854432078578,309521759915285021760068340,188758245887610907264672341348112571127,51428221658716223126777070455011626031197098013437735510350585,421299991828203307527619774007314525399585737302309162201736682235,3763488853161210035830299433725,10323273131373531958878941419881065943535282471914682129156,421295371660634724751414567666131863109338608724813397142889962245,28272788613501969782514664849709282459548528655412869997556755490642729737,94767127306,309521759573011450078993163,261155133526676654541413133,421299188334649269084152753695969592845759174460122238915374881550,304676020545159103629892368,23204334450932379557535878146890514,493260478438632557954407188,2535609513438380730910772796181,696982703330798934589699265315005591984918,421299188334649276757214766535828877797729920572351133361158626071,28272909954657347879610902130209242654223926544557473730100097073722825496,309521760167585557207358233,421299188677952215480937887482316926031404997076384454566512827164,30506011840789780536712614946052893,421297380676519948264793611601391079155323890487861018784542628638,301058836456188616423283487,270826097397773511752162081,3109856504005751019983640271713,36749337333015270103913,2466267935355065087440246283115,309522350535493102033836909,3451281297096620918412291004471397378582441774085363350615086910020485,6277676489913379300384397401336049696101269487348010589082,421287737797594343249822431835795159824191495155973486782360984476,308303093296051953671117725,10304702164991035805212681543064484,2416735833167915194939288624037,2535609513438380717724418382758,308303093242002159461768103,2535602259293131206177143954344,309521760131583148199025578,28272909954657347928665725214683954566907687214377040439350416249611230124,301058097577522590191426477,2436557382677474330519436204974,1938474340153056681988588876679491552418736,28558890586300848794977315641629617,3451289533056739598926119431584368939024861196996261331983894731692979,421299188653489156778795485842270765449533364238674870775460535222,421299188604293653931126999336893858794496710669052889754949262267,51428123608922565177139525620491994445030377797463566760418236,2466271568626570575564973415357,302264220284781517201021886,15543196623104787540606408507405733847979225114383334684302567003416163580639855385537,421300393930582136983064807515040678624700096704619685734899915714,3451291182378069038345852506715533167204174226457973710968163422051268,421299188604392429519375222280450518796512811258727175654645046219,421299188334673223461542433380143645173713976869628195815875288012,3451282953449383271107480868248280156412811821144570404830373058321358,51428123608934622744064358188531557470274638875416980341791696,34979170576848733150161,229719520423821944275049426,37487819605291029797847,25680714304861597834201,51428123576005894728771117264213885425552245230304078199135195,421299187844232737074948796886239657278435818016380187717534096351,51428123516134749226275161149576451785539001445547721471957988,2436525943521749829172438277093,3451282951440342818078346962266423492417555098442596804278335919496169,2535607095586705481650960505839,51428221688637180594026460555026369465552930862805539376995314,309522350373304133230173171,51428123564025234878334187973274796383986163433633319040195573,1941294314267947965133415947255,615300976753017211059428764651775691267065,281713809660911340265544698,25533338594227804314620,36159437709665830050814,36602754238299816860671]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 370150008115294495446930526366510940386066908035719668869709404094782074619228992395229341796788462306458981005650023738295321707859556281311846570039515642205587646744447486298500793406515155425513222375869791798965904310927299849888161730745861088559217182763258217593803138507009696948233394172957265895259327426515076379946797824289360578798028067464433128949519514779909191360745517708426219596844613549758872985380359295933040608614961962626760542808073409889648765861839580495481646096321484793119032733928303715974101345742014983059215956829897521194462645526763891246327658587515041544402950691498521093390017871740190717189313967751269005870018030122056532462785455606672686163963788410689338719148834965497430832881613978200834354581361109223563516508205387880811601659173410462646214225581068841658924391336835187297877006388055725540602387486742998488257840465309786983306585307196919279349198628884034817526812357106540452695141858223295892255236316928181805354931844990081505910063493807447290282733553236520335503155283901746281451643351529583571123017059064875552011870999903994347864345267140579683671094109678566198602067947296870342524345900995919163286817397587335520848583470621398215627860890235310824861546387649997958597500123904944410425397241130368516789827567392293966318403196189853207937474224567959326732400603579201556681566592482577407779115649458879137431703046025129086621002639577516586633882137758628150155114028244560293832599542407743714140675382117133987224311026807242081382205592104601672404841541587248244325941768666770708457275368264770994093697398810658882080059702281165230000166354192587475598455863145000441101279454128515544028635998142414513904029555762423781387111567446981873804215046699265978218238180036142044894403418228141985615694987474322793936569751195018541954120167392748535451308937457886875349930061969421920387616929177243343241671229899345371922389383465894040311742880591305293390154584780079219515919599397002757693041578877349028069980400307896806807533405229878343158653181693934708280525866814327306814470800194815995951581934785884155172687553787740002696498318954914258762428239360924453499014543326908977508766243069950258708485245375693090542979920155850240891797159829889559262446213400269058884450081857654466309905109950272522577626702450141491148841492509505061361717204057311395593774567076240191981978990325136114536457589183489699301714181660645683513889496188294803692653340663517213228372748905137965232332853655509661834481234670793134615723520618142989807661643507384803812294211280513856793228861489734185676337146379570508937411465194094967925010147076303750032523813677700483269632730160696151367756365731617077260908609488365535820330671263882511388143819851860510485099534411777340871872673399938259463744873742154114599475063301315165518789661461585364602195647734930984611477897440863600458038025318283162516655795106108194378417224602017531400927148134295158269228022163406477854124325480480551416455336390991452412772201848015984698373278757294254082455952694538080256968151257444713760218445855157481115651203848561803560465682900080892380301857980407748521272346164460362046971651566114630386421073404931043665841173014537360676239800160821452439213516159033331733690064517323002346853647052)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4413800345921788929,2139420334093258523610739645442,2228552016921805903403476589571,2337443590648406740186889231364,295005647204103770776640518,30994037586171907878884575243017224,36749301299813494135820,227304768017763046341254161,272040779520321841877621779,67797524626382444011397843746247810069,459410703171492704633396247,304677643984709769514195994,27585225986602111447124855753579626,28272909954657347536298976267364347801012899850976784175635724856267775099,51428246109791707790876451464376330728213060186858304004562044,28272842526813486525545670051005174860443974188722532217250549357119675517,281709381649664939238497407,1260165177169609706096111527340017896493736958324055171,421299992244991203329074217924926344886232879172848510236611714181,36601078573765005843593,2268149173217337386396398394506,243021246520722781740604556,475123491568997776618757265,1822468997524277513190264511635,2297839182273679124903813586068,51426725805370403228803430685267887954208710761496429678959766,295005647150023189973277859,299841940562136063666429094,20284826335851861729320266833140903,37634654943364911504552,304676020346983128644852906,307093871986212386994330796,227305210955804592599899310,247857539806734889492552881,227305210955813388692921525,1862054061462415769924861598903,421299991901754106350060665301126778948618361062308727634257124537,5709682301696517132684382637595283649372757183,37192960029470452227265,421299188310153285673124561475648863258161505858071770134297844931,304682366567314857698270405,37192671700111676972230,36602375751210209680584,51427902914598903722875476136276730249494539013165562411228361,37488324131611509562578,421295974385000973180476426743169267720231243531734844824658255059,307104349916928658944433364,6277676489913379300389714313319161551051433840226331925717,51427731248169063127690308175120148097819441929781516101360855,275660471844029208750071000,37783417916627104865497,37783417958408547638490,35569556421802632584411,421287737797594343249822431835794429607928162124423013685349719260,295004614078322860752018653,421298786673733908162385577676764938686101697997824089191204920542,297430878387744801109089503,284131661318247369256574183,2535609513881102575493447621864,459410703171527889005485291,421299188310117367808885517206195865756881957636396001044272127212,259946208121428378947198191,279289021235282238562311408,3451261558474634534814720789020093679223522566518261977012299978120433,4209143639198070324804252409074,421289344833730291304563261838739639566946510413423273233387756789,3783298311641415384663353433334,3723878398533908750318340185336,2990941722028486155076035452153,3763488853161210071018967538938,4090256657200985369275139726588,4090256657200985375872209493247,10304672454429650288379272804375808,29856964834787577992600495460949249,10304553583165017636569135665093890,8600633083084024112648552952438019,10304702164991035805239073043881220,23041778062452503310179474363817221,20608176124192823071773857920720134,3451254973442881486529862210809377823278222462548394514489743529876743,236630168396478300087043061359214992648,1897362869031238288958640900009360351404372044842422348817574547117170040891645193,28272761586082182810434510554201714886653080048581907131927043575785987338,1023691663359497750948041213714282748484875,128617809089700860333219428829049656055407378111760,37045548195469024042258,2337514925536680037839022497045,217632031421548735164194070,37488323869906533653785,3109858921414614328486222699802,307103759981406268281625883,461847149182795861154798877,28272909901990755918090885900578662795156086588180320032021797563671125278,146890079366030557442249367263327886623,421295170842410073142460498835232782683206018266675140718119755040,307104350925728376260304162,51428221709593652750131130117788751506512296376323183117475108,2505874764828293120124231490854,3451289536070140663967221030565100747375530819747451730253562202430759,430393531643407235837730089,1862074615858022673997233528107,305894244640800547561446701,19797890041790804217986280237178160,28272761586082182810434513112320267402793400806744623018108833907225271601,265991427046897935565856051,16958085258701490042083152113179959,231611788749521431574341164160043727188864205130516766664939714240628590517563,34536502762275232357692,299841940057662551689305406,379621450422038109479050563,28337333719248204766534,2436488466673623688094765653319,274453169950472785764130122,1350389322679107626046644106750268573064530,2505892903733876423708277284179,421293161311579419364876478143516801985677472996235291554875841877,2436487257009934310518014188887,28336937351888429030745,1822460533715320677875035839834,299841940598147285410946395,3451261559479093448039184812243413328695265594944305117460641336401245,296213834703536110908841311,421296174957942523324150587627075158947834014160443392643348962657,51428246193600057681979748406010811918751669610728931538115940,2535607095586795531661597351269,51427731209248908971742178118662186496041140411428374989643110,3451230286455343961025349709678658295591223865408160059254834634038632,2079954478262417324638456094057,253901135869125508853243243,2525695107773648283055474548076,3783299521305050719057461845358,2505855422014891020492617424239,37783489987422799666546,36601583168240442187125,28272788598688209818575960462847988954267972861715431184582072382589902201,2535609513438380704520614157690,2505855422014873001692840205691,231610684200453814833774268111650725513365228498771676681223495033477399977342,308308849382854663074553215,2535573241530982873046192790912,309522645611292308568743297,309522350535486500937538947,232140323776226381211770245,227304768017760847317998982,3724005349912247896576760618375,10304702164988674333771660383985032,276871169560024181851692425,18199259295180862886298241711057086235334221196,2337458098201018027696659275150,696978715322243524299593896481140519771537,309522350283243135798517138,150218342226820857967099706199779581331,309522645737445878182714773,301050276284162520556805526,19960089892662723752542747837570455,28272909938199691007524067486721782824909772196836773130721911026436414872,37272306354354142867972021413906551431710042627482,309522645737434879845342619,299841940706251253621759389,36601799402618561011102,23319278795876943830432,33059411971728812842403,37488252021223999970728,231611788709081510970817278441691017456233094486932707352726292906062158110125,22433835080338885352879,34481364113432920647118142201961905,3179184777706134175465432161714,22433835009961551175092,37487243104964090764731,270825949751560991858007485,23319422911065019686335,28272357186882175550837593107049355168100721989628086102027493376710286784,308312981777786339131891137,421299188653489156778795485842936515381210708652102674283186494916,28272734626135515659794718445215977402367874391418275308175423319093681607,3451282948627882481552613875190905117511226977991329137424422023863757,309521760077484977357626830,2535609513438380717723344641513,51428123561032079525080498796793649798221165204159978544700911,499305255254843847641505264,2297839181240607400385604394481,421299188334574438738730554812001504014145903909378248771980631538,297422760703314519340654068,6277847101230105617320683821298629650330006325312722705914,421299188604356511655136178010998494969741320891193912503523745277,165507384855249553581506320513295457791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28205271034206069226767648397182375012332175787827004934600560419525275600074838169374211784297501786013975792663529390396892637691991033216076704621051630651681546163276380311180644517321919812017649380175551821813550854514702715784426266327495576481798186696733901304793886658351203865872275952774460622120262733313478607047512227656819641081175698650417873792965613251994226244601775547761586730780450571601979793033200026867730021484860512092105203429958656916507275412186560704618307514665373883183403789705732717413109141732856408346429167674918585757895976670334073418284961878656211422723056693466585602885019831338501793136035302722902143348746782572292332736787707423841175611217536266481898988806924283187598418008858348333169326981531132246388025923084178064412453434672700572665004745801884832669706457085270894237410972823824967101735461113699832976548285570680697086662622860722491370867332107489516325608849334705740633542988815342752632858998527529083677289208541364563339750274326079475913865603509596019556525291269057250322698958454643478647862175136767756780777536407846795500421640181079174223270561060301564752017619558803010155940843511174747538022261337626691389482275040255741327211801798379514673919713348638518477089834719697443335460618479165491375280538730396293790342616308683763104092100552820110578677737836773356565545122016233321013208002612093932491016454840332745346022110702123974772902929804319024592785324504043022794036073238572428263922499677043802759629484708121860714596876951864462120112949779679818026669413511109939483492840556278368858837435669914751557591729081992055798184003130122299658452516389287179366063679530714889700569939312500270442522516903154417376760023080291985205796881498031007645477349128074941691528746869182449188634478540125080410627941390723526794443771473508292966360609375404884511515471100240484368780508669594707668574383300332598187933021789570514218604125361994793963125491371806274458247265386411250568352850156702937670878458540561436742306936771064522213870080341862859198212003288984052500917393794755361073575637294938400280689710557480935748917977897958785404412545686636817182482903963631671979324587728810222187153633152106731047573892921520778067389557626678167351742202810365364463948156335743934412923918096823721899979699105525464232447934685653536828409751966277738200593301008538539296016283904171165616360524039925182833583664193451738255163563366198418929471993836153649950214358402412156136343324774553982992655972852381200264634018350323308551875211757249400584985322762843859868953765553100181987758348115655509947776800344150369995391665806794510276244826433980265886359305739710221297577199196347968187252636502003719198778181715966385817175141954177639781069024958315583219219013981189186924595849898874127375381544401316681306467212238848848551459711236909514287442303341919369979878131100386237469066404093340555229997244276211557448971101007671862908402063198615244578108447172908100939451118371806100445145279476542821781710360782996388965261486431354098998317986988045833223956149142621563851792991999971158728616407198481697116126466804082626300466981346988467596138772646939723857385245197495053709471991190974143935067938835716744403950705413834377253764401622677853873764120107567123561949631983675867106454963908149763881184657694588286796678181926375029872768966494830240495388285516371245840953132562536906998883306709703470314630488003628202447271432127787064260512759568517337999190506599123260489557725591164740782336364482655326800230349943994185344940904100731851271802064149872263920)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2466199027616472814692344634900,421299187844175865661646125591153733327920382904388487626282638874,1822452069906255648387078725148,28272909954654937472508595780556885440967641042204855054118358686293696113,494463942418609938515959460,6277847114383798770151428075780474828884419499221537136325,28272909954657347953134770227532863585306810089323479172308510740359552710,3496097430124663032834954895047,1355845140529606680952472286009100484779726,279289021235262444668559056,2505817944576991548189960871633,276871759909884336914472663,301050276284162521898819288,421287737797594343250000875912331732203179270471618822844735430361,77050191586,3842681952546502449131768651498,309522350535453511024811860,231611677917108272481000537297540405639698727385681640398800427209816060338009,2466253429278373500602956259240,1023691663359497749737934586297354733592503,309521760077504764539871161,227304768089831635495460794,3763492480380958365525756190651,305895130102515090966093757,302264220266753909519622078,93544669299027015274510788907836867015496448712639,309522350427345129734840257,276871169560024183193870274,28272869493340363560714106744076902425021073651718339545394257367439646659,3451282950837446812338110198315372675105874938519312935487681403953094,1862070986719092325310701674439,233954512971094263882655052930997034952,309522349724715414117588938,473913089847716669783809995,421299992220498213073399279393780554863195656516885188299206303694,2179001770811017847712174940111,231611788709081512778818815485786686667379473027199271517825272674683188551632,461828554846766162560098258,3367314186239072009213235208147,2693850619857224027070871642069,309521759915375181712629719,86176735192,2505855422015125207673240854489,2535607095586795531653274836954,3451189148037892859906930357192561887189530019581353037637197764108252,309522350283243135798517725,3451258265255759402189371002253916189776922470977723177439892375085027,51428221709589268066802284790394395227377697185971026217279460,301050571432061099081244646,17850679645947489401656219202363369,3451282942601178239618332936433125956784791008078349914825717584371690,301049538324314381729177579,29856974723799454220641849069543405,28272963877839682402277277511606169017340743460445696855824718180308623342,2991036027539935419265994399727,3644650234838854613822638235633,28272141500726418308321649773377868632197256700974413665745352350282948594,3109815400085126236027799543795,285341177433676756256202740,28272990841080372240272997734507475497700386870335949060032993420931112949,28272909938199288905211079775986317639206919243574535563851820654315053047,3525789855851890215112350801914,3783299521305122741461758975996,265991427100954323351085053,2466271568626570575566047322110,34535655966782998618111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4026037210981089526209092093538590790817442395128451157554789450372871370141174047501135072570731085905197141139433193825083057683175688835880606027570930450811777552338104551670569346785702499565854508003735645346384389293587658018571227802743228915382433171755268920207354779535486397038944407829084131045754860147325542765827931690214494089944081594933574408327198357014075006287732744351889390266040836677325960499079704301178068887743972563576421098523500700879214387394000824978097785648196400437407990285417986142662476581802239827449894114390174322419783297368982465521633407966918211441967401656272065344418584637421925293157271665490906762456982165176858609473749151415903385924227792924929989037128667542806053858013309130611136001569101463394548659009033161554768531659010543295141088118282508541860390445546826372277014573814620522387643436473531209984591199980515648238755461522519578382440703750863546039023176780992028455762102925028953359373556041650378574475784287372863304722533961798730910895008084702248949739209028592830733111257359597231757619783533346776984634020604377585687240178813824898226968092616583741505107328478598806704442002151723933195670526430109729072115504669127011092592278932548429148065964031860025607836514716823916333953778615770215635694146287778995903791000610912706826918595975220471239586503835984398041656720747947811207685838693778819734528002731699307142046436811801723423706887210352716057933527426427301325987964715185228544634893163322827443069144315845636088175711833429188441291172832586485093826714508881931432470618227794516268961853568331216509212409276097022972285780196846761717151573443843262225611651227800080542651890703140740951190091102611189796284577620434786744640776735424445215038348761682254463076306638792116530346876573818125274128954940423989726971150683827142552717955054202584949680275693233083779911903787975398586968025721453679438457853036942750330565732715818655417396830966844630166840418757787558455646969892915962954751565458411773407791282112424832918871203300244620222703523207592391113394762918422072979351251642758499110938181815112224092651850468853122218642507610300271251415613099651321951278897648073395763096316639017227128011240251450904252203157368961834726517014069270815072120370444879323731909303208562224622973794503764376320658333939512811404903057281052687037324637390080938133852194878298251711482262981308175980781568263055306787910104547413263440997324220835509195935133206964850914932500492056521742047597741183553605873860829711479891765918166919390292866146849769478976157473968382412045090944913996500065758225691098563328628307376495559567775559755012224084000787558063670647482126363941981044552782753672794108373657242697987168811708789455723043796324759571191743951460235097852518361547917544022428123137868198187389219426371958352936369763426374176194103759041986077469610950633142869099353734758597132042745218260534418130285104259265936561753961715363971672547260419491129480486277847749683424780901376276386032188048208921339520799240342647229596908947061729038806238685602773399232965600537554156952565767876439096388715140934694323741262024)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [139588571568818932842907852239720156177231732580355,295010370147117773816504325,4209143639198070324807473799174,421299992196062092769436160956988149894437257310998473987147046919,231607591786704976708543937599022150527493516293026476101579580089151541878794,3451289535869101855744910163791246060986212497039555715263282980200459,421299992171521222624174450900684350793610899218488458085452357645,23204007592449162097017086804533265,1257893375287558382342231793683,3451289533458694789348751688465463063757582567085687646320242889990165,3451289535869101867720454580080664572747206016316778778323994237345815,421299590069160333831810853058317601294771246000203704110058709018,284124281611710407660216348,231605383173950818781770954943511321576014280162717590807808537762254817468445,646734717753039344970131626831535813277662831466077179683528646686,666480772440893817475991257022224019337455661853680138043711954975,671417286112857435602456164569896071317909223792202226718635073568,651671231425002963096596534379207865258116393404599268358451765281,640152699523754520801511750101306411723237242345164209315011502114,646734717753039344970131626831535813743168185807698528768405938211,653316735982324169138751503561765215297593774928611499136923082789,671417286112857435602456164569897044942917812633860009408503095334,209388625302681264901256240982506395767063770493089935105994225396998031941684612779155496,231605383173950818781770954943511500003753940215161338413637420607936051421225,5513730381170103432352654407700098431167175706923378061655749939109930,646734717753039344970131626831535813743168186250294285747868803115,231605383173950818781770954943511500069096130843440806899604056633072052019245,231605383173950818781770954943511321570573085848878616353572854076414376419374,24771548243345232828586374998404610053173512882093573419245414116353814459333758033967,15542774161088553840314512694454228963566866471430198959570243813284224482343521493040,37340209683285479628852,56377825827973983313973,28272707666188848509154921220082337865269923877840622477021604832824795190,51428221658716223126777070455011626031202116410531311473008696,37634654943360616013881,227304768017763045266858042,2337458097758224101338476224571,3451189148037892859906199427929817903449657783901581505692951338819653,2337514919485463383940321648710,1285033838635154433611352437316271306481795,5709655077114132859360162775944337373491863690,51428270755448963178180623161201582498464525839428821840175339,1901697158710196192870086942956,45168479282545487317832944907879206348123613019213876499834450194192343279,307089591692866605199040752,86236982695515229826931159912013763980764968591607,28558900526089675608296524681814265,2109703727635435256167126376699,421299991877219211919440175121510820781526403519241002967983595772,231610242057302144285038333503940171503338258233871424927960968921645843882237,1897367391607584413878274679048044832179698538177278388999851344911804433658421514,164842446616102005132628977885848903965,2416686261453242200233012404551,253900693147267739824005508,1043088257294542783091886707209338157041029793151646690823494587352751510680547760090169876871,17525824359297684404573137770520974,51428221664691937767996947143177197166330531343088984968798607,2139382853850607218198875578768,2228553225847157128277437030801,51428123608922565177139525620491994445027277861753656591131068,231605383173950818781770954948627068059187731322492824052892807749103522095550,7700179565895803602597160531975787409164541011238652617153,421299188604293654661967031872175912144528914466987757057435115995,696973396706349789276969820066295390446074,3451289534262212860315020594440979106233043746616730507187526137422335]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 167844075945496858589240537548613456998691749553607247935246414187155987189045928539519326832813758797848261102713139815618588341282064903999376964706646854804042092854411724830786587983046289690790993699890802505439076589328596025681149650532571051522186679362966543875653696470726036332865526785845087208006282595661981101731862545976277876278582134884644101300675342999673306411252159397118097329653257409381088885300262398665196114345434351199399859126327012709109372547066516133125869952115728703413006772637614051708988313078103623385253760287253756533283981472586150249930129764339138459820833923075277213901720740759256843530750495586863386055339487311313685605957141742468351289320081071377160150814851430297931613630012102826311013226153168102567395858806200345327350953219310323631139753174224247389321742737867305961734767196022598758306390401947744662932869781943954526223702088872683927819797778437120705044245253408449850397920986345460714079777532339048089223707774361966108626919389706558945795958853270707991839163362029950524389876864431702761740527905121358360519374024268800473998697492906512943750244887862536095558569526235466391370370500438411139783466029470078804053857177118209460985674392333622766115776774305619152870597467868101066459057641984477482066420367938827830623174393951734047009092026852232420774104771283419314685651909637785031546287384082934320523298214377433299804639496036491658406694837487552038921448253117723295103779172718054251088710671946226316692172815492094406777093012539254296063407681004764459199453989239584404047807531712359652727881161814097744677484377173727519188243900745701678547358615705293841103879832236783362015329525415912405757518944202534957695038237647223905936926692874858186029469233120309659101086919035719614000447909950931112435689571446284216552566577332650306992879037118275695986627910721856820867110399524294021809131665024261397608780973480307403086051114645622677573627486983216840740992078758031931299620846218970988482261276504354704298553597991619527106426325526369837785970437967359040101699859181867369637144685296487357668439435926345547491523359159273436492749406992301279925867600911153834816900018049428710819242699639949944442736940317474045989897561604530244811554486599596545968638657429357949516512852745066674474864149640580936575282250117434062256150436249152604796857560891670851909029335498849162573833819619417830266306119952730110920346896234273162726823819407292768936878833075129460973881930391299274615209985001823678849453654617599234214702988881650021839609350886330786593567335191132435409560886195516913679469750383750681021507022089257532176805998060072185162988772130848212002144953773371776506586671717743689897376698013409820848358453013328186312164621208058892873047457581682130691902999898869445522515115866015462449281867237227284862537094359449961442794797557436545982020254836786180607031929991012877072060954831793933167165295894137337757311652207075000400060416622704672052940955762510561003187224448821181406272120619066642505531332307138291680861493259541260282659623209976072201)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421299188334574438738730554812001341715254993438882688397198369280,19960198792695831695346800077251073,1822460534305670535827316449797,2179001770811053883106263671304,2466271563903627561578576093795,46773717399172954964106929887760680449160205869815,31732093114755835896568,6277859089928215059569939836813622700967938205406048166750,231609579489656143801837476978336797506600064650362365463001390546243099698019,154206026224082752677552954075454645093,421287737797594343250313108127835590998521719578213417596898124647,162184315222353895374032518914072781672,1822468996195931855299094815593,2287928407223778674625622418282,2129479336930903436314551296876,1742414550712721594074165112785976624685935,231611678348539829592152445926116840966391883277186130682118612672891808260976,421299187329245390578409782282093588204346782581433846230689391478,3451292827882920487938031312048316776666617137932119537455239903191928,1897311298961005107460267662897246208699905319245283272246059242998906924770206585,1822452069758609631604950999930,513810151120622790387409787,27156904261108635739005,365111831775401148487541631,29856974723800339790458168908751745,3031252380862857524229050379591741604623308459781088493920290232082518407192454018,51428270743479264768440528261113423525558796474531132699190151,299847252377682208361980808,231612340781377862185969167216828490194883472055288384925461675212974568383373,227305210955793597484278671,28272141500726418332883491373997702969252596461703998650540032260283179923,301057360662522765765616532,28272909944780503861570345956293013130996486972291490698641584639859630999,1897362869031130422840684989291891945121734856037889672594076989048497864355226527,10142324030199653918863712181592999,2297839180797813474023931683752,162181394238419629127101290821112046507,231611677620542276722330660813169922870338049471313519465694758396200861705136,28272909865788852138953382684509376396448455075281980369166711602038580145,285334240449004164515144626,2337439963428208024131826394036,2535609513438434760912161186741,301050276284162520556807095,696981374102595161235836397127579852612536,3451282953448917383483591578274271024696861345656757620076071548756926,1897311298961005107460267662933166630611367397544590728926941664433265325376086977,1822452069758609631605758141378,297428959638095574791594947,28272909954651120062827347797476355898824799100650636300016511173501789127,308312833789489389597860808,231612340956629041487001999354680142185910941721699956171909622938601463882697,28272990839433862880795485400200079647897826885032644997431606168245380046,37635645818847963882447,2466261898547962999687217292241,231611677620542276722330660814266049109228585633724674374767630864559925240786,37193103907133142901720,270820635972375050818724825,33059303885337755952091,93181969979116118241878721630321200639726015095776,231611678348539822159450975051180973796381810600352652440730066174323105080295,3763492480381408787072150283240,79750578122842305803070251899629542883007052729713047468385258,3451282950636898414653093926945574225081695597473584568147116469658603,421300393930549212274179016934100197428022311068084938504544855023,231611678348552994230697857683533788878847545867675166372784262044461168993266,15543241089980047744801422780875267344965744856488111051849428857864289109436586009588,51427804694204525112208498010497846978903764060108676006290421,232140322929415510848021494,169496691514600756586147913981367198712,3451292824467686745314599892081518836520604806736926355399634947810299,573444380959047590122431374275870725027631050495199234071400337875412000677029908094218173312610671666175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3098404055404362988073629233383873570164701387739371358732065485011287459374900708832298678804998549571948916390577293468919118431048013628765760129595935501418897690908044332059099029368725566533222611146183418359704620540545212807890358219804062027540966573453627983695117624502135707358459445368568692464081149189563609499782919553308042515106741134836388597233931119393955328042962100140498259969287114743083724280782297904826478501224367764387160583173064561870256850619007561344240510584493616217509659962384752391765840250965695333207420217237845363288759051614234094873509283222790105818755585223483306675924581618026175990406407807751815194579200361685507202518535883884097507539749192451922006322950359881139275328106310891882362800960558813397307213360307354640721438542903287734830284605266070741444777720686695607329941239362359283898214759286051062727636299208147949618618409717035188931644048100512225636334414355337666208105029435571663705779713895359135440505442459069073955103562967743695441996970933660400511800520732222721502147460253150906867696663332351193086269397783991453508767435199739268536363451011608637237843326609848832114284401746577802477348215493773245220123278541775969417161720584614547567031400529515583331368983639899020900129056741275344303598373072036821601835897222712391505924077288181315773291133614200790375882516072214200686665776208860750251215385691618200878394509811045111082149630233268473356043538305370376807988262041956795894823365599448712000844618685922860535997046046538881066968669206679364071717866828882041194416152769017925668282665630580410586697123624649078031770354654239520647429599777852028674499489210747129320637125969220600393504046173941702169338873566109471290777566627225515134640074522072792285584854884384190035632141091059660930065104184983789980128167716732168550160640132073479091503848016068995726511593069024021617177774865833273873565946046188024182935465373981336496437856710077787491593153760046022441205261264046540020584004386824545394564491096400022443677960723088884673443755133447451241456588651233117426559192455084046827217844611567977856277581765692182007555423554338557684251720762970085475727458162191611759511595122480000187617757133148230777502508424396906023238414174181933542062119261028805520362853993544241178066096888839687157685236816053222196679218997409187115631648994834231882736847469963122330322028120865768782964174224647107579942659928028720417752077883111012450512075971703628384164126152179257996699281896014816646306668883105927579211334358984816944170725628310041139100607823214526661555531270090751459731775849048785973684531385549370134219665489196155909422836757385076276097292825535133072540080612958204620459499658311055921736893296322456857117221293452903325383824244225698779562926645599296855219451493172376538170691980613532906748832671302967118496897747733612178419757369659787529497887297667763803835539223201159756283766040245106575869011922547872913904076665706266057463061151529434305385164059821493088275961572495910132452833016012739496494139510332640944046033404726377554175574301241198)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [127621141789840448789566774510413161489,421300393930426491443104759023307598836579364419660030403958678558,92968436283946293524808722320804198655211896689374258229042647844764694193389596315227339586462229567,304685908125993219816989811,304685907621590061551494290,304675872592813963555415231,421300393930525267031352987421353286772169203850269582391921484997,163510622254010374931683968393425200406,1339479017504862911887697150365171695232282,421300393709878833855550782398027182180159509829769096225619322183,31073919300019440015895003717477705,4129922732009881348442291053898,29856974723800339790466972788237644,307104350277216626987246926,231611567839718433508978456711086042878153490280607522039082979859973828650348,315253480276310386890905610256746514961329836487953822699007553459547856375767996765993456801218317598023027404252550,5709682307679341346393506987060087649842275720,139584468580188770025276184602791540187253245257109,28272141500726418308333626781615361506844202460786648872833317930702087612,231610242057302144285038324522281457818411632117624522618312754900446156826064,38483182629837936849830121391781256147200337014532979243463041196248545355029777424594071071932819348603093427670,52380468968987445277714504697410432544279501097702025802949095921860858506563354548060292182867952977993816319583782955789959176781066408376053474207231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 952016544613697002808629660452317662287905381681178688429929666330102538571883490207129423272556189512244743548443816808682042123143330069388585980242751797728332589034551269010195657980553981759569328509029204163805865557709073265831530616620476072991668302362877014733778207741730795753828794690994506538071416483552704621696776438756503190199865029422821687211943890198447717729734546452707623129610612287705409797030569902454047975837067397328116057024810494057584649067319601138583637211988407192272618410595875094493758163231173347162436847124839926908568665075782299466806608761159162350392539059604313569430228855894748693780659825995126605649964324110362062379299018535228458515962800809227506655026792300164772508687269738585631606459516716085497135389618224315330291433796060592953569410378715324470607266397102187484570742144938347072826606054842503815426071918577139280430835455034295852819261973499059636015936407631675629380584697876890841504085721281416994668997034860249058456676670915588894406335925680708142691851207663279033363855926041673753959731799423776251948970974480221196841526631467276280118339231106281747698944371777733301138700842911602510913097901284828381790648493612735344778485853113655232717514997050076051533053216029283056543890723948779190850740596364419741957113182030773702713259009338441568234067287971914094413185842790989389986151748680521685544483424742784251188456473650561724385896098182414049902911745064455747992154224920104402297450501745693186163483516756045265209382253906238856751387864105687043168029132465100814044515600551617620097005271211846468106525389350200752244945364250480286668099148300761813074968054350107329844932475649237733839509875117777875018429913211526975731744181903686222546027736614975480134806783071638310539910556190795435092234641343269367359950628822203543367648703607654975555872370580044435169959030337288974847674101524270223597054715428389644631727593148887534824242512810699169828104233281700396845481547861740732084743711049323576712749922330300535207754496614391440416329038363021595885583050897713788032043403423708389938758807666599688734676217418326471246064382026902940335803411458217612105117152456658777655119797296944514869941876998697561683438387503443449214204016420261850451292703009324177423668374013601217361056936674013836667107027684463616556150669391486822955047786194568025482086717741662399208498832824119133667315549897889008515688657945114443019051540626563792395802785882510927475828501805094784160593647027915368370710078284646955154700302254795171148619197253076522722512236473827124856934724086907473752913657255860004759989604057896467305299786350522748476724542859272632808799691718969979189730729003121419423188443040269689057837131706537583102082600098584699804863672616544058324237431815231422069802559376723044)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3451268141898419677890422663647293807142512034946108254361443370280502,227305063381841007807866423,1045469734274966143336257229359437460317784,231611677620545568133228857144118929722337609787489905260514159953607134684762,231609800857817720688634607907688636664874892630211843709161992260177657996892,231611678132824047721984790161283176015797959331852274054304996466766531405405,11348686069817662783790127236426293781153795982589631131458594390867344018300529769304800886990430,10304702155319186526508251350574690,36749301304219057399395,307092691520710050530141800,3050424501049752415786249102953,3451291170123964845648543443631984736074693096077167149457554009368215,421299188408244972909954463167288023976752331352477634093265594021,12750215706917958583940381817728218247585529252190768822704181209758894672777726182093873787315904,28272909865788852138953383780814037582126474676617840905154231322814064390,1372143465705225389869816868678917529675538,307103759260823717947418442,29858014610360514683863530969999204,28272141504017829231079819399778283742728202353808541504191218283307214695,20121962888672446874397580663236456,3451268141898419677890422663647293807548180087259737415645364613293943,421299187329245390578454427329962843326538099106673510394333898621,3451291170123964845648543622076061937261109574673426249895790423451523,573427154290132457108346430948890717997534613617258299684846026675584918718895381458570876471901829867426,573444107619407676372571974833332171028790060343800396206023783952420872789071331998596540540759498434559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 132365952395122869688004201278660431671561052235609647556813468474937148901093256707359417900638802581165222338304869964970149559296603152952851949496473552711582571183661238044619868268597112243156636243053807598040679880508140557058644182806838357544323055966574743533627225524993116020570202406564343165880419116745566897010746776824066996677469526633004497432448827787318337083412473853044509181140913551008144561671518847807412838515156312052993552133484598714150990491913176307559727438748253914795369072461038007085712769380618103580048318714990314807921628530262237190810977778354608365338223060258577559592375280124270836724345468364955929497176635719974713407615776095410095113796251277192137164099250598366169265212728437641969638493449440261323023219965660864106986197407598418539235814515569030118921050840877917167281384809961699113650788358442462388949159682842023863736304010416856860888232452308268313709853258230170316939885266561433184763648013636394236173690223674440468520630086382496426102160756921879097928967141506859610434229652134829337792000982394596869917810560735675148484563283003766066976658468451036199935068429696042986879345142052412563145308336644557712453573372995647260850193185710620905136461031906327706488187246250153912256909375834068680188622987169346749293665756708343060374034761598155219737045042916472827483561505252817833511882557040320689272803936764922231513012871355647523763493044168792889686294509536723322005273325831478360301187512975090490569780888189463144686058437021467359941083385044444835939286721171535052596388773792251252085240426891893608117722988452250181078542169664790458407339191264541027454872573499516519014561028261742104369373915540167967208345695169713120333493635888681948856469855500959166801620191911701016397639635511762771605822571358279538666693807722456658664570828649953751031135330497316863587483421229802939615349626977793299501034954612990859793549509354494826970811475566479098139109266115981117110873253694466148250005787154469133217151791221348396653472189293714101221076764295967738554133612181494240303578232202172195687823473988956279679170948452801729816193233435429034067315902300675742086709286942004905012261121530850802440706833669963533324630505607484636191121916387135046069921550149354463599176328750451339288890813273991245705449698910691119475242589206569115088881473394553346945183131719556305600927359355987253971094894235027422953956929087965777579720774618405582482081330741312342587880697834643535486216831232174980920861311975086849823041724314951375091317840187475026961968566673542490263622038526675171110897299873105825837874921798405440853902686814662984796842581401669159186190636552922859519811839202654829319195112784362345294696295475186958152088482747148667481213026825901687877713651501863411126804683827806115227743002405410336)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [231612230569055002401965685180238808691172276535822369288193545778116508919823,421287737797594343250090100675850284786926701208176870091591657499,28272977364386596972896201804183746930431628812473473558536339551623194652,299844891680750355571583028,2456268906358843221427883911222,231611346997242906540472377657263809236556371561319393182545826176998906931258,231612340943157288243511814612621809949033599312658783574569463184922334603335,18094048757777163173572500498163787,30992789678531565876379096182630476,3451189148037892859906564803339150630802128377832114866275734703712334,1897362867485166161609134647317501301322745640861153244786683826092675261623838805,279288873571240062810695770,252571494337902819915676777259990657116,37486918606071883737182,421287737797594343249822448172672004277985323069462760319522056287,4107678717906167905,33059159596418252712034,1862084288445315304944275400813,252573441568105699873661650736127027311,20122368936631224314107737525561456,164844231586989370251022791634277116022,51427804694204525112208498010497866825838944583399443073869943,51426725805370403228759872548135446068948093663204352768485496,209169109764028547329697914,1350403941834163085932772420402804402432134,297422760919513692418058376,37783526016212301490314,6277847101230194831192507689573601948939501711938918164619,30830500685095894815801069962930317,3451281297096669964257005724132430866733885258656881538367340831713429,37635303532075701676184,421299188310168251449890829921530295316340465841337732508461443226,6277859078601577370255442220735065247416744803072570960027,6277859091755092106233568484568228741863291979975963846812,6277859087370587194240859729957174243714442921008166217885,6277859089562839650237214107262701492788867450492065032350,35126762546024131373215,31731696813386354174112,51428221610815141409430541966516559493076292632166443328612513,305885979562621037255633058,309522350517430324744300707,305885979562621032960141476,27747164064665387051173,421296576962235660988125096315929404132760676190587064068198508710,227303882646116099047172263,305890997725591199973976232,499298908349729660140628137,309522350535418326652201130,301049538270257989645084843,2535609513881066546688106080428,301054999191141112865401005,221258367852090647583959214,259946060457416992473524399,1257880076069948437562737535152,2812717047605735539791866276017,421295773125351743961164815206270892140884802588704132167674243250,3451215476914328070170604627325360737968907762802104297628438573230259,28272653780851913429691630521780328806505818655897433287891097945160165556,51427534974989332715769424282153780605573501703368983109314742,8276074915343750101992632363329719,28272909928323248012937596455234762697240961832501498149710293581350447288,3451282949230631367721658353844089480256897131689051401788051951069369,165508440006055502898292060618570377402,28272909865789253922513287859912797409247032534777109352549619981310372028,680645826567266807663659115866879775746237,207399332357042118332634711989919112424625262737200538608481191821538443817618008468236480,421287737797594343250357725951785858801667429656520528216410433730,51427535001929192485909281426544287429856256108302723729205444,421299187844175866392486158126435786677977977834028192071423502534,9168609895973645505203130618915016,85079760439177883240811205956677904586,51428123453277025217091037875907509875070914115829425648314571,81853548186593037870064481060550849173017295071436,3763488853160777663870545045714,231611677620542276722306134898205362146671145441318951212989514525872183716051,2268149173217337386396398954713,307100217990371337154734299,3451263203979314455664032215097952215820461983834100439054065188874461,29856974723800339790458168640317662,29856974740725743986920746115442911,1897311298961005107460267662897246208566073618153667313431469973985678872044316896,421297380676528926634727144670743333942172474793521520092137269473,28337441763843861489891,297428074212398826846365931,421299188310153285673124561475648457609977898699601503156052568304,760352081392434189457475747509924844389518520165968125,231612230515135109067664405593097030973128704951855715234250265351070453868850,15543233679281477673213590169162984833907397286428112263499569460441576661209371126119,12750672006461380572301073952110096476779662581047530695773981639251292225456674544637352593860982,231612229760250019967409126685518991049572982563879938676081096493224892311944,231612229760250019967409126685518991049572982563889856710736338587868326013331,231612229760250019967409126685518991049572982563879938675343190692683398261191,9343050673605217109264567979403348824337679015213107718611,3451282942601178239618332936454910674975676895223835255392032917957092,315254232048460730580505972103533962725667508277239762597796181424855180848037189701510074436274079269345276855527935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10455721302394765317733706469244037677180564370267501542209711303167263915184275419236052925909464019250924081213127187380991367547892434577462355592783525570765452626826733819716085645382026221820379391933152929590133814935141163887245634930448933431549845487308792814858156276961514918241961714208350946312665836090678552866473124134640411303133791628165448307014571629371970001427327474118620591144157524482076621949816307847599894763431229201232415953995152552395369462059468986163777709969159589939144706221641805116898475107143276639232851081237841138986334278470673118215302171714615594148002656470088162832454856035288612628397759243052505871742004036000637683914979342585816910584264830920448950376932761181704849231871719971725132853541330038340432329768569539504746248147564539728605534137719188930252396924585624546683627348184624122536633055816396780427773449996327042974603864860350790604296519011983832736206884156307881321739387397080680765515283872610895645732889681550525174888078828648754938013274039636716089241155846322654167200568982214877239028693928456003058036719476854972299513264628604575811198800514141074667954719220614028781797966403860031648653732295947972439710738981877659799148003339320519365646134460330752746352025242709055731909750899282020917465731368247073810717525040121056118204460827755416450708228620504870780513325442378937945564580524434234657601850321711844661850158601018887146451421477543988595615255377589891261387765964137951001782846045086606173406189644315573460153471193086089159817418730521061352473144637154484423710460422859692489087204460770102897031594913791650454521617912212688642717448962334180635904549481613667907275480860844062526058665497273644309759441302666176950556780463096706258876828563369443767366760877762707135524927774510865341439493620002027421104199344722274999504958425155280683891917787973943120050665594734645148892227777348054308965603675879387471019187850542871307481779320495482686027072852774527520607021886943106541958101050857216661892076443078358127298464827754620286343625083039989288426363234253816543675390238506473163912458695409138621672765295664679716001463429245914622626463810477430230910895650600715980492878471359106861203094266726849783121881682313447545066157840466790823250616141668813042880045314264786977798242429132941220506666905887505205325902062890651074465590347784592679154598137652574608144676522023099306450851001556343503787968646352072037796000218909417179857839574287437933754140716627340444597974317863005296487770559544914333710381111565694010124153644098636459724269326077157082046893833302342460591251678714548905956179238405304344072510341428572556604847837695541525234548830233338262639786642174063461624914953507313642980533260744863074926983185009499598086995984963728136793838472443077251202961666875677241265177134694465054675270941729538429670989291641967459641200042038383753232558991484753697366364792018481175574721656636395864637040471320921961063663164964926166497979772529239080232096992572250645704560757659167008844569254677547479739999689080255100663807292337430995848697049013761559236048042339781300860057896668623477409992)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696981374102753636903678039636833735813713,231612340943145774934551546831266007838234532337195191545972683936016603949686,51428270743472322635663206472251896589392250235788280114588294,217632328136715380398172900,421300393930426491443104764477130876858285216146546998743200574226,307095494650952598994856775,51428270743460265068738373905186008072202744013149241609694071,51426725805370403228759872547648668213073011361122403921177484,421299188015878223962634856400727486612345252476927480101793573773,110348280337824833009084591246181799307020939504528,231605383173950818781770954943511500069100783466023841971614752867216529763217,696981374102704114470388257062384223169428,4209150892753042071183293950869,309522350427358332196891543,276871759891869938404862874,2505817944576991537198062676892,421298986461989858204625328645137036781223573407693379616046853022,421299789931011987699763099626183207362524834509190271012464503719,51428221703615014927219739005147027777077128595997549332409263,696982702600533162113296851814684260576177,51428221703602957360294906437432102152567668984082288617073592,231612230582628770298826384791532746369811944503928617315691481336263396961279]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 612840285116139630840968588168920071921524036399796064895035497356723808059969553390891605411962686482516430359964741768522266941498253059790045630558811938617541251725394933709054621841535196755464765511176648337609040410449098571476913878490245596595444620761155521592480960455509725458191889475712013070569844831548168640858251055114216734067154028199203249314661123983569185251283728704712137907649877201048628857413944431466756264189722619158182814720845867646766852310492883765162388366212967227205230012701371013212691175045398245271761646774062289154300362414691795914456864986373179764376952081851990079233789303371362307603107132229828420537911948166821874189787089978081669438454663533567123553755786015621669635475788101881843175495619668941261272216797602178314837140287420923002942341267540840763247694419348737024068268795260518705064999451595286176667130423094728969410643573958366429206251957838351998889529498384302836373602721391089900591076978114005719978980856302481093031175625028935207368780840035330925681071624998613098766740405509924718277590948511672028606869702053854177394990146483998435965465493512287585748433149384754235616518655391333145340179690510667090844160356840838792516489698220752160186501550390829073291192514410836882453838460588311831808425989006374742525263378508663991170823660978914376953374684059847191843835756264194052202107381751724638798542425429574259759939059913482602770722528097856225276218713357957050444457352462191167445246635452811553918760373827611463808611626224710424883113513959290050536294642855110487635501529259788908072955131419930162144763333005623585588312185189453122370006327161823227557664299813294999228985732052537814381261260155454527156977107136407197379456305938581706971240028201521285622045404785433648459278148192137074745537968021343188276068216306552978645172782059114085678229198095014943392436250725184384459600573375618318118983833818833450544407580511997408974808703571355563637680890530948774785499749803666199827108351501160059982737770514961800109084644017614967052591597916801957362226087908839900607816042077953367389158865217381908199329356061453511409718096681962847436854345932331294913647818658316294561438530180535884412151432506773610133947124862474208867142105258845110711175998366715511098595955119062360996588884989310833133782335618938341042971614767877943306774111934625667014404017478620583509065474097349406957481488680749661892858076766957253460761401893220599999227746233088204924360638182448379482792904442538110899477941907423277116156554587932385293095413605409422118308083226408331341953993083997975133722728698840836645441286200249546857863442928111900310132323173395724035507295117035732459803740893029357378053751431337165477386047479777625364688672180102802638130601862335587928482999734277134511607925003109730118857520673215955597603710227572634518394374453816911618322436799628132014242487863276)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15542774161088553840314512694454240940573275096251055105544742075585274993807133453321,6277676489913379300385726629351644067206778869171096923294,2297839180797813478421978197156,295011107998866309462502565,232140323812314550784961703,232139142824168157881969844,154206675261193696308501428277889608885,295005647204103772118822080,2456305175609279303395256872131,166173459780896683451999504693614685380,232139142337788195829591237,299841940598164860685462728,2297839181240535336194228268234,309521760131525973862296780,3367348036162021218834153352397,2416686261748444148607893679311,85080734143396498348309954738367802577,421287737797594343250313086345111160986587936747084321067497827540,210378477620868030871776469,37487243005999187537112,1822459324789465032247671532816,85080734054267234994841383487504133393,2109692848188682590625582427411,231611678146304021055560110058616683559311762758306395504226615789292229111060,2139382855178826843498389613846,15254075620891415865506705872923928,3451282949029028502356316645051549166752279083974051548173136280562973,257528946796050267701947700,270827721035500162018749751,301050276284162519481888056,2525695110135119783458046684473,301050276302181319259106620,307103759981456849305906493,307095495623939045312998719,421300394028676817375247962895857294095006899194340266303890533739,2416739461273719729719708134764,19797533476369583633679354907602288,1499385804988109396926635883157298309199450330073928836231251463224864050178210508376327269757,3783299521305122776650426035670,36601799290457907310040,328834907061401578908134886,421287737797594343249822431835794429637636302410755029899678330343,766317930897629309128792402593240948249572225567698427,36601799290461129059837,2139403409131369572242070613502,2495919259523102719837941935615]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3362222041048117718254401034819594601194910482907361221573268914319368839989962253874778115066745657681405895835533323629329870865812603910406305783673276056164238894568598485646753113037631180101924158072729069431275316153455696360576590432065621331691745948536068329355790757220592692017595015002763347656378773710530686415214426899337399667207557576684294912037121000237910849187333875348679236198368034529608240053715480889781707865965771556409982291619775593085456704866019814989534875763673490388742433371156779826062611461738514765142980375894224098172250197755686536197530794474095293573554108464744258335003927741796749657973393705854790237335596810088981795590994729259182335843463112077781337042311256123625617770433470360789152554294292323385199335147102131866694923103054039590199746329965943746620730376597497936291413237338616040257744205784710797609351283351253100565670944393697640588216653348499565162532208257859525154553398595867468634391801607727631059774502699724298655774990446824513171694224522238493028414330924625033665479531559763069346426457949967014665341794946553863169053131405252328539087452069192685864388615552581764628397806010416844258168381713164360697074016426730786650767267079342985861145537582174888889223426548067085002802563084183953727241563424927451827597550513675446412266854628646024377788384651131359983225963953598899216841773318816093430036019397298942349120486529192170859234329105808824160079712424970976618504865031532613569422573637204619162478879290584724765634227428042221144957158574239716474942152771685374485655637341967305928078161624239342008950098032695780726237168995989579966346661521101498894322145789904995474977817763336384362228908206064162724695494015724241302948829354428554480398729249403619774887602992695203711314351872269439041766346530569972520321191934234703803756129474913228354016424295683081187698636172058237905397159735086642358827937786528633356769250451486188149320048837110270241558156336841296397039648701273127874133042209911879368971863942191855800848508487661239482019209940548767408981081606892212748221191078610929782758166300599781178950957073034355213296745736349252290812127735025864137591173329874777133088889384292251083075039748984841158936277340258314068852290902112708782176272758930092727811443722804251932842573872083619053643239055036277715285425695056295443388743137909111400385381573712512719884277224303507770605595265198744056127751497987100463074234501690955470812652435876861300074640183349491502097681512262165772066796763845419692968496353699315956917946092570474534641063654794472839010619961265648343449776155536606367257740321813100022438298056495378065351038895919022568007120835596516624641500094530709968518571059627065820431267152390834788179434715720265040975218864161563891431844350995412226394582069379833638607640830330719105495300796559672088949191697168083666572456033280152082912157445395046620214230285533500318816324871916897631226359785887962979635043550367715103896683433651701644897980861342256937636186974816417696685339268787937)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [307093723817687866930769409,297423793973223811311676931,276877220794718876200480261,297423793991242609478184454,270822702007711314342686215,1742394607749188349428592042652660005350923,85080734143383199721626390246577942029,232137076788919857973079567,19797890041791246993900453969014288,2466271569954772120498770587153,6277859073851295591950982079651828730307759584790170283551,1822468994867730253194719407648,279289906697023172663291426,301050276248127125394173475,2060145021257951536877679357476,3109856503562993133414639054374,14848516575010090123745772657061418,3451282953449383271107480868248279491636554651857420589535264907865643,51428221631767228882206366202533652087288326276641824708111926,421299990798267520073547585929582369227558641978078078875110616634,21614088737310196919086473981074581005950703018625584482873839931679765299113631100488,83086648750900355681845256570205646411,309518217960358054099693140,5709671416650406979233087592160175452692426327,421299187917801502502571223154969758021262867672952431631891050198,6277865072219792064288309774036660696579125369852736712454,127329866336246294567397409420605606806916784683930145187458858359868204884033876578938637,232139142337788195829591868,51428123552052613465319431267593717996694567630877889425321831,18824057038719933631408865756589928,231612009349212625097390850039315582861596965949598611650482870314150650982257,3451253330951872448713163868395919278727134826545315019548298757681010,51427534974989332715769427606278574214327527012726827845431184,421296576864093088648699030707556551659335940463785565542554021861,121638561004652183641295957467891904505,421294366515112613607627801441691977825192911450746940607307493374,217632032430363847251341311]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 122750012773924947400897050105559506115654951619344094021879007136148084810474512843335214504599666903939643020973999380030877864331441203148893186056645300506283254280007946029334813896136504711875795156779636818642510632986805092885550927166660559381792632001544286261072771068792773906087847377046267084175537490335790573728763383542224752701832875933081460852875855895977213779334050228043293526738954202035157656306941699854050519016645441410612293818754331077702015824869198349504473928554130343175618509009221261661020282240743704918075726103128679778329980857736473088272016349214071232763445002646216823139159586056321908402579180270384400356490772866827459691843776045401556980537587021590114365993824256498638263136516242318130723323274222488725307916013269271239440438641778432925884367598535642636566827353326322966342086381715713492386138822290311018042387325771324896451625960339407102747065773149492862057326832875464919334813634322712125162300829700905393300376169937436186985196957083564122787583820325373087706045385193769317121017651932448679631719419304816687396046831636160461762454289142599430460452873271302088343489629899081353261497514238043951082753001670455267631460222555149527876840540807425242646814011105271661934667461244397157591242585489535664177711350239034911717606792276178852724351325130141122549084402773426233112882607538079934193848889630092255780701749755863491723790444223826760946099589938689643105051780053984350306013402050800718956749616957764873329907664986818686266098677647323823805549538545550581872183866321932665788877032457443166169173848606326852157639948117421978399675077176553514029377993782778171449729847231923601133084117476783618477229685357244708105939405624501866559242766146991710202757935727719772769687551634751489290150002494609842900332943342509229422413285603406138353058590841594155726329541553049499558142679245066116094013537133009086873026594242954297774439412003906334664413856199829607918726970334071239700927099444517482405363728196086064866946984192676735666176916438617998662097134279421659973320991943144865577580465920661040578625707704746645803966104188872485415444370644763145087494115566386375631861643349149295958975042342326458771977202727790212070080781018178513372427379839234020979715239965830897819260916983275749349648670115798545177463918762984296755115736332847469892453998287250531922867425911186460817337318496254482680310491323481353797336211362820261478407717534481796526322105428049950422890711962081785507130688050192570434288838444989939953670914463646821458867659589825832833207015939588999786112112897999086674224452310505670474947900092381136797586708198760311568896661057934654238512642647780508552922708397797118142844817943240997012472920721536740378308767994858138750571773718819184795952357145543912730896996244004748532530203628088311260916560959147805430452978235901944076091649808693735535876348772268540272780300990397676494586709701013954318061321083480)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [85080734143383199721572292067951685780,28272909865788852138956379493928993742004378519107114081765536445408620725,766317930897629309129035890543687911125081584513069317,379621450331966111025312009,3451282953047378942051952654700774342571094625137844694265827801051403,6277859087370587194240859729917545648853248680794487271695,51426725805370403228738089823705374697115610483368694863081744,10080297100653150998396025602026772547799071308443588621773677912116515389514731395677437355602225,3451189148037892862900816595069388370927495318313140644335192844284210,200723731946773708741708341159437513016,6277676489913379300383067199428026287532942761101531263301,10304424826520156300107787429720395,421298182992967728709487535878043528428045349182449790131470840236,51428221532991640633977968821459248844651887666160947108753849,421287737797594343615822300145704354863446272827605422554835300812,3451189148037892862900816282793610075041728203194128456336390096138751]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1248919358147966195413783129191543214740113752794246362456499922863281077771960313724797943638183976194568419567349198778278449884886851032935845100590008391161060908264266749485458871299939241442080525657747126326003075562703320946197068760383405104989137415141769034990787161327892679493327251167991487031196525917671893493189123584341656581784346363424071411484393849174867989633590968807602041249788917682806886596826248729742969310360723801975539782665214369043962462095296906493941422139499138089446260399778328257266555466693975184820769722879428657288992336757520039401285905810720472604629362461760776117411862806495719754325568219033776677606687123323247705385277947300182964274216192860780694967105836539737074959070904063070002130115395387885541516965926644568709800096801217429448998991783541128828396975504185036981688883457267438800768219835365327819683568562463666704809296830399844409795073408861896297964016947544324780605492690084680162093488158574256936504247642907167757568533621839448382806591723134085942928991286016351611868599269940551592620893563528270917155744726561547663126250657370460768388853899847454714269894907271247434352249618197889290565792259116706521237169374629811917862957938299008034705985740028448794558797069948367330309149541990015770611177540125574166022740543719677233558895445564549548395007022896375328854594275069778539874950531417029004605171065431942209639058454545905322125073877508293796433188285667566552576566381746442951347303706477802064783389330348139768646083925239869325501632095750131077367058180328633780966794252607199184096821634054183435499486608556583407598814033732930057003635316738475512285843848386466213655124415659224945545357240156570826212290709991250510560192145327722175133407347605363339394314411712353712173320751922086277709952562688032557709324632910716368794048742652434102360550614226936617295553071577942500756074544391437348612185446148795088509941342583121735839008676207217687234307629782447895734585626205948414526734351902186009220114799546477974631502939159098252762311428201744629032477733610129010427372235439611416362992896592316020269513378146945630427785184753825061177656833898225882562468781426042386042666638991224030666516997989023742866806040666101767170088540483782356763753663050773854939875176748725286261458435004490421496361117474670577774201812231230686495062026171317134594485667815032517537719010189899308001828673067624146105157791917407739463652260666800182599439013745147736782635298004239926382056315881995785902007594553700973390102165445961584387579664779979677839375853396940048269443100838590782955434402726564081181137537517799474674821457693146442981595731345032843221816756364162038418123212478455974021441839865234377455945302503464702671933996259942611709154144158590152362904035190576697491938131807292481943025880)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766317930897629309128792402593240948249572225567699588,308312242935166704253448840,2525698735879272693659459170960,766317930897629309128792382732999614590946915572232963,6277859089928215059569939836773994106106743965192369222404,6277859073851518632077388772150787214252807312199279457029,421296777952120778780778472123288641774825164224406362605269431129,6277676489913379300391043541394204852584092350607376266075,421296576054923469719211999368445318480451109784794652096848999260,421287737797594343250134685832693652678697519428451690413775139677,3451261551041933063939784966440694272868133528887309057674408914858846,51427829214133178966430234402506352221739513989092713730159455,6277676489913379300388385085323392351214185023343175152480,6277676489913379300383067848881134658291376640691287634785,6277787238123040543537153224713170899350448375438863774562,6277676489913379300388385572220079589735507080017618416483,51426725805370403228781651949170900463139420170597054213796708,51427829214133178966430229085269771280912268268909656248955749,51427829214133178966430230414822285619486567899499872549876582,51427829342853839815757681700490229459114471716440724137587559,6277859078601577370255442220695436652555550562858892014440,6277715402394562454996917677117025723280088075382172169065,6277676489913379300383067199626120880304025394896807670634,51426725805370403228770762913429489872773290995246499584291691,51427829214133178966430234402506272974234186610921053390910316,6277676489913379300383067199665744632967714480726977295213,6277859089562839650237214107223072897927673210278386086766,6277676489913379300383067848821684522186007636395936723823,51427780174275871257986762947717476250057390911935224627868528,231605383173950818781770954943511321576014280162717590807808645883833467679601,5500250407836528112455320900156588615911754193565446486516746958418802,5284570834499322994097984779460431570522657038185121906667918076425075,5351970701167199593584652317177980647206749899241473337870677102048116,666480772440893817475991257022224019337455661853788259622362166134,51426725805370403228738086500310856789736445410171980696793975,421296576054923469719212032036217562605973327177532092112084153208,3451243456116183771281809788003845214945960032643819760866202595111801,231605383173950818781770954943511500003753940215161338413637528729514701632378,5513730381170103432352654407700098431167175706923378061662352109548411,231605383173950818781770954943511500069096130843440806899604056633072053138300,51426725805370403228738091817547041519625453241538943663747965,51426725805370403228770761583714656815696153369562814145115006,6277859073851518632077389745825343626630743022100049834879,28272141500726418308321649773377868632197256700974413665853473928933159808,421296376094980128614340653570667861487411179446368714921023386498,6277676489913379300391043541314971854366549554497133491075,3031252380862857524229050379591741604623308459781088493920290232082562388194833284,51426725805370403228738091817547368351511860236921696303723397,6277847101230105617320683821239194014840246000700657775494,79750578122842305803070251899629542883007052729713056595194759,421287737797594343249822448169348528640297099361790270574728852360,3451254969023703779115982034178283036343712730923983255791257940931465,231605383173950818781770954943511500069100783466023841971614752867216530879370,21614088737310196919086473981074581005950703018625584482873839931679765307914556355467,51428270737473954362230995551250040438555697744425825690989453,6277844108074752363631506366418100195087467457759746995086,421299188236494724123313667885043473547622172213632188158060016528,20608195925187789342023578628699075,3451189148037892859902545138417129473291530976478297063303010772300748,51426725805370403228738086500229410162502371485679875041539024,127329866336246294567397409418797335562614404479820843981356486869794224059600215733154815]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7967970246992359035437087831542609239924209280520923309526869060237543468343679003704538613418223003075878121473353334065491261857611118628045725358449662295636182078602089508299998660898807588351727212984076022118803329504261827382723433586412854426756894610737676263757809613197820588187920283528727776284604598331640471126473778117718766090728609312694579792330732522983025424879140617251813876865126551700596314435966710980011593955362820550758660086614885387836732023923499227202733895724027908301386877337948948975494932731431252259212907295138133795591873059185611196819962363166767505892799176496503039529589953152958046571264587853163139160696976342672754468621145519269054637673964392393436900976075311871827702400885957792422239300103750271320682722549266972503905432342023340000909929109858851235115933247147272002960400747213779413183910381179231561409405856794096777462851152723218745129068830884557629648773511441978966641540962320782896309760803512686182183717993511219959096076361086219306338066788728740858964826280147279970497850643544229881725349504659958076842424245780848497317270563216329634403620779738147158529039027630992182473517301348030289163713190076568696563695365107135202051770336066692761505924195642304409025633820668286936631862315982814565018217820022293557276023120736397747534171495095781056943836643683970203181949722367477573000071505890841064570139687940303127859244921396322703282566824043663528291522431981041408064805623305937604662271323911947702980511218456499549998981387439665002413876765782989042493963049856960287349800457633566983591501008001928140415080571116865291791508172144783114157438134518739261245549506494625788623466599805347847152165193415016883812941471924018462462975573723192649135674752605457149070334069850951880196590540737101812139160980853973603721879111489255197480587809548670193727408756219987353687738411970082583083277786926835998732435699921663013302089602135835569807405726406513505723244090034828369421521049719617045986183464002706877025166291177246751272041974625531349443352795724821189646935131731433602119371913355637728340742588287119798460146497459204507384399221120516789730870195992729144625438768100837125848326887622496606064664804648370996003217263790494958782735496922491554368395686044446450691382547570677327409153508463648682234784000062116084821356876112138820120082483337067745313389752506781431501271094549388401829945083946381636106992247651962860509207423938767799530732400304413993928384921718329053996467955576237870302586219398614678139210589181502732727792154176018254831686513237038507735593187507236329375826321040697408637294889015791484699253690032458899840101177843715054210876233914404260482665372903719332187538157416732291640051155194224017651707207746057390871684685059765680324238247230986810567789737171921200781507167250283717606987682923917422243250618015016399858432139512803030996394639625073498654223844180166054874422509208416832447584654252140493212642260986623417612919201505158927390594726561364169346538182975494866348006669007426031386810435376)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766317930897629309128792382733002566106056094496601153,3451251682232899588585404116428262793762917312765328462628481316303938,3119760032732722245079463244867,28272141500726418308321649773377846872071568777346815663213921803085952068,28272141500726418308321649773377868652801832227531967491723181517351040069,28272141500726418308321649773377868652801832227531967786943177283339367494,671417286112857435602456164569896071278290305946041634690908304455,645089213195718138927976657648978463198566532095904356877330560072,653316735982324169138751503561765215723480211424072256194073605193,671417286112857435602456164569896071317909223496748072363084756042,651671231425002963096596534379207865258116393109145114002901447755,646734717753039344970131626831535813743168185512244374412855620685,671417286112857435602456164569897044942917812633517731435286639694,28272141500726418308321649773377868652801832227531967491723194712832750671,28272141500726418308321649773377868660778336284597289431317592120252183632,28272141500726418308321649773377846871407847334225102256112904258126492754,1897311298961005107460267662897244746529158503483704065845156372560024208347903060,28272141500726418308321649773377868660778904231692363521583351038894945367,2638438566566186147349423093392893189202966677078318418296590652580348489600939096,2416734624242149630103517410394,287758586387105632583103579,231605383173950818781770954943511500036431017785602366559323377625512715105376,51427216215916832610886885745809547209573080037373678177367144,51427216215916832610886885745809547199897393385467179890390126,1257883702847407281449993221232,3451245095996359851879363505979072082839310786422220412765654037574769,301049538270257990450394226,183030493772962572867020981830724891217793255548583884193940952017961568921623751195636851,28272141500726418308321649773377868643495857033361750813182738955709330549,3451254969023703779115982034216396655280851501698580732158656304657527,37783454024602115388536,2139382857244862179753859855498,127330170300720910052848345612898578918123622051982476851113046919132531821570437047268494,309521760167592153471825041,51427657640486404531007423813362134623990356004048260537136277,421298987393824974205927576196402750247601847246449516460446725271,33797732176031713473688,308310325320554326405624985,276876482852898336198145178,3763488853160849721467804202139,421299992171395498041681651799050798802680988929873060401127896221,3644649025913052998198540940446,3644649025913053013596536550559,15578752659892632836814064888853665,18337199978859968013561975852250274,34156647478486546852598143961937059,421299188604416374762201251793863098254414523674576463621273302180,85080896313541645765783302704748049573,51426725805370403228738086497065314676847674224944559236068521,33060024428309432022186,3763492480380958365525487563983,309522645737439278428796160,51428270755453713058501948595685764281211482325327102006932739,51426725805370403228738089823705374697115610483368694864164226,51428270743460265068738374569962324674701037722843836665181571,421299188408244972909954463167288023907422847545286994674110969225,15254214270175963456093280316831116,3451261551041933063939784966440694272868133496238342898582193275581837,28272141500726418308321649773377846872071568777346815663213899810437477775,6277865080988801888273727283288480253819672614385910953360,309518217960325056939210129,308312833212951669333341586,309521760131561157966476692,51428123564025234878334187973761693061550178172986655832814998,3783299521305122719464814523800,309521760131561158234912153,170161387176930189171688992230809023900,3451289524619407524442501779317306839343983393729831110390360426427806,51426725805370403228803428690857937280654363026712137460626853,51427657640486404531007423813362134623986813256404187254896040,51426725805370403228803428691101326192271405612955616951940523,6277841117842580801456754686061606193974451256189888247213,6277739347637388484510330499963847508725772808106129241518,2297839182273552999923379877295,421300191665523052447331963330656764024469293952099546001094489520,3050435381382128947448821462451,51427755732175102862546446356414662078219071635749062330037684,3451282950234845111591137367386963558772214093755412558759368263480757,421298182992967728709487601220233669781147471592732991336129770937,421292157171473160079085741514640930188932309514629913518378595770,421299992245033111888703098418723907386566752792006566766200501702,189993019082699585857196333304780383021108201556263411671761571114850308005757552952620487,421296175031580140459550718241279590051528228034538348210935838152,309522645683363088961091017,51428000853633755945987819043901710701587649305532752259724747,3451258267465642554905456814838040741655419126361390053224996073125329,6277832135453339348874801415506507000102124723951417701842,3109849254287756101743765599699,421296175080628973944940238781744572401659457141573971944506930644,6277859083351457691580876704857412358883470376740672779734,6277859092851218334231745673181363771539310004504234309079,573427154290132456610173106411182099655569368041217562213818738323702430412225884499880681884670760039901,165506735857756317985184945000879109598,824311924258614837729056785948597688015348520173667516877568931699882779514725242406539243755610582103530,3451282950235041280007872698344073541649631837494049929782417075484139,3109815400085126236027799713260,6277859073851518632077388772150834362950068093095798650350,231605383173950818781770954957762122325755518438156973632655804666434233841142,3644650234838872595242509940216,421299188261089490795652101334628220494515076658625869192092726778,421299188261125408659891145604745994252963912030116933390268904955,297428516934256602317960701,1897311298961005107460267662933166630611416403523313150295221703356816048237327870,3451202312877869500522633075213443856536368465346164645920439520212479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1367857893238206682268336838457449087097947082216216982474910109942064250230011275807213627826183105524460609380315019575446981906617433795639161100789252679236082679283781459228410050677697325517660964509960860301392945604736445215491906396047518595992958114660089959242114932425073809489746758403046643929483439242733802412474161677850032116563731228555475624136267874364733855545732611958765546276314531691564467368327896513065077788076667333987190517490884719914546420731173386886148000714845355531449746554454570188007692656418339041756477043289983676078088561926091154246847820562097847961011847661201585219962290785897423657940575602869349587637005761744486177337124249219363817149787126254001974906925950968823440867647876135490536220765337157033344207384736185374983803678937517929762954076341779430738823920973887216517573230956527088496435834485005021996582821347634197938980533705401061198619761430875235960185453966095197316251462186446960548440162945655697767250479691648592566275686179355293639660622175918066062140713402044914720518441995410445236760546446243748650805764249452855684414214698764107357979457357463919087269503989580645034790388265964076259762759306406100635628607520491511190388117713628633667335987815320064414119833594336956975278923047142400239321519977625946089347324577298251634148654339524005889528397182705506167739555431851930028757428448871689754833745736504438773344193013337334236030149840468677112143619792125655792391159546529430871589396138106123248417222793857277919741775204848880903340456867901977409648758921756757506499891774494986675213432998588271897699007198613183315194841410505975015561181077656575353624309601519591186313768184198134034275907710544241195021052603914959987081908978288264853457417593395904954963346629428244775268226338688232117489688614214541445593317441493264611980023006850364838800434128683671864386011887235290227210417451570534168226197861373452407507915917983424593775816219172570729269557512664482939090968023420420773933626277485460642234212582183116912296152590588496393031706049058845208247812849822294887629638451724562586158075894609972901613349321527456617302074167690950754109965930497888874354602884817598918252918830862991628490521536020266859472399637637913802267412260979508526115617098741596547487540753962303584310391994982256677536256500220185523589534536882032773467801740534224062034793142755448606726539395086786104510499734288514943309782863170443336086592365563298967796926664306813591873557305617702778985170471803534368891473815879230988300533738534366257693185989741090650062843328066582508919344042440107967522964022364797944632169285496383882552978052602442794894615339211010496940136231755839138273313981524930453303431374597210976300521903768112352626010097630033782767762727791840000160590759146770991715145552659572930858075052870556024972481757833762250008794021368478384365022238390362373486947448119713312209210580678588202894674354355456102875179730595337248313294820852546474496650653130571890567276791760513335802789859122277583618534582485410017685691902745574265328799779499542571663852393990062386170415381706057045271494195355711174834674387102287946040601326086178683474559569987949717388102111614457085236749445187391203604059686974034989576923774595361495774556137366097261337280251432)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421287737797594343250223910591559420370614242429076697362721945092,231605383173950818982981552356323122973936782345767652107917421547100375889416,680641837828534723941344348956077952316941,70159126455017872998844341213748784133522611549711,1897362869031184364125578633838847794836437060253949849491376418761075119761929749,6277784244967687289847976743487360603633972635956432746006,421299188261089483122590088494768935542544330546396974746308982298,51428123576005894728771117264213885425549145204517773946140189,51428123510148438519767783462364090388071910841860200749872674,304677643984659205938886180,299841940706200689240061478,421298986461989858204625306864406935481337841709206365959596815914,32470161148235592414764,51427755753133401717280926929185053500578749208370048979449391,51428123516134749226275161815326383462877806090370900445902390,51426725805370403228738088494477398720449291965260662144513592,6277859094678095380895374320935969812434663779074149987897,297423793991242603572082234,2535609510633466722034417907261,421299188261113437499979768178942987870499132955902931646809388606,28272990841075550347263360724935125862428866210015794925573654537450042944,421291956108046225122169810778259100970634134310502975290939291203,3451266496595489828785727590229426780467307414978445203364077005715012,231611125858314927243607405162084157844023905085183258815933871032813414004297,85080734004695224972547160525899839052,421300393930525267031352987420687536840489437599733047783534638672,6277859094678095380895374320935969812434663779074149987921,28272748171936463763552096649038371416172374359323658123584501953833743958,6277676489913379300389714313319161551051433840224184317528,3451282953449383271107480868248280156412811821141470379044068805326428,421300394028676817375247962895857294095006896094314479999637534301,276876482798848541182441055,51426725805370403228738089823705444042309549398112785185125984,231609579772738874816033837234424453610120914482058392087879303740073203480161,231609579934539693236388774126959970951941402373073615317216792163878276707938,2693815559385141724338364528228,2228553225847373309856448689765,28272869467007268864094812026520901699762460302268005219278469976944817768,3451289532654195831439475585131621582864999443191608223177964608829035,2416734624242149627904492615277,231611125993140993674645764574822504283749267928470087629959073453273899087471,18743095767405553096919518754420339,421300191665523052447331963330656764024476548097439173512791340661,2466273990020326973548693042806,2297896008576269410524477961848,68697714047903646891481162340115259156244784035451,217629966953473944232965757,43291204276218453967650691313339855425721849915052404679449967643333539463,25680714168521618994825,3763492480381408793662777603723,51427755741157857300991508417424059981301526145309337722304140,51426725805370403228738086500229519142328420986268534650451597,51428221709593652750131130117788751506508163332868751129589390,1383075040069301583723631942694558108366486,51426725805370403228738086500229410138322674231513209339917975,3451189148037892859906564803311925382180838442347011725283487096780440,28272141500726418308354580696143579064601048206011857619716856396169623196,23192507212243601789208536780368699099256372260286060264713357916241599308689449432733,421287737797594343249822431835794997614429846857508195817066083998,766338757474378127114341286772362550639678466882418339,231612230528674327797186553088380183786316935499892270615350840081108203484841,28272842526811477828458443576302654269479961752712241525565476203178243755,421287737797594343615822332820788164628672469030029658413600093868,51426725805370403228738088494477289781725834851796471021581998,28272249347095908731838318883730785187818268163810792910650178844478420657,421299188653489156778795485842270765449533361138649084471207540406,28272990839431050837297746782634768149170439568286139461921460881196332729,28272653800602789029764581655385475583833029083320846579205486618875279041,421300392532778584821116444199509942787287129188642089984719075015,421299187329245390578454427329962843306726216870898081971144242916,231605383173950818982981525413539948113343795048494495213322611203652121999187,3451189148037892859906930178748483356612838664940804834367051123668820,2287990063768978781201242535765,51426725805370403228738087165249175130379705129693209009534806,276871021986051799087101783,28272141500726418332883486988868321105671281686832336867570526651380152152,51428221532991640633977976797801215037724048651126003050231643,51427142692053120059814123643949546746076216882817836101547868,51427878379718357546356792716843552184928754439874611019921245,299847992139194518105274206,28272842543269737694708557303586442640147857594433371283591228816990025567,51427878379719453672584790894032204948553291652139352969328480,28272909954657347855090973476355020920490374110152523692174484814532196195,3451281305333208360960085406856065554462993304275105399515122687686500,305894244352561382026786661,3451292822257803655457334304107048689249457653265694585385520102389607,51426725805370403228738090488319441929931782571557798626473835,3451189148037892862900816282831727685233113134579633078810899278739310,11882707273229606318221917884316942721739876544943003937456039515815251911567539880884571780757364,28272141500726418308321649774046994475203331064070078361210329629856118769,231605383173950818982981552355957792182432659993370830182834528417830510278650,28272950305708852864913073222994955682324563802032626722750401312470611967]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 92892518115824769315312234155505034112728144040998482805103306252755601267856847549696376035508951904250350400657655556274823604227550899460648688983698306282978662059717700428501206661488182286297866800894571975599118569477731168500939046116903822258236894523986138913065547246838360977339597316526046654409108253904678760925227081763386035054529036051678266916895133828026450425079722861268732254375082639862215100161782636828653754763520763581603310548781201259670882367675323194138904812562269117887341011447133637868820520106988746086906076375670617147475073311569052038730640838590137192638698375738058556449828539235340181580051063291872780029432914199844632873911760720930820172398640874765635936666533936743974706355699099171519136240091938953962610323488888080138894091247174437554485481334780648395505725748897578573004065712289804561697468005514292589247294707041188569818855803609539911447466808233381599384981426829779889958869332311998652009649056186380177197683539257238092636774439723030705613268388541650192522524211201828604934007201318687003111125911912076800060104625363701965669750553893007634151958385058325125318042417022897459328980268737075188265233505319944129224349254672877460462906373751162304615596398787017988796953651148958730301394528753497762338196146774024441838129022305542221279684520930278727102742060152631558297957611985639795714642906108321097904711400940660194210217259363223683685691205936990953132225903980828005942691644644819038063450899837419074128405336603565920092035415378479282321909993884962947874227669492278635754994542016555228484989039329193531954366575862260800890798161972940416984694846623376580755666322662570368079825249554106314853448728438812166473243396170872043181585714377649324988609739546957008193506540721826527237840832671980609638855239338714508085941217590400342281048680525136880669387419796756514860012760035142776647513045920464300553624351144140500531567634710679908635663385233029560424779540816518707393017372174216180997380424589990300563227632293662180641662499831461652205568494672370756528775099022627238342127783511338315046525188965580561630619537874715898286555566996846105732507438622821557753232796023045788270152888387267055016793362916793114095464012561658967908187974773848060456441157470194593539786035898894140012663380979896699279347528091279994701107554344522231724511261931920995632736955872453985016473531100172165665178982961420232579298419288902370180190962820648994586490417105610084610790377374412879918841404936149590114996648891064196691561258228288195534492064688359538870863056902736619952123154156012700695425384727920795452119382096902829732086772000463891586933086785054429521425013241947313515353800735405094338875028879376334423761295159859999288799145950054614710891060041468149098746270037557579772797982988977439112929674093820885202164895137980750557336468582237243877356763794142185682235433204441027532117780936685121611963484597588767066616630449877501632773847965416166536429778613891230446032997962373425928868419725708685590906291999526167590150999493206913660793070347872486651034693039644940312650867027081078506718091048371446223795825517536566469412800827050)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421287737797594343249822442725495677620729550712895394897466767360,3451202312877869500522267432146160111098736967503958979424296084191233,421299188310165265967599589072213099121773805905916585300144175117,28272842531751004901633770339857681167916473653317828322892947382244489232,156175039006834094190630340430796418732795237975569184877136584229620066810409624648431635,3451278006087555321844921414194065752600782736699954741094530417965076,11882707273231731141967374203108104002890435429701764279526640881003327467143477337699923087931413,127326405927637433059856487992969043702465940878245028217604146094734350285064502214014998,51428197013062986779756235087988379852356198015721612464044055,1897366487534134791585206433704090121304788778634295995872514297270627000372181019,1219712916790592719588765359181603856693280,421287737797594343250357687835508222242778152470493622752326727713,3451292827882798028985852050820407252880940023890856805492192888240165,2079954714274128687559286910703878406125608,8544730459006614336523012912440033250067254598628140735742971601600340431573556757093783710971956,28272869439033691438680153659096872823200121511458828045412283621194348602,1383071049788908313019821081604357647972411,28272653780851913429691630521780328813152932259814885310802944370463357021,6277862067006871885766565253297340333826382368087104305248,696978714916545807370400921244922446624867,304685908990675565065713764,421299991386820638842355740446839447456020678097701208228334155878,1372183345871839997563591605088880862148714,51426725805370403228738091817953125522210871835627229879220332,100622612327979129748191132916006153065820039397213144728787009908394137989059667548090117980911351923,3451251685447584909580038119049930399508302792586616622798259315030132,231609579988464527302672469215926813544160225254538790832428493483974709229686,421298584727484780498647628118776759258233636171256027397517228154,28272990837777912318931274968892942406236337339362368407405157186308159747,100622612327979129748191132916006153065820039397213144729188423321967689205607310476997788488018999556,421298986461989858204625306859086453308768941234619173201545279883,28272963839984640349903741332581249364055986014651751373162739309420493201,3451291181372629241163498246507006698545919214781971930140447083870704,3451235222969015924643110174679778450771521585185159182397176852789745,421298987467429662613044777393410838461774646781503393368743754226,3451250032510031815497489569418755020538271471218488587314155165596149,127330230897946197667307648390371548378250917969994778873561102349745245580172658474236415]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1582799700302054100443973236379644728120699534720005008419241828456421733188837121315222613658629753083807254742211078826761942371654585979614149549870348044245677435375521047066940337700876853187485698614229031214665944850396105270095764040199257180741867817145715956165505084013813114871884643996368341549953131432192941851833586027530466232510405612753579861406805598117527382624653620250836484178147771616746025823268483953938666679436263520869890742381968000223895820103198628405018655594641068419424790193717040344685123032938412112767463899187827059512197054578605653428908585141603784867606341774134844571221457800031983664782112066557442276707423376217572177540954091091755819740985508530717360457079072588762140381646625522276555582498355750228120731167115674738704200620873665896834891042989233067441578571711520186602859673488184207840462094409299750350795564216648120540008010577177466364316382059787131243778572702787170290676543566482214212800539531489415505085576992572746914887467304006729561206211827448656873900108129118135993839469862190210533286173218061455683016464860814951609546204101962702227046214388531778539754290553574922297900259801929907522520208267218184369964757272086510290082113004588245405874498253374650418165641687889807852134370484991257765500092095523459462900716528996216210222005719404369260327288202609605444382711719542781831190697236225040098813017440897142619050903192418445816107355752043223764595774730573438724962442594410504012381061095195808754001640426031014306855268539000509033909592935753918382892040319997506579110380740672706628401296434086134689271382142315278000394863087992355023191970586200659819755411005909693075298666878172437927074152560623251188406909793241432270667741541678601725653419745471549837773932081969602700408307506826414879000555119661324089982932133055029794728792930341091039236894703092526470896812978940675944603244956824812265918476902383496413358232184385459078590501159370036325632788322991470190514129940172011880707991503984480803762791009394918886480850294364685900346383770573903370281011860012865998951901072843320401875776644245313981740822974371552789573506806921313003823502937556075370217980506158848413358004511557002210371464872469900957322222732350464878898161619289461478312988778794770665038746515814237508283473996902168133629549585322713712254008879669568130804693072307272894803545417458796594295935266005690806637753709146435762955816472050315960527711961228592222063414400105990079541577725117254827165838596563075298959706958729899025892306655610657320919867108187101218837861457714746653971286542897437609757343057197009955757314453568509889443678789498860469729858734426643146429448232886290037047645912630500966319902320031780628813490921361731848618612773152881438471595782960474915156905732158120001391117172415144326643179786712160110062786105482157006043315818616953298542010)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272640302525691447822899877622187141702316643989773855392244866605136399,421300394028506206058521645962230303857938042756761926990348696094,15543226253212774213592175185325765471878312959388951078917380704063391429974130178604,421299991313197995156783891118376463558893768388021845333772614252,421294367103602874652382159452254332530371897927758389480646785648,766338757474378127114341167915605175919695400084585090,6277859094678095380895374320935969812434663779074149989036,1897347485314107955426065420134616665547493520543796327971518197158976940825393859,231609800871274656958407430920431974601713956326869098496110914688141915077317,3451258266661535939798058104940214538813731503842987334199218254658246,51428221703615014927219739005147027777074028570211245079411470,51427412375346063444660755614229309680251916664591830194862868,15542774161088553840314512694454228967586174423613894478087749589920155817341693868821,6277847108903167630160542132516656706197619580771365043113,1938474340153106203218856338256224802454476,6277676489913379300383067199348740096579336941099885542377,8544979008233592497327313372648166396306686690066534133690264275578308259822176146029794613509110,57423628129201136909614735309525190214977509860066552836013698971573510869545455386822345043727065359626181524479]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 10292373360519065274666351135321732838908503507722470817310102281536120339650070465879748846249610023158214301155942592483560682925426448381293786277580999055310820655268241925086901853082585793953302390723819753478076937179117261960044489261176809520769168433711513963285354125709389006049516735193770870614136844544680965608134167252456906219691386014458459594945897491339558947444769305394723137857043600389893726232177250351018806941843698020045541253557352644232231120597130684656411692071630749201731118349163163892998698101104437291447099001098034075444463839003728182141943626819695825913963404393924724752733317380387314239965065309335106049099820138898150671067003565173873096528636247552328024137444208709559276645276238836313352564121579524006353323276184323796328838956198545015196168571012878886999616671973177377838726249482007572559688127016446698377213501402164658668082684193731019034869662190741516189395969988034886213415884510430795646381092400658995930939705601781613006752347193146894885007310805285560745634335490297114169511288189898307462386840147921353999148362166861567289787417076121695527666636767364725667883870416189422599582696233746575326340479832930646024572531142804342727199177093669420343858533105955168624340517294463710283201450234533315467403394638176269668697141134305956231486389798704512700330822154078519319367773096430833765142335588372554289343877911883306823993767838327835484064857251756677551122756241664082344845156129562445565005681788095950351726212779695844174275665974468104868850783907194604552279828029034651039001357961451982163976047971754763185475042481385044496184821195716576584083743549721756140322317342630636568806906025546586871555888376403066376930617860387352558402600778035783738707344637269872013751519522989208301701423745287509980796125996982102434327527553252245942599061237180466557755213793044843895770055423792835982901032373063142845474620860720365461278013108539763869122052788647174897523229165316490153338238057903867590709241222064594513649835077515362972373686187709352361873144635919399020106586484577068561225118034835239132637805359555155559771259014786334970653502416502358558649583745406279747741476696282783112697568922702971698777432245305186447340359110297913925933657566474557713670077220812989489974390446546507998252826409403706532176205606271751801427842580926800343039963708689525807873122457652270175230681410434211414080986202879519316460476307297394901574320409695261668670806364534425437559551844619442080483272014877883946804150547930237777706218789625341838534489203352833491426394127207731797276278705743190615442707246194376615885835965031920203619232914396363112086032699949665881743973152079489782738693945349771401067948005770255857183314824268055575707303146618334836320460326086973435777749122214040159527131661389710547132)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451289536070263362386078549896713637547636537924634835683979388271624,51428221703615014927219739005147027777074028570211245079411722,1897311298961005107460267662897244747019796682570055478282195994863300270671608843,295011698492808666714127382,6277676489913379300383067199418122767956565539238264060952,6277676489913379300386391243329712559553190083494405225500,421294165647857081233798680975471456061410579459786407755881135133,421292156975301757495954253520197167958494419464184273258407017502,6277676489913379300383067199655843530505070667786133715999,28272707720496525065555235736939857393988278393381379172226249992694938656,421293362816365070091168389193413561913262670177668545387718523938,421293964780601548860014238227551051766422256942552278900346731555,421292759577068354617307581755981795894470365290306941805720255524,231611788749504969095747722152186339232628988998598411007155818219163102755882,766317930897629309128792382732999614590946915572988976,231609579988464527504054709101641783780493546109117885368501538662597442944049,6277676489913379300391043541314965809737451481351259962419,28272909939842985117719232992981558395519021539788547720376258462397775106,2228535091959916952034807561517,28272896445054486145267872791240754185718004548917031119731527842410544437,421287737797594343615822365491883478733758291494022032397041941847,6277676489913379300387055857327568742631503823844836392282,421299789931011987699763077840135788213421449807165595078930742619,20122418465115932443321552149986653,6277676489913379300383067199348740097169668789051703180646,421294165647857081233798740870484945743387007139514845286957628775,421287737797594343250313086341787684962598348009081515387271560552,28336523033931884313961,33797822252425529310570,372367600248345565317447019,51428123453277025217091037875907490063188678340401002458660204,51428123564032907940347027832559748354729175636741460570946926,3451202312877918546366982285611668113747347171037418328989918563679599,3451282942601227285463047879101613424652297709086068034126703957917040,3451278011109285750011573689028449116448048149446584913887886446968177,28272842512001333892041919575449720845495884050426517888391683276128140659,28272141500726418308348595116187939355022083648931452197900523711413632372,231612120060319188425487107145241488221577518896798037199420041351071580568949,3451189148037892859905834320172991681018023691749104766769952082640246,80427462463834197409725224661149564279,236630168445999530354504638092465028472,42186924860731963761661130375375607589874739153328177157561826795769314682,51428074530154237876398098859132220616254085727110816890895739,6277841114919399109942329885271578513193012580638168202620,51428172573950989054240763675568199787206465835350438465256829,51428221709589268066802284790069757793994665611173543477001598,51428123617902031236900593149935434024595123514848324334402943,51428074482263752224339072035433876017806923739025219322658176,51426725814350600173198525886937582411169273296471233448394113,421294367275323191885490417850710007306944300270235760395218599299,421294367275311219264077403094004082720794688479738738995826539909,421296978525044368165545283532160059203416155968204427204775656838,3451284598953401055108280822148911634522890608348170674312079631203719,3451284598953793463762133838125992117255339052003963940697682040077704,51426725814350600173198525222323584519920262664182332482928009,34093708813911246159243,34092880057020468805004,33797732151842458156430,272039746358558318350089619,421299789931011987699763077840133273085677366433084185878551870869,127328348774391736163996992908635502992551164210928775751044986045220973757476376759516567,3451250039138970025099084315809483751842547228639451524163961571523998,421298987369239191749529225131805589332263941047188295210983767528,421287737797594343250313086341787766092236762615763222172466953705,3451251684643306654973889529741205932680349029953083237946703809363436,22342589627081098762565142531060628836170997015265252834745295372999828640654087699956,28272586395800411244474723555024318675884193762410925534341063136135888376,12550423221840334843467679159629275971599941408584778942174724596052444661938511718684874134273535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 50702077504409787683975422833042358719496630371805724206883877609956455979115275681424766092631858596707792281214725221008436103824284816700685073242863315948706546357916536323494279331063660270716771759321979665980794948584845292513033113638408561254299311843010174792517795371479820181850159419602056252372051522088248274393884978536784550859954895577468812217839494591249153316387299809380213163256100648835826273673015625550790314303914900993329404592503407952899787419732392925235440556320296820128903518898641952523011081322930909070795401881589839908760715022263395035361976144066097997458871000372430489355887442730709659140761256493629729203476835024761074618394068661953832196889137284302161774255752120879873970438462101374848898499011234892291684274865240037742345165930855303754286338261397750928370646637371156032561941452699731084228811807728007082021134212431659412640575411221483748803116433820918905912482880778170772141572953595455299962619008402926772449464253843069086081142774137393329370865231059000656499106178543783028614566416437840501335700648407780901395460422744976484100620330544949279217959327297365412577974958114139167968789902854411051724706409438117100381488529955323382948164807601736866770965434907572016240545732840442284430621877263322310886293896425963208300055106206906030248869913649639755917024707823361945846560738577118087222391032040389983030319680814918583846008716976000975083591912372080502542282734524963460988941054324086227681680429939419115556538441696900794848631696205060766619267030045789796886984062788536304017455599445655678188289983889188891345689453836377562234574155786824942029246013159813639220170787890452667567558132172175915485653668716348290324990754983608949985556438799710786186037171636090241666465331211405262770935073519067373385313140917175886242776636571613559479048060534778666189726314047372272223556394360491334261086345981147708002913662913959935455079854448931938815453602920186912072251241068409189404410549584894760124233330359667105363040787440431274152822012490976906452750428326720131203216601437877805816358384496405368279204238132493318709550543182414618165110470273624515912167515893178682367066689012599040515583543595430359602337767482745623330487564721909672933037424653098123594312993027243261004448556467863898811392133100540952463960819496674488201302708368841144095059930858881204493484535664485778670790943491200704257252043203633188625173166714200718861484254424848382751197199823469157347605087551595506215198123592872645391836671589993888785093089640791041358982961956632027117195599140809210811134408713969440973233890380547676456021238690025236569918951382734581572377566173012279815505773409830104678281497781622523167552684171174215378589686947047325907518659582585437929274191254930112791537796870997904586435408744934441069967683197478137711115317643362623076217444099976292800272535805082820979008172979563696824999918540924750138519474459334203116110594914163874581960626754958298243626273360905693301288066663127686544890181261571505518459967417812549332934239702056998208380447610841909919295363014875662577625)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421294366515112613607627801439697973572287073429841920833787018842,6277676489913379300383067199348737678727697698647396597359,51426725805370403228738086498201169223902296414926165350039152,51426725805370403228738086497064819447636714982343523114139249,51426725805370403228738086497065195783827985116702251856477811,6277676489913379300383067199487447410008972882040790990455,3090490882948668574283044218866811877856034975306646398296723556001812589964312186,28272141500726418308321649774002392984806269788025669916602290792679358076,679644808899463465813231010482682823634811496720388679422368661117,5567650274504404711941988437874137691216375781133424061821447140130430,3451189148037892859902545138428023828297991291320308156538667547246207,516739857724664067639889061409506259733758228537334911363602562690,42186924860731963761661130375375613037715761007432207602300612852019641987,1897311298961005107460267662933167727049887500257521055441137267255378929738071684,4233132914480448042105971191066665973358144676895240037747236468440709,766317930897629309128792382733000500070719839026822856,6277676489913379300391043541314940422295239574138591133412,51426725805370403228803432679109832076498934658867370319429357,28272923408298791324239753214298024662204685120789813149576119882689560304,3451274720703361427315379540638175247371070215798986616473052756852468,421299992195915426695535873532784351247005179301260643038997528311,797442096651582245251974260604686967209941261451416925624368315574384887066511251788456839137736780234491,3451282953046962103264837132931300871449424105910067673789697875001084,231611125979646208388960854601239963597860245074952770874218126467711385222912,2727366894744620979725089650663616010498287180860693970317962379163204894676238087,2179035628556161159317361573640,6277676489913379300383067848821700238221662626575207907081,421293964780601548860014238227551051766425883720011122787870850833,28272141500726418308321649773377841436192625309813624723705114599910162195,421296175129659847401905592336354514866892666320036342699180441366,28272640310755825508750850947550160029902140689677330494810964345681624861,51427534974989332715769424281991243998738398617645499106475810,3451202312877918546366982285611668113747347148059858726814736321789731,6277844108074752363631506366418108662585719148212967980836,6277772272346274275091270818901202526853242523387893661477,6277676489913379300390378927317031031428283586165343534886,6277856080696165378388212291004263110079494628129058864935,6277676489913379300386391243329676283809572151790362967848,6277784244967687289847976743487352139234035355145991372585,6277736354482035230821153045142753689710864028113600528170,6277676489913379300383067199735035417275717069276514631467,6277676489913379300383067199655807254761452731682970418988,51427436895274717298882489347781347885144638436987887236169518,51427829324890888566732886658578290101406816192604571235008303,421294567382368145981367571915829892086639630655684125496932843312,6277676489913379300383067199348793295513542031143093944114,6277676489913379300383067199418122767218659736495599140660,28272909865788852138956379493884359582506250859127683347020709224462434101,421295371660583841110409254950131683618202755515175269891220717368,28272640320630259438397288900207395866419564461273157840371364461045628744,231605383173950818781770954948992978740865687508796149453909582131522645311307,1241499629959584384347694349070351055601488,189495695846289799215040951056633488606252718162565183419248694867155892678838583171006300,28272909920091306048624151998283406484740000595092818071200395687435190117,421299991607437139003034551923179092821286452791664820120494292843,51426725805370403228770761583227839354202294672614474896392045,421291956108046225122169838005501401707684650749499088168889368436,231609469439191695901262290859664329305492010366933935714728863823423769689975,15542774161088553840314512694822096747641378990014654690900882413783023649038231945080,421294165647857081233843358694435619581011651122267702496855343072,3451189148037892859906564803311925381045092894472615506260775809597424,4697651873467730054822939997989212503339253365313333412941907366471862443270110390498003272737224601161482239]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 193037325638698464505483697335188294112168713533382441261540258855999776971113402416157110512677123788729711012843321407778455530990167280868484049490174466784294001518286005316534732597046312682962077301836165599754757423671078093984226664018619079671485533469675657747901927705142831742720333523219411507364569413435124170268116477877012194139291009931903420954571441228341059734577707062421704724031013567122134536931351563434729359758080052860506734547436127216921588376330354662393726586973259588418317791663998999233361216617243866294685784384286311787384517610838283065875492836850145352428135970953859175856185544954298917694614235793795707392755662863757443889931129280508085091644834228618231666748943890337660755503011989490202657664046054009641786835386973317974968283294648172852337310267716848956975848321763435878770949810626761594674688888025895845074038644165462298322739801089770720296196278782208889689539486828200420985676717725934385744801958794844141403839056154624041658131052322754745174839053927507277784811279180510753193637223465004979506292663717376138836315704851242346153095428894412001963610184747818577271336555200899905994096408054833576000057730098343515436562400766610106487625493014779779497277181438215388099905711526200729392940354726252147694230677709112214035595566737763936469747838507875240132331890093159042405704967164352291996580027711130269488109541579400429709392406541123543341949897215145689089898065249437104141050630531104546967482018318932131678744447393204848461770112489576589454092532210936758342560953989270398813225231253353043703273705615817391310689840712578297708827588938119878258435839027791778272005684554268671319897788755074259393045753613621664167040158317067856174987822214976070517439858419089314079872659188302326274500659802055983150324067650212040751025224154939822799411184589450001976262624144608395617623917585594464707989961673617511041203888212685799546049729586473860493785970410445942219118656658994127728837884160782838388521766763758627572020847717951140077467076288472011764630829149461022879765843373865128933448419997625831969525800437077816791166327289009601563705990494810183527267099137083781052538878121017607339014260178516672763893073342503140944153221123334273691868544998078935729100368905112641294761857026527512936338030937574629561365132812738822646010158371990503692304024523028292801914195084149695670137839258477831701605015848185120143915830938529313925277585252861539242884048786415211102949658589247049316321438191522973653781853761235611677471480199574182308891541568468294404154113319137740464155029888668274903152851479357918577510399755074249514637792703469724505781261846149517681865147309010084564887447398771297129079512646606872890696396852515583367320268300556971656226728304845482353643119050473827964283590059567743849184265226109418949025081673447893420426538973396488045011033294374832481817538334171010163077315232336674152676654492783564555322456436608243327220041080350984611253115497397387995490218226591588905352464730074896836702049766624671248372645988580050680508096706461327159793571281092462916898395859090669676)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93544669299027015274510788907836867015496449671668]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 501 s24 16384 (Replay.Compact.unpack 501 16384 6470173005253474910229460688150526641638835929881917969018268698955645233442229867463392558868811873406877684500337717556389488408010089418517760634535808283583416909310194152305369350981600928344625531492769857814609751069576219221892236873209374041347050088619809998972795304077131046351995421075402102661835864853893103497644870761652582351035361260191893143649474564117504940334173362334927352440771616393644893514677360879312508607234540050327668136734112042556163726970440621721841362365108124911533382045916581142949329017349131852546732822372621777819622939350154262876319128583822163988155601191635263187443774885052900335832861224067665776114123700444031205436408289677064181799631630220796858205302865227475849721542703887597273831542832958364914733277947882113227691835590089641581497012893291874173303038151618664498197939488429216225855162345364039239400523558839058122807247961068487524683328513437037430657855559077726915950444127537972611172589304475861989709576499995752926244929187592437578198785817193963945186365020592948205944887932112451394565823193745838343004239897065997041648046410194333625277820185211515319963965146681996317404335793153262292363142679781949603494537154481241894503747817939753465856707165234381863676132305174182315779098471956531131020178507037543743527322220591210889759683222355189861313048676789839944250208358188753697860821695477025141135621089805493904111881513486208809544048310803804494697256064985559970581614448999639023101908661209099697091226969184284120396625470000984011470793627354388880016462008288753340703375767501455233048323034863551315722582655758692724667132153300177646804426836423782561718110840060615997291657995272346250860123828113437755944671305323554807494298050376032882716705190867314628267248251700219354240240014394241452290152631011730244547015118303142163878810702872188675841945465499177368995095299432479225761311855546759284598446008444697876790819558443112244412457856488246048018514166202790454455147582299903556571291356260002594500685592526902943382047121567311668126759015049280534752703963258508734455186556849691933555064659640491795603480072333870477484706338721791089576751098395838952519419170745984339159392761840540494040398791286124339837628948356817384218197148058149136568442670488858311834570096133646885478258840243546192900048129413963371536947257769311096369993502368887377035773086523945539727638484347840677534494357872926885769640425273185479273705525161407102182877859340691475695548714172937556358707583565747600624755658246419617955918390871033175489196418221333080721400443922809381516991606761497273386337808465534470035788080160867597558687729252788078889220105016011974482566879181985)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180735979283409343892269304981372574629888 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16884
  rw [show get s25 16884 = 115792089237316195430350746029950126180735979283409343892269304981372574629888 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have bit10 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180735979283409343892269304981372574629888 : Nat).testBit i → i=40 ∨ i=44 ∨ i=57 ∨ i=59 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180735979283409343892269304981372574629888 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180735979283409343892269304981372574629888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180735979283409343892269304981372574629888 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=57 ∨ i.val=59 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
