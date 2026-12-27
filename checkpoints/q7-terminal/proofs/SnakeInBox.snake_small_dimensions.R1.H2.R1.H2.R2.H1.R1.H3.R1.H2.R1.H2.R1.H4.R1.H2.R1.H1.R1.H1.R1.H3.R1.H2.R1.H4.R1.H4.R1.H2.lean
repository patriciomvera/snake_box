import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 37935634227203))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 22541666164741))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 1138699)))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 6346382602072256233604)))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 25840603766799)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 98416291111043))) (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 48930482233367) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954912905) (leaf 101715631349909))) (.fork (.fork (leaf 119307817394325) (leaf 119309428007061)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))))) (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043618172539944263818) (leaf 51129505521691)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165847) (.fork (leaf 17044242358287) (leaf 52228882915351)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 35736342749213) (leaf 53328528793629)))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)) (.fork (leaf 21442960056323) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 56628540203047) (leaf 8486322021408760414342)))) (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 57727112241189) (leaf 57727649128487))) (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318121808009) (leaf 128105521225897)) (.fork (leaf 8560118009301034123400) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 129204227498147) (leaf 129205167055019)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))))) (.fork (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 59926672416811) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 130304007577771) (leaf 130303739125925))) (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577741) (leaf 8707709976289488486564))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (leaf 61026049810471)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 105015240155307) (leaf 105015240155303)) (.fork (leaf 8781442908838841073806) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526761) (leaf 97318524526737)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 7084346957107568115856)) (.fork (leaf 8855301943827497287824) (leaf 63225878470707)))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 103916265447603) (leaf 103915996995749))))) (.fork (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 101716973658265) (leaf 136901614280857))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150449853405433495704) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 105016045559979)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224218816401005428890)) (.fork (leaf 1548349) (leaf 35738222026797))) (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064438813) (leaf 68723570860077))))) (.fork (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705567) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 140200551866543)) (.fork (leaf 140200551768223) (leaf 7084410014100092207262))) (.fork (.fork (leaf 9371810785588751548574) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55530505150469) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933703852103) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 5302231115)) (.fork (leaf 7181295691) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 121509793849541))))) (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 118211661586583) (leaf 135804653068487)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 123709890978005) (leaf 139103322218715)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364418591))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 123710025212065))) (.fork (.fork (leaf 123710025179345) (leaf 123710025113761)) (.fork (leaf 123709890961617) (leaf 123709890961569))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 128108608643271)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 132506789159081))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 1925227) (leaf 59930564976683))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574767)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))))) (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 2039929)) (.fork (leaf 70926621139033) (leaf 70926621024345))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187))))) (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926889394241))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3293449))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3391779)) (.fork (leaf 3375401) (.fork (leaf 3424553) (leaf 3457321)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3506491))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3457357))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (leaf 3539291)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3277149)) (.fork (leaf 3318163) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3342701))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 9664782352) (leaf 10201653272))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12214255623)))) (.fork (.fork (.fork (leaf 12214919222) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1695755) (leaf 1138767))))) (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 94567664025616)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 125353990062096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 11543371820))))) (.fork (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 12214460470) (leaf 13893025846)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 10, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 38] (by decide))⟩,⟨(m.upC 36 0 [38, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 63, 43] (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 53 5 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,151742536912907,433244361363468,327692318838797,433245435105294,433247582588943,433251877556240,393665164447763,464033908625428,464034445496341,85771840229398,94568470122519,367281180872728,376077273894937,376077810765850,393671070552091,55572729885,57720213534,53959954463,57720410144,62015377441,62015639586,57718050851,178140481753125,195734815412262,230921334984743,230917037920296,459649822396457,477242008440874,442056560644140,477244156055597,512428528144430,459649820430383,512430675628080,512426378563633,21208928306,28725186611,398961164933269543421546549,55572860982,58794086455,63089053752,55033827385,63089119290,63089512507,63086891068,34536232497912903700542,178141555494975,239718501879872,204529832726593,459650896138306,521224621297731,486039175204932,521223547293765,521227842523206,486039173369927,21745864777,25503961163,29798928461,21206896719,56109797457,59867893843,64162861141,55570829399,208931102888024,195736424386649,477245766996058,490440443531355,543217001664604,472846644777053,543218612277342,543216462696543,208932176760928,204533591281761,490441517404258,486042931925091,490440980271204,244119770468453,230925091967078,244119231500391,512434434576488,525629111111785,512434432610411,525628572143724,543220758188141,239722258862190,244120305373295,525630184984688,521231599505521,525629647851634,516831405510771,31947657332,33021399157,31409672310,31408623735,33021464696,31947067513,31946543226,31945494651,33020809340,33020285053,33019236478,26576785535,22281818240,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113223659667,274909317206164,274909316681877,257312835670166,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,266113759547556,279307899080869,261711418069158,261707123101863,560817778692264,547623101763753,547623101239466,560817241297067,560817240772780,279309511921837,274910926442670,279308974526639,279308972953776,270508584964273,270504289996978,560818852565171,556420268658868,556420268134581,556420267086006,560818315169975,560818314645688,560818313597113,552017925607610,4107749085576597692,30507002302834934255472677865918653,379611858025047785011482815,25962752060549764190518612958613697,25962752060549764298613802255945923,25962752060549764190503218990452933,3723878398533908715133967536327,35421856170492501987529,35421892403824187412684,374793864665728548109258960,295012731564574974149791954,2525699939344351588941450088660,25962752021863400147132925538177237,25962752021863252519119547878772950,25962752079892577304352679485509848,394127675786517427570020571,295005647204103767823323358,218841991844292096164040931,25962752021863695240977312612389092,311907879299243541086212326,23909610725211147210983,2416152809,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,3490025717,7248122103,11543089401,37853958395,38390829309,41612054783,45907022081,129757137703170,120959969890563,129756063437060,129756062912773,411265941475590,398071264547079,398071264022792,391706724319651455163306249,31289353326164871090442,33650536567599693697291,394124871286943072905269516,33945864629959086248205,191337842970894,200133935993103,472847183614224,481643276636433,468448598135058,481643813507347,472846644646164,481642737668373,226526510551318,222127925072151,508035851194648,516831944216857,503637265715482,516832481087771,25962752060549764190503219527389469,25962752060549764262585005237047583,111413072160,2525699946428766109927489311010,110874169635,86178107684,26714110299565811962150,37635807919851809476935,763345969816034519142784738250745407939199055402570062,379619974628471217820340560,305892768649057683332469077,257527913381994995692802426,1328614574915491289172224089132743803474306,3179184782133857213496648733063,51428221664705457773157738516771031199084985138145350313218548,1747775316915525152922874503732989158298107,302263925118842116449866237,162184396411418267569690919816792248831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2278098938414140180413533245773596645450446348355233331654253409878035448511768430681711404866016935045580221044191177259516881696539602870327687619411902411284027081204004230559898662175275753432667178765361055390513710289401510641546970181346531283304751525323462688129544964951815755406848021203947456968033650203156186558713037188090082267428764194659689616990983566219361664208946972552793979442632075292725640670394343809086586076842135685740931201071453259172077725948877426444730080376202843535322874335446910225211933596398254339366301922238544739005816251071775194467003306408800452589816074466490003124090755186134092358497645500312256660460582246145874726837708550294111243148743371113272143547942139239580432052132112950708108088591303338362107461250566739796583790240112348422206338132200900003541518829088566338627011302180077495942229262279703052300533040633016730068381316793135420683286191187406727906126399698337867616082960773113424677726973978434440076051183682871967129148053040097907861001845343238682595281352473605989141366625609851391753174499869314556637381960744662483351406956446148411765571647456408919300706760337601127498996562855770175657150448113207420254756928254744893610729404164565291170675522765924445177464382559676916165987611707647530299615457910942606805506014054134050383811576888422821584115482348395552926394674068393367915359369414691840498461005087414209177230804936139785803874912487105809413427433004399387144461703742895196895577961219687356856431202896789126460173192061772793309206943142742985840060534161583783021330358001234736943386839277673309217224984112252424016375883155545381048967901160806245967512107005146485359260067684477775443132961680192588160023613402652921675384922221801886262355480445281299849110215514156648801945656267584024382762598119206240922304074663450625106899959214290950762383888180148529493123252008499478047557935002485857491718345201240666053160034191814047927957553497145572538643518100889798058147627802648806205172709261223783985549356756353482716714809009435926157039554889949423827486100411039135696463636096509038909565430582147979424501373715948858815772438687272430534907303851510596756742402732397111149020540578046155764758719640706757095767719609862427877727861207919933895679267971194886141470822514706325946769473162056354621930468569388243971523798866665074495925462085242535055327558320203107162420612511769728027563363967830262604432740213660259487262931553326644202307304438309534927057237519686580726675195914590994377284324383208950682322174169810512546017460573510731986049288452044531504284617647602526411096527401216243184642670114193444364317857702438297459340217649372726748803476878296554847188640147137796789041812309625164521813895670689789864877570078713363134944071661891328770201111579990616300275006929915457734274639616641557415246324478579617518780452635339316236583265768862053387598715731107961853814286485226401745273871796839929444337637474985831403345573340091193714686523926921827113538110614105763256618920332775647070500919164224787426035332519829534781102180332332401565331031427094986760577773667043110766456645285641587026791972469833148207291800922364753557240229553984628740668640523938544361395867057737282939782918710268719795813583083964888384741322658799663043242506616408351229093602481290673399354175326984975511816226690535503438087315347450293346013943693171764020707306763166368834660211691924377460821714874438999340935942310235166686552952123452781672064039348135109423169109343333554204815201554556562854097951408156574660153010658190218008528753235795920341313319784656200614957319589099102106784435361568462356128057184915046473697587283658655423813621637260391072129444726534632261898063619488917893420730397580026241234961703702585495964796552229663598884947144526257612068243900418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [6277859087371523792868762690622269065412648914791812731587,111947911877,110876398278,20203726429766389912307142815322828,295012141304800008190694093,29856974723800339790458176694391502,461828554846805744978694864,473913975381508598435877585,2476177510334555939557612819154,2416735833905857015481708614356,2535607095586705494856107430613,23041778044314926414897535674815192,273243506387217992029410009,116243075802,3733781910583041524623104545500,301056917940763964056212190,291385511383846930658562784,36750364204313750999778,20771653705709708026163038458680035,295010370147117758516138725,278084965896596592349352679,19797493857452180194914308276294377,31288614639056880046827,3268312835528038054057002472173,291386101679666085457367791,84567364337,116242748147,102286267124,113023685365,102284235510,110874039031,101210362616,309521760167592166357209849,2476152119350389037211321176826,308311653576219430940381948,102284432125,3773395991840173693419877044990,696981374102783336584288512231770890441471,113021522688,696979375635865440794415236090395668845315,478750269027835068952154884,3723878398533872666537954611973,3819501137640592135,3070237586602510439716137669384,101211738890,37783490022612003590925,113022505742,27747218134252147839760,37783417958417406104338,3783299521305122794240196154131,67797605706495997883648211980384342808,3070244840157428127491185906457,302266286590364541470970651,309522645683402684265075484,302266581756288517379789597,105505788702,170161387157184808187556202357419348774,3763492480381354750471275680551,111948763944,301056475002715806500066090,37783526058004213338924,111950074671,25151356591633120091278263918105393,3783299521305122734857978090290,2535602259293131203978389132083,284130628156466261864092468,25151445801896717317554086385226549,114095002423,3080149578991026791500423828282,295012731672674566863459131,3723878399419406515654096589628,46773449806549502104435078530350984275945695023937,309522645665377284733539138,2535609513438380752900200043332,2535592586705838537843216520005,2535592586705838537842948084551,3169281252668854067275066938184,1822452069906183584195434550091,114094805836,101209903949,696981374102783336584288512231770889917263,696981373615767788967665741560503438676816,302266581756288516842918737,37488324078818037896022,37192671561571062813528,555392668548685884668290331002590109766490,25962752060549764298607202233389924,75729922594317519256485578309858745209281148339661022053995376,23204007592449161808782309384983410,25475914766626949163754738743677812,25151356598886822673028004585444213,25151386309447765522154602164425590,23041728504950476403144989771961208,3109780340941191454815375233913,25962752079892577412450068074894203,86177977212,3080073407070967122474071757693,3773395991840173693417729037184,696981374102783336584288512231768742433665,70456386216624323759461067773664433029,30506011840789780536712606355067782,23041728506159402222755218484401031,111946929032,86177125257,115170382730,94768239499,3179184777706134175467579642764,20771653682736427095553918586753936,37783526090996810486673,461828554846790351815906195,3367340786149004507199608329108,30992789678531565930422283925427094,479948568225676996370371480,4288379048182891887777912722329,3733781910583041524623105069978,70452816175774495827795735522111001501,101210690462,479958604479581744309408672,400169500385016218778801057,70457359891139638563532955323616924580,110873777061,2535567194687464794942859154345,33060294644285462057898,115168023467,4139826251733796487500073276333,4612246824929924015,3733781910583005487027845075888,3080120554292272171703679980465,455783925748717205942375347,2416735828444972180940004955060,114097165237,115168154550,3119720129029576518541408605112,253228318989209752806616308309103350719,2535602259293131190784249074624,696978715322273227601225813210044405650369,691534197451419366315262964140858274223043,2535607095586705468456820970436,227305210955793596409877445,1393964742372168101180394822171437873501128,3723878398533908723922275439562,3723878398533908688737902826445,25151356598886822673028008880935886,25151356598887265412911171535934415,116242879440,309522350535497500080346065,3763492480676610742045980365778,3080101211478870072072065389523,3783299521305122741453168022486,25475914764209097614608468057953241,23041728506161468258095874416710618,30506011840789780536677421982454747,34156776173469107190387181735416796,85080734083956028483959120700346536926,3367345621852282965716307153887,295011403236850093464884192,25962752021863695313052498836362209,253892933046530587658666959617190630370,102821303267,696979375635865440794415236090395400508389,250273177998602546657006572,3763492480381408725488492254189,30507002302834934255441878655407086,1747775317240073441326516306448485392192508,25962752021863695313052498299491325,2069166696128345225447508863902661367043071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5527896025674815495855095929381138329288257471157418426933663764544501177395987176307133652233790211807067408813368770142831533037702491968874030518476724677713323612337811437764406558599083806307164609365587944645215819854054557416178599772129600681269503160212786290160453994058143832370395063800140766293645548794851281377330526567242952583499828025567524174445012945847908241063268425414922968244962254348589471943231052532506506144115829651969713465879109216841270967062807674950422519111232154170563434807766683802129613630612531672721738729892672742126619832865318558273891217799761295356701749321930864739396910060145425363613068314737250108939786478038548778445091655854780214057698923098661733371479083583762816117590579469597292961882829315144207442540270057592967592430118888695990083347422488070525613232061460094388466953597799164837705220738389436009942750634351597846586036270738054831195261269690576419131416258444328619484015304746706679099884185644536709794981352365630362720931545252328334163357421706340674745909738173981084722963613487744499008145180398801493428860296861346688124721530849390908222384658361914377556488308476529862325763040706541265361109020467021560766809335119907880776633481001116644705331534704384600732003251895309887797453518644953514693999779315412275812033481058067330983571190164994439175786037779299093548860002894887486062681907100921092541101105676763431142247521308874790977558505758584076417120370244548417255727452997313023133877350876563817046207481964293093197657777185704839990840714452201764852462810411737349883411607384527286784361626942945006773139070825223559303906195336360831194749454744690522407761012003278763101527704774740040890108927583055982679594105717187309144869060580310701305248786889217759075031843494522030019178631412551219795054642227798393081534596818475494133876723938255073820374124817081766507307173039856257482617657339974625038717349924609925063177807134737945630345124085592633101777033398106309102876480986137153442886627492927079043071240102038329275564242954729397525467770676330019622049271134142491346142194145335414476933935966963355001910368601164498255731125195440985625884970084963541108121804294986440165199111556356324550143087422168149515008322123268169140959397342734435759678426474786885672859854642773151459345504558134506209940809718750812272554103001748235088958427527718407477316225165922082060124867558624667393889233425496433542313024293408749230503378273904751772803757311978503546725566983671044458219793523939446953956767265065256185391251527712647179099200020189669980655349809084905422578301836216231068880081650717658551298263239942864148001777049580135962781062924929549161389609577305212418740630014812571087897336551091261099173046498454568703789273816440363192233411908218077305810602076698809517546434453863647995999664441633807338381364936723981368335082563233292998711742095158809247652855607866555991538941489637759667346034381015862566656334242986451711041271648389375950969324021099315162220437080782753948477529563443983518328927455481501105669242132391413744273236906696449295942153701613517525731378929127977682647337019733497369847232402566584283501308728157763240468431464215702826848001326053088754494036620034885545975261638162991238574304653849722041831447498578296838047281366794031390204679952945472488057994161442358839775280401907462782356961409309806431656)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [213351479155282403686396023352931914757,3109780340941191465814249509894,22717170333585490824875045145940999,3763492480381300654491941311497,30506011840789780536712618435154954,111947453451,162184964378319173067663356096038966284,113021064205,374776154674522877107835920,3070166259093691429063660082193,3109852885197285618142229107737,25151356598886822673028004585444390,1393964074431270584556368439699819897721896,642522233876553221188050605144374569473067,93545338326824830445728774286683945495190850933804,3723878398533818651929728488516,114094019673,113020539994,110873252955,25962752060549764298607203038303324,2505867511273465499942878843998,3793203032468739777818263033032,6277847106710736735532167674204812658242255284959513056546,51427093616271370864260324224189326563852564974821041199027507,2416709232076886589510595155261,2416716485041508486718147040574,249922448552422044946299815446302037314,3070233959825105641224507954499,20122260008790461174800590100403530,766338394284545267025132741172007532792164430738527567,20771653660964250871627056812037459,24015571418791378817272311907095893,3723878399419406482655862363529,25151356598887265412911167240443367,1687938129792211113576514060712969029588457,51427093616271370864243981363141059074292381119595196692993535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3969748899323193121852869052835399777765247550862421671281197753396275670855309716778863636128420308342672427816328308120228852208578326977086425906184994617798783052267605671925908306237387838467322964321013080726167613707391101659003995579135260564210244038122209857157535253031899319653976311093966588691227027926657215306803231179351123203304110721755647659160914437418213824580211992429448478999638806136087404108680458608883105249311079301660694479847689573047668160905617664280218951968685434226230427729228371314213662274010872295617105279717046314209015369824996109832934095582586237166769859192618022526017201099378606158439957049718182871581412932054643454634299300013407866772719936529236880795944047594914259302663188198825636468305297912733343245646769608393385336736480609315051770876508091119407295029661131173100791235552727734592925888694106179854768890354766201106452173717180508466924660576289613765174537802792846932294950433476427462391328038535254926540463646116296449466796765345564249607970125075350429592739153051477006116272903725862973181576735347333120957615810643155021307126273759863436834996774986809337072407505320624338737411341504904540024119858845618971915603747573293875029243956939949144721213927579975933280621943807923945607770496811699915783848601147141778987158247860447002931847067379766917610031570668844754887707562008718300344017275246622903015231920911336387348175429042167423445356586311886020207085839775985837018378307208315714249630464227190210183012685548335550185366662041441376123340101939142243399804927094864971844113878213995015612393090447773274611450456789673179790225603709690624712650140810869229065276316440191278512534308731277764238304383197354242762522616758001665570997814020690664743472505586867480625184520065488508735673438020763020475564596901865865569871330104146693583799378406285375631080756620741612733613605360747422329772398211598772715114342692979118007236670588855541377325959570933889201333898329490057848312491678537095185288589341954485468375221530958430349883413131422077715647382530832882146408228486467739360409466974642619935390088704537471670060672496600180300417377553019070401495905507655046574686261913145844735735880699436145724561306688297412865136731298269935923380057861313745878261508873428673739864905907754678919377893908935431736310410815713013818172382682370307666343228348306811420076647294262488838674100663478582258568868195089949485360047884912280388319170187428459327000322822926922723875844188714639687201141912445660753687553808430507983274230461629557052259237644228336666447101908845031423608551437258657690398602440068768116498982688300661423104469858408718467492390036018326472111258320497153046031730357830294917686173218916922563952777680173049897263251150097379419443241230244816716610052055161420791311480586202534287800968484433085251237736405890230118809581030976364119874176648228752247005521523509228)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3179184781248341435964895008258,4080405121582948001594859329033,3733781910583041515824864040458,388074338762350189234427435,116241765932,295005647150034184015812192,766323411707153482201214653952680877543687197526234803,3451289533056641495266260921031737671879483671441073962670878354216630,34831632655246777521848,111949289145,2416744296976998214634350712506,3070237586159788581942008256188,3070233959382329738058779629245,273243506351186963774805694,3624823851101936661010415195839,696981374102783355927101626065837685216961,83086648750900355681845256572353124035,374784271350003903954097861,3723878399124258614864468776655,3783299521305122770042350180048,70456386216624325530816945786311743188,9317956058027188911068416241286539404453251273538647955160,32470161148251430590170,99063207643,3179184780067605682467221542620,454574999821002989960435424,379620269776376397172643554,3783299521304906568672933287651,10304662526724177974439851060401892,84415795418924466409405199440967669477,304674690433802035743037158,116241962727,3733767409819642805337719969514,249915471938316952503988801162756527852,4576057476125529839,295011108088938300936132336,25151445730569651220407797322389233,30507002266568192810809319411685107,33649779844097590302453,35420667275173707650807,26861378024972473800441,26043812332008439020808281221011194,696981374021574437365432458743059357406975,23909718829193849739009,696981373615926245292694270235690526578434,37487062721259958671108,383168100815253521239532163320635263188547134939371269,220050178208687569570338566,33059484033738884519688,32321614270791040505619,3783299521305050712447506159380,25962752021863695295038104890939157,696981373615698460698393135481845781010199,680645826567375713745676341840716476749592,3724005336778040008708384888601,25962752079892577412450068075026202,3109852876342722328979213031196,37191554706249824999198,37486702611429177890592,470287197922664710911760162,459410703171527897864083236,295012731564574974148908840,25962752021863695313052498836494121,25962752021863695295038104085501738,22717170333583424789525594193958699,85080896402675740690495679971961870125,680637185043761743939122031412482794526510,30506011840789780536690616122513202,1125473186451626877995780006771354576774523099680020285,26043881718313825678707287722989377,25962752094399687247816819125557059,374785156793719442012575557,3451282950234845045738065529338686162080875863472215709364938326579014,468280382616925646485327670351186534471496,421299188677877386596838909069320008446443072418417427460100364106,421300393881410580839545565540889264318394964070662764554726840139,421295371390864625917745179696143467849898833235612936814174574412,3451268139488429498184654081355931332446271406494997813415854679693133,3451241811214865812642120588643734939637364633630039236395641416357710,3451269786801282547683767463986360768086333217671605746452895307306831,3451282950837741117332104703739821226890373079558530815091802096179024,28272909951363928014548271522427908660704062124057036905777672682233304913,3451241808402380914283558701789379207368645440426633575980958613411666,3451251683036883541187789970281594238157154342604437207146676595103571,28272963859735917684469796819241912649032295653694602459068091969892521816,3451269786800914682900888080319041013409017640464494337973112246540123,391706724409732243803739996,1687964714027935174759746394394301533067104,3451282950234845108597981746497091463152077706846502270256445683308386,3763492480381408751883483223908,85080409446555291025279223808734009189,188758245818256041771140290495912908647,32174472690159777060712,27451601799733551109993,34535655966782998517610,27451890065298370402155,34535655962384952006508,29517817253581004347245,25385530408289024743278,31584104822205691008879,33945288085635041662832,31436639013189729228657,360275537912893099765471090,442485446296811935570007923,442483380261475680100226932,319167042135229309839873909,28272909956299839011161557669352005883520819976758019016716155757572036471,308303831273901293110204280,3070244848864345375677988149113,30506011840789485046408510727559034,30911660032861337989466484223645563,35049271596843900279592537636476796,67796956609947007405797159546214553469,4278468278593876283036271449982,4209126711137056274081923864448,115168221057,4129886453165805148516367046531,105504937860,475112864947218479671547782,475123491568991181428037512,484794898125908214825686922,108725049227,109799905164,421296174957978442649712852368831476477376200619521764998842849165,421296174957978442649712852368830827440268883766068198686801696654,421296174957978442649712852368829691625331079272524457640729679759,421296174957978442649712852373483855592261820781366785498829199248,421296174957978442649712852368828717515065712394583961505370576785,421296174957978442649712852368830340662438396125978023952770832274,421296174957978442649712852368830502921715225339341415530781120403,421296174957978442649712852378800767575401484272982013739950577556,421296174957978442649712852368828717515065712394583961505370445717,421296174957978442649712852368828717653722250792456335806562211734,421296174957978442649712852368828717515065712394818170676763858839,3451258267264775272432857528012393723976434610181889493709163431106457,3451258265255955597537196558254538707235216471022479823849755673270170,3451291178561125229747943334052516440648262382790487763008653108352923,3451258266461306250303362390241412677805813694839530864648970241480605,3451268141497322732863353164483960637335455300732506937031828465162142,3451287887552010587335859024114151325784993140489543132457348400846751,3451258265255759402186447686692580405848423974579682704341769672103840,30255578934535570724769,34682797512225863112610,51426725787409643830695983877221389187878578252567940187461541,51426725787409643117061240513132003918409528117540193731254184,309522645737428285192542122,32470161148247404025772,28272923426401953587403190900651771030778433625451141989932565808102152112,9817716331555491812103613364082611,2505885652097600298778958632884,4169536812676645655879899420597,19797969280834683930549271726266295,35420883269812655396793,37487062721259959588795,3451189146832566700124077309016314676728118680550049995507783558928319,295012731618624756815861699,2416697142818690463010056738756,249913038346299138246847887131332581318,3723878398533530386369204688839,3179184781247963065413590030281,3070237586602510439716138194890,249922448552422044946299815446302201803,30587141450182345047163192283666380,285340734711818994744170445,3451222058932410220449399579824976408085319929327656876438259288152015,388084079742198385351595984,3819512132756707282,2416735833167861145145346496467,696978712644490027189555267240234031290327,26043881732822558899625518589286360,220051213280179667255105497,1742414542274605278140960888175974121740253,3763492480381300689674971224030,1897349295007214044812182776102929695683215991708102113760686276774333610365294559,85080734133505068915752721102109677538,231611126141432219679123811799480137070982499938048331095040096057368777758694,3451269787604751581785884014772098521236185967934384602410948183889896,295011698492852656843921386,302267467019820483630143468,302267467019816075650635758,696973397598874853089400212353379520747503,696978715322273227600782983254887592302577,35569592490168375711731,231610242623510393047752720234247169114546643021072246209270371807611193300981,25962752021863695295038099790010358,3451189146832566694137766602508936323765825605744154710968286843934714,231612340929682260262773036791236049932405515845829995099543545125725327497211,927923836876850922314713229154056315266149901283399678,577186692471604834356282015135821289691135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4067794758590252727438809479133699957894490450160004723852058361261599542746166844887367235903771249565602480065458454812899104241212938234839480488776034532099696597892631832100677242277950486128504313926956006914623713261129859593989728941551307924223110562392922022465214551381748198943662809443481938490711267300592596121314123439595946517205217835901529861032130187443940199067818029781876261644232122011967202669069100593840660669201180724754039003289774462188097485398198957086169065418160421771331929161059190339386705893699519170186491145935716559013244840345908748925182706518924269105530928621872551124903533895067181247916159424118880476282740135298668786349819829940475163053071087948168213409038224746565756980796479943371456017126844565079137691006709074587401051107372675381929622658889699215638249471489247548855309650271903913787754246228129188236596456729309751287369423117482387134126921680480291484438845942926614393105666620593669411161451319275123281344928863913852798920835852005127709879915407722024421817307959389698929258116779549935241122638606668779574148506380782343869480436055925986532332452127519408231643771181242803522147142134806588401121033694125196356854356429506706522940561032950351793513548062751288485371895141833793268892420116891676952975809999904901772332204908877402063406248487080148610048655868937369679290336735290065199674121394995912787996444502370721057206608341004519558873432061584723445210503698367244418552631476091196280472788010829031139939453525296046693931281950918970929876278316686076421175868704673695054208395654095614044494377935145225065443988423537158174594112735466605288649113948663567147241029367205688413634555492740341094833009365004414739614204409970012130583733964074027978618334755758531418091945370013612927910371958493042862589437630261847453777821675646659170508511185343958119280072433370136528666253287585939356411260017758475492676253794733724752221570453756893866083716564928346694112870399444125770094423260168587907261281522440393352395100735130905293636685768353223055777467621880114120904310470450768157810729859521637315478801655256006051155721709431244951980508159443780889148187955692569983946026708168758968772964616168858515600235855740747060338495361644953251392713916829331540791705631562022455332173451658006056502673409493850931988615436929047158242046932316204385920647036056778111132463063279891057447051989987931970638895871449256787200841490721585103717721654383528991663239608636257297761644746265746402881853707170140113543550314124407445636730658524118932707063734992653548216253139371269404316592884590333669205332537977139286778268595881654648035468962226132556402509170558163867200015534306249160448718925086293376801522038358197880715810049393621748513821946612086656595600100952110777487256158383939309882223299066435181965973042473833525474509352329150714732158800979426103714894977225427706545918859051862963816728973747104045177075646240206001865541713462044655533822973550952388632154163466548519267389868298845102194590542845973009151085650728573379792848086870660216722466742509963343076361651688820091956423807792488370557510592952594337995666761229930640625920357747505759260505245460167032983218926372317480527412243430255338126913245263816254092470996335859846436904631762288691211859801315711161128289214201353276052748621246045318459091125644724645151298326083296967960710338843222680205836861623522751917621840976271249463362658891521568077458335514474091926010894197186812304763190504653840663006363714946127272650176664909316616301114768870373358997096011122085378592866493)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3138925056327649805029766477880289047087209445185550489619,85080734133492973311192002537898940446,3723878398533314149815147075615,303476393019605481078003744,295012731564508993519982625,3179141250915274771736566568994,696981373615767788967370575634328238168099,411048357058066173695498277,696981374102783355927101626065837685741606,2535592586705838537851002165287,3723869935315049428410483611694,2047364697973484414159784232609026472024111,3763492480676610673863373527089,28883389355890008650011861386041395,25232525848965277569521101042522183,25151356591633120091309052928170056,3451241811214865821621586648404802469080804245838882109161690960402505,3723878398533656513547049146442,24339961177118137820708011818653772,2416745504574418062178744145997,2416730997464582686614689028174,3109856503120181183861853427791,29856974723800044570495395517995088,3451241811214939372428082151308936140294667848470852935873506229262417,45802932869425402488004245700378425024459790499410169001482322,37783490024808610928726,309522350535433726526888023,305890702469599640033040472,3109852882245806566348700850265,3451269785193854038998628533608520557457764589369508049414654564145242,1897366487313171053888685323852468696225688196959961380976239746872360577992136798,1897366486429720568136451175750108437734560611737288977927473392767178619965315169,307100218566825491315857507,3109858921414632362678089488484,304674986644565520563869797,19148892559436573398894741836929126,357857391305911442713319528,309522645611320897482627179,28272950386348419453837915676491520949042856055960087185392823084990240877,4107742508908419182,28272653800602990411974535816510861125499205993418471378988264192933271664,295011108088942715088803953,2535609509748491449034037270643,28272990841078162161047657942234971688910756543768293000940887997407991924,309522645611320900167080053,37045314008291889780855,295012731672674566862411896,29856974723800044570495395249559673,2535592584787124932802786138234,309520579431865057765005435,2416724951802412882353000192124,2337507670653596706381431478398,295010370201160965587343487,1897358344135595315921971209379285172383347530531117710001432325689032877787748480,2387033729982698209565729757313,28272802088538789489690562738177732544668887438470570349816716475937757314,34831632655242214119556,1897355631142237424306230205098075508577707171499896752977278955976598965778815111,25962752096817538851017280992876681,28272990836141246926188526748555913898980478355947644572450374291135830154,2535592586705766480249178593419,295010370201167567220512908,34978918342278345529486,3119763651097492908273138931855,309522645467170511610943633,2812770241374834219821772183698,696978715322273238481558189741706977777812,35569087794527936714902,5397134272916944778554550091983957481145276567,309522645683378491520424088,13203043050516456731780579735784010834057926811,3109856503562993133419739551900,27156489905753658497184,35420883505112438839460,290167581445112009000786085,25385314167316786223271,25714074064434744971474952225306577451899612429104711260412077,2535609509748473419229479868590,309522645683378489909811379,1897351107351103057571928772479820166636294853628828085016022538383559000348072116,276876482852898333780482229,309518217906306064357267639,2535609511667114973284484847802,62276107467147748232643990811998510291053158996045869745510593,28883300220580402643788181124978882,307089590593983891093854403,305895130084535885419649224,220049882736481432115583177,28272963881132700508156254659849535101338904337857775810450204562067200203,3723878398533602380191299311820,3892234614885201898028365322446,28272909951365735231321881054535681799034022037109788326110240647553128657,80427868191265314913304215336900892886,309521760167550372834744536,25962742176372263129399068762052826,3451251684643919665161395662710491264708054564914391800233289180944603,304676020545159103629891805,5709671416650001251754816520731342320740636895,4327282089772413536474130110647077138121460557721512021107897733945571,5709671416650001301324402345093825744422082790,374785156793719442013100265,3070240004454149668973682399466,3763492480381408725489834432749,309522350535433719547336943,3723877189608053051911195859185,85080895838114635599865756829499791603,33059303711606328695029,25962752096817538851017283140065526,80427462424200768616662332784906344696,658843159579349969531205120253056537893116,577178715886279451109385750502753301633278,3109856504005751019983640271103,3723874771756359709085888977154,443686401555536114834610436,309520579431865051323341061,20771713137714582828477245588117767,28558900518836120726619945607928072,309522350427382521722149129,23123214745057472890819718314334476,3763492480381156539303864473869,305885979526585640750291214,2535607095586705494856106383631,295005647150023188899535121,2416735833167915194939288623378,20528215254729396253992505972136211,305895130138592277502957844,2535609513438380717724418382101,2476167837747515529981718927638,24015403015424706445376282373134615,2535609512847994848568916416792,411063852395152285389953305,23041778062448813709110373809428762,3819512132757788955,170161711646017026962641094294803847453,302264220284781517201021214,28272963859738127861828729851103640322018335013463781958406073634259900704,25962128096456822802563102191655201,28272977366041141562129223734746011522816807236219538821262975856330840355,25962742176372263129407868882032933,2535573241236087292592080787750,2466271569364566459110237280552,212694653870081251430629978591428778281,5040545601560716992998840440027482803316922666,615300976753017211059428764651775691266347,84415795567531677508404396564602951981,85080490189924980418096507144166086958,13827159004460654736820486876101890863656540464,16950254236503935526301952709224730419492755761,3070166259093691409269766527282,295005647204103770776639795,295010370201167567222085940,74445774203715786664649797383481399606,960849642111876933478133627627552865785847847724456275,2505882017350193135371082406229,36749301299813494135127,257528356446190115056556376,357850307612056555664677210,272040779520321841877621084,3723878398533872664338930375006,37783490022612004641121,3367337155682124784364033808739,3451289534463104617817115845947140124032302301601376900868344285927808,15543233682906386037420707553569648053124148922136458563095773219709027538908996344195,28272977339711461437148627184611189276351948769847873273800593520381041029,25962752021863400147132925269547398,3070196483124643542324197759368,28272977296920909975592212721827435556164703137656353327898833424116259248,25962128094038823589387852846209457,1897367392932382647300104555878397261308790469544824805193381164100431815899912671,15543233682904066605766281190575995172849372543171033202911240839836152159222243432947,3723878398533818623342425709044,89162127075863597882697831419695154380703912827385,11419359161536702854261124634803448289585371647]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 55711973290309738881682630244612706404393159900284892284789486434692135194370899184172078776939081246442878828944882330912309679796555608502626548521518739295753913758161118510115623612763935663162541120788371342524966785727337956987967281163913471758523049717332974451411172973474889848484163838002956457995418375391603969120445083459018165730442129447535233586450584791678412738643188051392469515407737840088584045091433254252752752135088879104717309043014392120770132763075672767717106271878013022902687904671559854237432564076473794521252201536047111419931333689980459692166221139516305747724359460775236605912153181063468797267818778963447494205536426595216378615328830951483417827437481088441860806285262684157870819422307539615133760847851950208443096244042718823456436909346905266511793829227002071898915738492085895965759890667404206169607760042587594212004141670749198720762094941303676241109409968850470261189199652741105862492221875265064981983998075125111426806691758353608398955305657376489450019276438484462117165012910878734817863158015393088537634997171975693795297706814916877782189263432500185589478056061413172942069098603204132101432200282593382409899882353395760030347479019716570538833543127618149316037576132073763891983917422683353369071101269553316435202734493194295751957652690942573342242219349106495928692179344084941796417752093130869310851747511292661711983252308521215698393850843290335288219432434308901653082027582067707224203997317682817116384051266788168902475163826323210189829347052675276687812593404457543005176243053943985478646929598550080734331163306622275902795374158249131921013486866796460902388856972448537151995667004636326445621485688156252225206244216577436413429977094761142929323445766173423139181419207655617015915062711647743491514730921738904578376786594080583884412934352494740328540444931360078922844419192638348295849904486271449861409575466954215035215012894384366712688258814991342018516265460228287581064457642672434802405338123781502194323737220785468706104918952196282367932176473624671311499705456764745455028314809987106763318792126407286377461659470278117727474503544117715831899781313687420128803505459622604741062369535329766279178851869331911677432246394981679585360536484913436893409915344623425991263494474816106848045897420979871629635176148220437193547317139021176224187112036848131924191675454544975242869865273641709187767799213173159581508756465725150961830480273024525435179147112149366393345490394000062387605327685058715625163507019035377935983278062405018047160863813618598440636422899788696298135648329155978923572625887307331415763478191646853951334852522822394417054164528192496518419631790059159436619786158284302326459302207587849301515987925452734376780291958156490168263915902667915943276352193658674285945223597232889171705995140049609805512828615059076487696177423955185283461548618573934675221872487726946490688298804716307596033706224484892549140602309274289886996458120215948430089409270851711200237754184696680178632218923126980279925042225308818268997044036179251584912047619205524427418398218193729788712578718147254345063884041991840480608671934987583364283710469910111049908258306192108374460028861938894060236401908024550851864475270606992506946823905331006634672933825148057448377065380863242877528188964953213367374806144203567816372899985781804758941036539676209869880897407824810503827255661085440951810320872586448608611619158731885547537701573269320056497052399435792343813166644862140772)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24501794604991983818438259325311754,3179184781248305345582339824396,4169522301286625155102569798413,4549776740750834767195380836799654388824152851,34388009943404070902548,3723878398533602450560311925525,281709381649664939238497047,206050948077412309664923419522236619545,307104349142302925967629082,421300192131413668030384279931224684713172358591284247875652852732,3169263123504034417097611058174,2535602259293131190783443770367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 106593916062928011396622479515228639063378980018380139162707732593607326313540575945152462310043785479462898660324485407972917588174406624061372902791693362339808457627046946295601466057854767056592099455692289952009258091685923546948343245309808266774007363234846021254032937695258653862582410198990841942978720207606410907013851155364078080065751066629799499901839075288625189846661339881941359753595755791141678291661738858306140862709061246847822501740492590781885197749376273322671681379945012741753735782591393422216390950830483860181581503449025035663318960636664758562068762651535008200606210214380506662314537327837785974199544019930273939540742685989324881125128645302940794657939099634298077662511035150408673449297425210559250381680264607893742600540904707395244973462469445003123829648497845402827447481332153874449388360026098014478977816204829703176785421510001849955246714081808676882792290883826859760283515747877034387011075679676761364379104480058728707163685024746514532662762984134846047186373634671476728262653713359109512778653056220845970632950252054442920277585255151160805524802236283943563844748835272745048608929165291042952499069107260180364862138837673052270833621688738948572068521825613980348721677458532467615686432062709181148742509416210774077147919953403513228923570339030666521249764823680098772369476857469978798407342886151994906362981216413703761555773788208936565314731143797875141514070485872770939933778382345718482671120722098561097820290237709854108004658208762508353383217771534686091482724198703181998419845174347099210607652286959759781094759843817147085159923738748803391784371166846923917100957648416116696190810965632359637343315124594745569642304541019251172462171110257839790801019563834949206914076943749332259673720395204706731879103836987505609044174940452082277053543565617257561900290034332619137785750775492497443808050436065817717726199197534555467923650115655733499280053013387720238914967430932581581544838206562281909182456698081633666754525554495114133485794136260763065926573831777074607107549219583974382437431442999788018423464555299044178855618623982665616427003077509283796997463284819342425591684211967189785760272242612843461195737007989815560530238626973241464321911558297479866943080833803244529265636739844635834598310354546539486151900182469810568496468644120512565409273442522393617802812748011030876510730956145133301440262562612711710801368506458237270482271747586904306410371584505182434982112681605985765633563482358877827041603496515877991234768554832198431438595530645732281222588508523155969421319016172036028631292686995553665687099189766434556246909752412271263294541064979135350835404715898791714195844911534525744799635973942291714192019039705963458060154737886572826233624989938845350351287579174775589788991094619100935055057413521710169487023343910876666912971252187643381829305740836948)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [256314707251099346485910528,256319134469677043489348609,10304058361208794047365393947499526,3763492480380742148762907876359,22717170333585490806856248589949960,33797822254624552360974,276871759909884328860097551,25962752021863400093087526422354961,10323243193606833109676427832760061685030465207014581935123,3882326258719940343936451812373,35422018535405181606935,270824768637645866464058392,37488323869908681137177,3451291178561125229747943334052516440891651298034307808096020123786266,307089591747032948176329755,26861720371111921392668,3451269787604481784744998634998735064460980239028936592086071528823837,421287737650459797876467368619128815093963313369114763354937662496,3451292825472170253296601333232628018247192608754226697096532444748834,37783526058003408854051,37340443892473248226340,27451944108493899013158,3451289533659439436258389874402289207332320557593400775197313234541607,31436639006588096060458,37783489989615380241451,47815762257045511871532,305892030058630823977294893,276876482798848542256012335,379621155166037737070304304,421299991828116496522168721344095881276114291308192720853704547381,309522350535479910310222902,309522645611327484350405687,309522645521233511772429368,301055737187024657055358009,454574999820965605759786042,3109852876490368361153159928891,3525804362961725590651708677180,3525793483957514632296224037949,2990941722028486155076035451967,1267792054142494204109090364482,8600633083084024112648552952437827,23041778053986333224013949181926468,85080409565416877166995646704291880005,206050379892671439265848464571390041158,85080734083947566003203784101304638535,80427868191265308566993721445680716872,57163132643667681455728475384666266697,70456386216586847059251190246918003786,696981371668389068341547059906725385378898,696981374102783355927101626057038639701076,555392668548685893131951695983097139043413,383169562539996314090547665755661853008760671649864790,128617809089700860333219428829049656055407378111579,1137445807864647083870656279453923267145172274601892956,9244375313765968602896380110397918853172734368122965007453,2476152119350389041610709867614,231609469533551510039856620011756380817623677874343986277164477391831359724641,15543159560588317898536683192770537046871031306143112330917921453570231278433505025122,2228535088418015971499210841190,309522350283243140362935399,249913362567718171992340805548128902248,2535607095586705494857716997225,305886274782577214113619050,11330085366116236121824357768082277120808885362,37488107697126567353460,37488324114002409987193,37191734672094975073403,461847149182795861154798722,2416730997464690779602815687811,3451250039541023319183036138822044036601833875104230661193218560793732,3070244840157428127491186433157,35420847241015636302982,83086161893841705527436692252888702087,307092543171918399801236617,37340497948865331534986,309522350535468912777796748,10385851542738602978499239236574375,28272963879486592319207500599340701751082121836312312735423102171516673192,305894244640800547561446570,19797890041790804217986280237178029,374785747035486605189782705,10385851610443466391306522017340597,461828554846755158048349367,3080149569840360739476366957752,3451223704436967541659095756550885082243937974373022875376584978504890,28272963854800007129221209465092082143586180163888317469012421476690599100,37340209683300512242878,10142324031407546594694035724639425,1897354724970117651117073478216847297368496610878405639340099060423739400845696196,23041778062448813961316353404705989,309522645611292308568743110,309522350535486500937538760,379621450331966117467987145,2535609513880958484486842883274,309522645737445878182714572,305885389230764286928854222,25962752096817538851017276697386192,2387033729982698209564119112913,309522645737434879845342418,37488107697126568402132,307102579966246305322245334,16771401888260292465008200579203912894803909853,37487819466750415641823,30587141450182345047178586251828448,3179155757435102593695609920738,1897362867263798026359918959189158996897851909764304193520709820849757141737577699,307100806844889060970700004,308310915688318925056416998,291385954105731089848114409,309522645665377289028508906,2535609513438380717723344641259,2535607095586705494853691022572,28272909951363928235272526737414709601953251231762603561239936524392242414,85080734143406172115689785660422921457,28272963854801413396232225228634026521306695950954918750898462742142688500,25962752060549764262578407898848501,2258260159570221889776610581750,696982703574168036743981425095202143476986,309522350085040771729628412,3451289536471556451878794056827340664641215813884049137111645832518910,276871759909884336914472191,83492838656,2535607095586705494845100039425,309522645521213707139390838,309522350535468914121022847,3763492480380958365525756190084,309522350535444721643167109,309522350535468915193945478,309520579431803452097076615,421299188530733865777088718220911877543156254823572899771142020489,34156746455654461759541632499162506,691534194205847541662525761989232958840203,2535609513881156653861535980940,766317930629993126208598153028077169118589813386485144,28272963866321753029157813009999059014340078195997247623934175880489639322,85075865770817532749033080858889461148,2525699946428766116524559080862,25962752060549764298607201159257503,2416697142818690463012472659360,1350402613336522240233946066489203585818019,307093872184388361979370917,29856974723800339592247008747101607,658863766750985332600962139141530840898991,3109849250450797303408620379569,3723878398533872686337485446580,3070237586159788581946303749557,1897311298298370013863439736105855920194671525795650378842258470687558817766579638,309522645737417289002294711,3109815400085126236027799543224,3109815400085126236027799641529,10304058361208794047365393947598266,3119687488328099291270843735483,45749042318667342388669,231611678213728574711489165522687438533480260799641995293411967061420458024384,3525789855851890215112350801347,24015403058946036131662312263228868,1897311298298370013863439736180694304768052544306309013436296851079618391007501767,34683914569881133915592,100622078070474570892311026506368648877978927920099008916076981034606153159388426464657582538075872715,295010370147117773816503757,473917517606792294112370126,3109912114150695406356675861967,2535592586705838537842411216336,307088411101245885639859665,75533788104105689699129985723661763881770400655179954661432787,28272977366040538764188231605792640971281354092317002753820422920276450773,25962128094038823589385652212342230,3723878398533530359980925165015,3109849250008075445639591140824,2080014525801965701904715870424972638723547,9220510935831420734736509815807556008763894014707893935586,1109328481019049873395005070819,28272963864675645943629795808053339661650605393199140855259537256884379110,3783299521305104727055732284904,309522350283265124152548843,3451289533458474023185707689738316626234824456416434164690634186595835,10127670498094801809884034544121971887271793649789141229055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6654362755506993434415536090488612998402761059708022926991685622267632540819349545082323798182189750930867113966640739278801056876176058250921678451578933126082374024815450097355211022538862314407700597539362481085226691216428311891549934254076218109677825315959876677115725396795039840932784458795122925943786400191820874060858575831297750148987553754551251852071241434346117365179536082435715128457588011687576583351009128483137012082568159435365405348559696468005177744283933649139550805033836806027684556378780589476887090741781485497179878914556791956627895344790703736659490103737074741566158634930439541402612363493128238330109673493569565130642507292783928795249085075338606659788377152059089204841264930668831092362555057539176258683361934206365045577649241998726164947978841681995030826088992405338511620767077161361310581821709583986853392725298573039430764751384209131999488102214454503478975332229536622387902788440501942161380528325463342295761421159314741544816189862518757583011783423832851404325829233520103361451665211738631669207869939086611783455464019656299232935453124432109088704081105325970581770082140087560485029389064204480090957834874902461920637468497235363249209808283431375364363397385187699620616572077880899960932142224039425168526505003726837227190734632283671363876974320963304739982607069911058847370689725023213748286268720433122226948590860418910530396692494920338189452741559994725456257895166124291159337204003212950804223189003399839896687471611106910377529940051695006631990548051492324065414700459876574305661815701667624296856259159112675421274144772612454898508247746668605972688351262557314566325572380328763446222617813408888559360822747759174613429991203576136578457370406274634339437201723504975561919166511249645042397444442591599112033758731985094800626604048740525700264400849553418040477522306426524975045548444926559686533065547331421303365076922147482459717119664397484360257682100311521422204307552248527483697343333145319226809497745896686324482514845306092071991496905428595244517778634800814494525212048938737631590932536381138731932112752326770170024941859289513848230490668919119448144290916157645113948061371881405696218243325509188398612400354355932146995724331075762620627380249968110540157941574009110150079893950347253121224827728496510409991691283357729895157212475398329731518980693098768372639017059751698916426324449389434101816309696477383491928247182607624514831917612167790732659927995961894562842441608223546750125027775711538234756906547414651373026053614218165474649211201243602897150374824365546922676860167930857604151824405334407258048715678912870665588614127356105584461978193283284929030428638030041095430565370561017941595763331395820967747678853827992135429932868613333085876924818569117831684723868773192376333794172321506016724356739053491744903466740683164065832979716300851809942951735410051870443449935977822894093737173857854917582353838673182411970445513978124423884030847768234216020117305728917439097401692352744409347845382044115447989326588213481184950581456313942393556792065232799567438612679976844209742527593086510520688552355420845140765812243893826347519724762131975948117275205856811948912253816988594322423309671218022647309019272580064492509110263365612277534050507415001346041984324654872535632902511773672651680837711825679222553878233356427108750920725867349808243209838516976240135890181450823089933056651149605349325353179903969628861832907258942560635310673944828839057956471018165432321267429585979591983280506643365734165332893599523579241671641618575840878097938397352477933253778180262152113936644716598056525125020446661283390)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [78429725772089539681106878219762540061,1897311298298370013863439638089004510042616687519194745519182805787965745401044510,187506402900645224339732676850072326803575573634160148243325586536271406251543565514776095,5298050807832751179447751117980638911505523344018744532597572785806880,5338490727833477139139751640834414195035248064693739011753591719239202,5405890594501353738626419178551963271719340925750090442956350744862243,1263109528548132825992761473528566648363152316554797799807131282752633426836670722406498213413,5298050807832751179447751296691524740371733374163596261980168428363302,1897311298298370013863439736180691747050924340747574054420868094065477856591486503,231605383093062745832939361053002760374064982438422004373757668121759575055912,1434200653745361373477667885236556961747363067294476547534278135778594884264851156948012441129,1897311298298370013863439736216613996240966297576770718056449366214801324438134314,1897311298298370013863439638065057074651888075872392010308973823650685116060147243,15542774155660247153575883350496295086884459484207426054461507580188698747874465488428,209388625302675836594569495770541116254469500766992877404262150028665920528531244733472301,3179184781248035059235684654638,164844069010805937528557847453176012337,1350402613336522240233946066489203585359421,231605383093062745832939361053002448130963101862025962889369621846511742918207,56377825827973983313497,231610021201409172954801952318195542375060901393826151943048638947881837403740,9817805463238320359483404221980307,18904404193836782973749368221114083,1897311298298370013863439638089004509730373585637482603863328083767325754610884437,227304768017763045266857827,3109849250008075445639590813540,28558900526089675608296524681813862,696978715322273227601225777172449145659239,25962752096824622490822376517246825,85080895838113426231216180445368459154,37488107906035925950358,664292329748109851069134687919590429302679,3080108465919231488580385447832,411052931922660649335398297,664292329748109851069134687923989281120154,26043881727983313431868122499686304,20771693319791555742423152992591777,1715108210177338258720696478599544577171367,25962128096456822802567497016450985,25962752021863400147132920974188459,2535607091896906265157354626988,2535609509748563508813944889262,3070215825937757376390993780656,31879288760580645822386,309522350427382523064328116,274490611761449387114373297056504291255,5709518932262241315602464264299583217519501241,51428221664691937500360775523936386132991752392358081237786554,1897351107019590019073240698872466045007905074219372856604479083515074075400511419,308310915688428876219195324,30587141479201287606885084151324606,3451251684643919728021311879868896565779256408288678361124796537675711,10142403264402074446423825830944707,85080409060282938591216088701417201606,2052668318001184734998562443533142901825491,3451189146832566646233760498882163001552510453938867432480151810809818,2337507670653596743769121791963,31436566948994058133471,696981374102753636903678039636835883294689,29856974723800044570495393638948834,309521760167576760308506595,696981374102753636903678039636835883818980,824296063553327684749811929144695983558208350196217942321589222895672783844983311154383947269141908627432,22716853391917377047885653850890217,22717170333583424789534391629160426,3773396000105017661556276895723,696967412583883564673603673563082477543404,4040771704006748634177770758125,499305255254808662464241646,231610242596568548939920099504134054738146889621701495007927348294174687272946,5709682299700078673626401450973231254883770363,10385851615274890025139938101010428,5709671392055145262606748402170314427034279934,33650680517839549505535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4130996959884585186729101483544144021546974569048829835849386188430782611383203463178579310547534131119316893782303560864872257369033514759939391868701703208191285204703794888772340650126822745864633066768860456997704069998257424080654352432012052804288285223528609582397304234620083505034127919136810946849160514738729262815883409986666122446596449841102161549195261471144888410841541798992647649693963655097829743685229927702356634723760595165442809087620942120383023902302492510275914994990515535451003245808549654905719092841798787837765922243133258250695120752803810525859914647494214479071285657168372031296043048720339175576202309527033761484939289820999334477095703960830527221849837697437745661706829193197164280995040918459850586039390838905588539890986207421435266550085168995086771857752039379157949710680242844580791223642798015085019260161316993911414980129246050756816260949179007990150183067214625066152133890546343500210488462058428993042720231436067940076075871901331691962666022293271780011986631029635011999085661035924039192917832173348258914339586273721381463647117915361232748685981336116929302865013040902303538809840783119617889265045417413409775815338471367368825131492113303354853947020931004800400722788249940084908532630799204267223852979964936400955622389801310074544527510713367683926610310896057920566802517927467115108419212291422797873599496761171397793642042092689230409819477251527283654818404529934776568691748169461557087565838461237134800151500628076275959696927980318849090338166392811573236443050801711010821084823191948826894711773977484998620802561541161200693577755668038401263570951099079542345387812428158305526233524807530315372874799214265529183144417894836190826038576433337162003147306225430153935318331101429253902099167951903391072740750929596961371617963687296195771234379366563004640086679462528030652393763951175955893271867291148903133346102613648088267481668979531119160431647051007503615597685178970978061289073105586704000202791761929671187692707617889827505473286974898430567721628053944399603568476828303916893015305717602448156136837551206260498333555465117769938591666575248385286328118863554221728818347480226040042920531699930378669334981737172746354502808269606849397139037716435635437158840196603458553809137912351166195058638755726532907798485256163186524288259823285134550902100162474390571454938950130292151450758176024412271796533449265523065884797461837872481547819685224080913648471243078680941524646533259638656783911597721511272921933183831565542520963127708623077589345192493772887483823551363064177431381551921669075918724308567484709803703330772143125911421480233451575153293619369958741221617863503526224879766782814255115176901938772446327140108685666832303389574198200391005750374105541330876157582003310206417515960205191853747149777054664961700541462732182709634058105803348634544485136158391050006521612807114048605114583220679851903044093383144934663089428397429034368259684894456998547276265807889022902575935064052233072093310590050486437420085905409845626710430149094751999786254482082464414169925695225859867018931502817648916222398908866093578175631236107157794999244)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4107749086650343424,309521760167611957566513153,231610794790196185519324373873937067074222347057693557483932906258319811715074,231605383093062745832939417925877743077763523783952625375753039226156792029191,696981373615767788967370575634326090686473,5709682305686148389784761010693343476439621645,28272909954654937472508595780289249257382752120678004086757715326081605651,51428221571904121549496411053020843473500376040442235949326365,51428221679657714266629221406342118820006490513634830477860894,51428221643739850027584951288568360371171119022570632301682719,51428221661698782147107086347455239595588804768102731389771808,36749967916137334841377,27747164064665387048994,34831578539479455080483,272037974534283957713117220,3451282953047354520907290861500819043207055174787453866774627026378789,461828407164722774384025638,285340291827831633759871015,3169280050826692272139925954601,1257898205234768078945442570282,83086567492464192441262722798060347435,10385831759876785952599403114962988,80425190378338619327539685331330441261,85080733846238899648816541357413539886,231605383093062745832939337105567369645453335635548136416714203274230401998895,10142413171556249846133802480869424,33507134947786305012361049418702897,231605383093062745832939408946411683316695994340513013166910166475503632162866,22798626846204369433636498041348147,84416120086063570990229074940846415924,253908023169185266345754480522927448117,83086648671663730686843616574586757174,83086648671663730686843616574586232887,658865096222756314784053004264524372418617,37635591797640520966202,80427705902219889085887857352437047355,25557103904743619926763001089073213,10142353727457689917378763070283839,307093872292432967836311616,3763488853160777663870545043521,309519988901836724865343555,25962752096817538833002877651034180,249915472393944169250505953453433724998,170160981350517068493349113437782450251,2476177510334555939558418128975,309522645665335493895430224,19797979183146072394007623774642257,15542774155660247153569299725255406220321807715166697552423219601622497142917134753874,28640030157253531367405363609247827,309522350535431527503634516,85080409377227024261376313574648881237,309522350427358332196888663,1897367392932827565414776954170785899206696762473281715932735357458256564923048027,696982702600107256336792506625923709050973,25962128096456822802554303682224231,84415146025284373169870123248135413869,37340155626895004639343,80427868191265308566957683848541905010,303474179122051077823406195,421296777559745039771066180614585395511377430099104682287263817844,1897354726405950490716182252401223186872988101294972676995764869622355475498442869,307100955878227854523048055,276871759909884330202275960,295005647204103772118818937,290167877674017455007473787,37488107697127641096316,1897311298298370013863439343825914689902864601971869724559755698524133681698840702,3451250032509884680955770369862275197193762869987373292833977171615872,1897311298298370013863439343825914689902864601971869724559755698524133683577954433,24339961177118580614634365438304388,309522350157131355680284805,3451189146832566664204020371490255198223121842920410549415071464300678,309522350535479910310224007,2535607093520453959427827048585,4558181610442858635,37192959791947214528653,23041778053987071111786897221492880,100622078070474570892311026506368648877978927871044183273795954265804856056034777933017609296840695954,1897367392932719715753273545663580768115653153522091022284805833551323330562138259,275668145761639055732285588,14006555826428095419675884380261923514299490453,3723878398533872699523302989974,25152703707364066454586232329150616,231609469533551509236142395596721341026292508025457358812871225906911987540121,80426164161791442316270599013317648539,421299188530733865777088718220911877543156254823572899771142021278,24339961226686310160317237124538527,1350402616338358482909352967107745107058848,231610242556102296446437228083679555730830087412618826695920224140025675030690,25475944480814817207829395441787045,28272707720497128182252305749054032814078626066171680542871632222255751334,170160981320802880477821166983538057386,15543241076410000164550857326802994850575527493396627193137331113678328887763956310191,276877220794718876200476848,20284846164660682256897749648842929,425574947808184233476792499,114733454310287781233566183637665365503833002549429,20771713123205406723444114415198390,18499736590530773621099648954540216,379619974628471217819820217,388082455365773622042763450,213349856354515998466567698872810676417,39465183312875183045844360894782702778414931976386,323298781699073499511557004450059901160775124024991939,2047347418577496177410013833326671870894277,22828256794950614953317542251449288013882273217168728115553861296348148008070030762189,28272950374827477219145730773773154775706974793295932074478527193092628687,1290435815773734367023338369506706493284560,212694654236540526576022376203923923153,696978714916436845672630346131976739397842,29856974723799454148540266781778132,696973397761173752458366444040302439178453,3525801946881189971848659771606,25385314061759374729431,36454045257665012637912,3451256622161854346655429487166553409991526645530568642152777693176025,696978713942564244240671073714558177648858,8118407793754059271454825828033754873174401243,3109856503562993133414639050973,274495966981184685871136544758338822367,220049883060782391560118496,8844051708884802474111599167512805,5709671415984737790900041144030294450558181609,1897368297227200442696627464937137187738887370327142285807311817157443523703644395,28272963854800810794402768191063626994500770220429154073707920512609329400,1897368296233308528838785529066911689194230556273338217713434353142578810140401991,231612340848794190528504301947835516564117430965247190287633928437187117752730,4103816290599479792122311665905450514641461662,1897349297878785430023676470282162612616860147041350392402041503735618203550654881,1897366487975806124441217295058804081487804351260503667154943011346755643276960180,231612340848794190528087433228800685347890952093877646830735703300380384207345,69998431895735264673147659808852599924620964308358988240507299294616503260610442778367213909760483839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 121621497232484269521724960708553103496455783727355731332924337013992219038200648951002560214598483940013838380113102276774106420187076198905783969344815466846018169924096051784910239518236726929568372165303082591610191337178063853985657047854028839448188285319251667204110679299850876873555857802481957654024510037427382792987335002421636866966412978463855752802368399690142938119465571357366180940838301935546274419699424821068130987490021806280604251749974208553596974144630884149584755572675105200953342601828031912037022038488376553062214581016853249878015813814864264113710123826668658709314851660170171911905839252143571906349319556897266494124435003596136531308987755430428375664062865810548506892224092338445984487584830539321586099265965979822864502175297127582165410914657298909485522661770967702256067559669742704943463140567309177040220553483658660831274312624354526027041085337565849116003717695736213469297973682462138521546060791187212343436084758402635852316559146655267487079838111678729307533442874743576381632596306209975646335905851769771615889678099304677547998835831154465924794160546567365478890294227960044739733882720838052179945910737761022483088660825657826627738722968797370651264850178771989057537204000241589518497663140841717737979376284820836505801102742637536235378013285528748585071041213157475449343652396299542514074992106523474082394956115876047965713519648706079526737287636361672947752749956321653414770952992373163457859699309006926664935591112483502618169871359959269514184909813455997487831902795547252468820522156247394324945300503323266878479268653429734845375489041823809275056494666905944912575678333931609940398705586145869760223789552939211773607736736103301325220443783895606559761315258893283761879677839113233363325129295074720063681562543101422357301460690517392426302840770677406468667856594410253239590986899498242463112804008624867204548746549096763745932660678502439547354704213814916060047962732550692594351697753570357790474585371893906851282447036167804264468233456316629214247989091423168552119753925133424635934854437100167179451018402844273362283668340766167389539410710470741932829630152152499129834156393927794544381276476603791446926612742200249223062070340640624855784401220792888743411037125839656669106655176011640715089858280484491774159772001620354763154505195564840483924420797096073777661298570070420455939420901208838342541020519552617424842973095593315797935713179075586031827647824859544921711034378019439399282454586000896230509728167447000044168948204764667439793269167282280264668814613032849235155001296607696513244832844623845742889364708733418629540488617787164263205940286997301315032393692056761007397918669859888445816538446568240495230950405047398343868689118816968336443741122933816103542120689162839938858322961435349202662986514809291628367581901690637514393986780426700168034646402588883226929439731775958527230402200416523902235114659907132725388228763255226992965524422134849089743643583974783378541549898164021342312905756620005197993958910625071145615436718899220374741888870203337885068103726997986717810174935481816952758257612275882290655664086704121223106883156505680502443640338499637762990678913687787903909675585790041569456314341918829468886127115608423432974732831116865658188852836373388130679630049784444952289670111270171394093766151489693096476419058951812442223201969661941662288)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11419293828651806578140990650009784577357521568,80425920545087977712797815902124680124,3451292825471924943259660921884963530290993598169890512989483084719037,383169562539985425053913739992918777233044778777977802,2535573241236033225218302419915,231612340970099140989445610814496049662612015659668546300914326882736352961485,28272990822975000020567668951727875959468694638206391795729092889923199996,3451292822257239667164183872037055185320405274153295701676497893762047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 640107754758716269198436831423282573175351031604711855070446255003272383073386427346168160350403003392964232133546019820660074564281656533670417801837156642195605749846627840072654414953927744456526169910103407658849503834567643285451028501316994022434846694980201973491888402941212204036282303103494234650499258708984795209620642798829876217007146579802564876108704930026009261710018070325948479704947804330038771124015204031449760892765215299298002255785255364952229374159596974608420826813079657130080778984894989586877704345493029820456527506941902223005645511590109832229948949325117578552174985249869532678460448132105812366977834141725512935255269703757818148360219263268564785708021514462762260959531668311378882562812657993819293625397213806657133425854648074069634485639885614733809555521027275416662854830053992513822148543734729664486815506289670052595180791502017092633284145009618524610766851074191335650787098020277533406412712306059133454947337036637142673040877802660551304263973108817906221748100714659540471984131702499040226525243870731993972279296804519026652322132282755611790530184194765544189107881573782189343927972600541407886657243870366250609588887394760513284366245227623405746192819878497446596098207425894542975773269663377125240538668611713309150492912873630629350165154377938122135333577725797341169484131874004182957025144040470701864993763681175558798536683112721271324265506144979381600072241153422700092332525013082592545541204377533131990223447219438552621610931742395606678860996603167627711535599821125586389059497044887575601440509411882845634371176419074381239635157734836716708142377765846152762916524950618336454839771000772427033529967487821243078927505485868423474422816096302441149884319030720450505087136941462402804784324786805145285874080248096470413038868992384591855826913285123802112530493453408011686359019773445553703614137090958588546447545344009949976565532809621532321061576747155611903062315331934040800268518339383297718607957577974031579952606598501975465507932224856477589238774091537670685092446542089184505357614463922456458756702524013285349238267151915909549271530420000446509706840354087869908831125426120853384960862625138386307012168863637612061647206769467760734181651066661473365222125911163966672723488517368917539879093341862976926461425073961503226016700644069519311895691758026413745669593285518710719395911315878310865026367669485629622046871245526774791891291296783909616568446262582880960931620840430734362536275211277099390723393276386697832874593704957114740094472348871078918134800316706571515879543467864830876440611944114556703266314159122149542503153680403234305108400881296004748948343516144040858232221869500058662915872824151519093521838382016682108787346164811448146523034388574333151398632112782613889041503734880981827854557926919133)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421300393341948201558127914067023012978649234418108107971783206195,766335836433808616182557345210467535183934344572708171,309522350283232149005575501,3451243450491655396131601348534003150793637350704225374479211935212958,3451243450491655396131601348381532058153612343501023779105828395328987,25962752021863695313052498836497884,127330048787562557982161600815860230104671420604629883628531874823228990720845367668024831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 296725770671682212523423259619087112700448456907187304699800753765257683089191810443104292034052238213353069262008119076833075612988756237474265434359623169562283196730230526329805336754958876162347942622912996197049922880546946697499801722378720136497256770177592264003455038718023620900279799535116033702547075364136723858669686071224427406076213338919940842717731531281301046059115861169878171152528187516262871074040429947290501664742948388270351914282395366454656920553369720044447565332519178420752698648200563671331466875348215323807239207292544817556574939922519816769654055643918224868942708532459649148663354045326641929494968411426915165989970482529150090615500383529273339614960897039316669522994811717719389663939621818116850793316115310799527710425469793320127932412017852155957155117271576965707463047386594968281492688522544742471305120294985023212199415400369427658149966377715795112166162621701168744608186267888971735271449819749608592890094131986901942543851109042160883223697618350735259611809955111331975406346536998224560620490195286815348169545290811521541552092130747853066447813873974952892908461841340366649539006093760694769970191188585471885301545114810880035644507541886285538901142593969916644990768397717988998972583400287967726009779185487358327950665389455785253966325171803967118115289404130569161558088924440455328535077966879974520455474556375792666383822513020936826463766222563932748331069820641176394748387481051426266457646842779937295824472317309348676053870536065932965239082749341052085603664240538863610008274036494800895095334428491597793160833652184490930255378972591613637330855071196289139711864633279856590361963916206270270819837131485930924031294133696840534859475056135940086448216285782893052588212229626885982108340813212523397203004767014172190199566927016026024727230237368046987367425125746696457115482845467438638225970875982015613690967143177772826701784017464936094616706027191970154489817834264932717982768184198980392958805048775702665912269604552679952888117983008661797791145005916537872388890629676611723005185223927073950662963257535139415161965134416516295085894650301305844191372781625469733997766158852772043696401325595298704434975442417820910761792893357110793267600453071157013449403672977911723764969955106238966723259987295773954433429942268357083216645851388496488564258239309469124556845900114388003554033753321334172813901800262404051811434039905382783661325296156733874577530736924194721592092246979178476116933725807286849924461215848790850477306311052691702405298525767378064228361034769166784235566722919123300515318416637774141986305604944430183862712475225197265647001983460650533988822025384317089797884175962765167770019414208821876849073205414481681423355628732839418196769929534638253196780619816436463098187585170219095557137434938045)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [17039457217298220089941770164178667458045912713,309522645737428285191497366,6277676487720903777036388034611666812670379441035980744397,383170293290765978880277637291796323153243277646571230,1897368297227267863955256345809148876284723612714585864710326364559717435005904607,5709518951538156872677786492638446969074656993,26043881735236867899202532417644260,500954137036049502311660617508715479312103,1267801728500530170732697528041,3070159005391055660314035693290,3723869934872201469844639753963,1897365576944492942434513044814669332092056368024159255336579884010777552273680109,159656301661697172379031282476199155631444660353802010897738288835574902550346013931153153,51428221643739850027584939987290304250483367774776523739801349,1897355631031715057115626875589155434324041883111676248152906438647055636453304125,3109858921119466405711731140414,766317930629993126208598153028077169118589813386356591,85080734083956028926662957472991422320,25962682755250377431154673724073841,46773449806549502104435078530350984275945426691954,85080409060284147959775593087632189309,51426725787409643027689464373701922884929857691425803726661579,2832502324618123503888059148238,421294165647839120473597784797186447128486854239736869081788098557,244588337016604173149998198977092429823]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1243421852691108754934387005231400856705184300896202181101185372283694475082855260357859437246182913879559861535502521566249832562841593211803628216318317419112495804141760733731875684451913782684358237367746718516185214732447493268194628607040827499787997595832823074657878436983674821235542938570901317594956416096237767719800321979069858983252503789680693656734390813706063543003979097336828984214017509688149875632473878082180192794593650121189034536093281058064076202518528451361205437908043609992785642206224720846708639689668474611979353591559569589754609733118810885613113864029175181599606957186386373100362362000543603218195252664908200294285067537929441747964773477633700222377725444024044966448354460398434743414010736427019643144653542371070294728557645092355465358642505960562907309245325098860619457377960432622002700229454158651374152747717206818070761334238884094442070065876262357323351674365590931195156219380174429692403784901284252774523103643712204947329709788111700945984271217185942923581919985923837504544710787250368232232736110403211831959496056435821698009348325272624710782180143417611990777313292387839026000729962907713906305541657956589740312413362298252495292309027440104398981685682397275828763414698630010750288003838729249124307597125660741505873356163370988135717787287547723451671664345844340207128062829571623956787594968890727338921066757271777661097108634455604864731589414708506315359000126455953139790582739768297806193044679046156461315466629566113445983909627797180163702632339848169707753689119147378849684118142847194257284085429914766843945724483683759512524004458144140558802034535028732612193559136007484696825802351326579534915108048829945140157136577971033301145949771275865891414235323335873742113626299392482313323286698331629037874162518193605643289567285404353249322366157110483201999717036510267766221085156007935950850472578577304893781673520419860378177027400951226013793777920615933412637382663908104776475991444241490969436035569249319928662301597232045943674193220258545474895081603322811109532524337808717585392136181893587540481630779430760193516521342183998906972038183011579979468021342253671483095069679013998527231531966196212941904856491793999809286521237699515195655666386665729405837325804636849631350955894054437158062620480975134127760272574130059218277122549052480176642384142957180982791400413649566618291609656665407659997431628057246798273473810690215614886399427412740918447819380829908556246508238823169281769790617475311688964733115920215159439834429165081334004144915309726543666524850518275424564285947457902931536505685846615244909984949720441106080031942568116728014831710583270745437752135364810299145318418741748946626642916308877161682933128756636154118090696216305686776100026938447570522730809498194293304464089619154370753793741864246524700608771168243801828004829106934180719758013)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309522645737428285188384880,51428221664691937500360764222658330012304001144563972675905761,766317930629993126208598291684615566990964114578123051,290177175950145438522714412,51427633054701755657094900911940940906047944929157265354565933,304677644146914148392282414,28272734626135515561709017518691093432980233445820190828600677573514406191,34535655960183509002544,421296776922161041333732269808511358290987371695189625962159319345,421297580391183170828869959114478713870240364285809794902664325426,421297580391183170828870029900521787402257801968699079541994203443,421297580391183170828870062567629011812350294452661392991742503220,421296776922161041333464579188391719819670842819233509047614220597,421297581494648806844787418215773493432574314089978535129063008566,421297581494738601505385028891067927828696402518706195624503454007,51428221532992005830970442280299229602949768465063837413845304,28272990745628853615389705107460353462976749451395603457261677614210132281,51428221571904121549496399751742787352812624792648127387445562,421299990798270513594231647450449799529050997131635181178638477627,421296375187649976586074181337194150507770598271350586817926572348,51428221679657714266629210105064062699318739265840721915980093,421290349169984005371693329094369858389845112905148019039888386366,421287737650459795683724230883558491104683826572303366425309784383,51428221661698782147107075046177183474901053520308622827891008,5284570834499175859550417610638594203749002530273998952132834000546113,5351970701167052459037085148356143280433095391330350383335593026169154,5244130914498449899858417088008064757738546813640188093411178585172291,3451269787604481784744998634906156992766608898677514486782818075453764,231605383093062745832939420920494598028677287688912848440047374763852277360965,231605383093062745832939420920494597968783603183342470155597573883122093041990,3451287879114703068692181904820271562382000688583358583149183202404679,231605383093062745832939420924879638213008581247164394294000166774267739810120,28272963785682588199260975188014151933869161104901811467437642208808708425,1897311298298370013864243573058629771348200620630789313288758249534753265121405258,11330085366112504108933632133831311620157253963,307085753671212168977492300,35422018535405177448781,3451250032510031809510814022790704777523407916821091377703748176357710,3451292824266819489780033632131760448857064312312231848112933082933583,28272802101705035757739395084638651620160623516628134148652667140037323088,231605383093062745832939420911359365258138613988726852886017879722602394691921,231605383093062745832939420920494910250006414099891236991735455454054979381586,421287737650459795682832092148701538275452936271834403378924792147,100622078070474570892311026506920896430445355248561760537303371935506931621702064349900384188127684948,1897311298298370013863439883363130164265796630003262274499470557032533704546625877,35418919665189675903318,231605383093062745832939373025624351794783276607894253486298303042496787261783,1897311298298370013863439907868091579629126918355309759817287549026183733266262360,12282968514462227892127810852828204208737662093633323153539545198462506842777682853151563634878809,3169277630613869799247730157915,25962128096456822802554303413791068,1742414545357511798563053706576430196238686,63079920175392105811146201822793716049802106059416079330716001,696969406425897053925368457537443566365028,17243083729801643874424087862794931944670790722159668356552993772368555537265419168104,188757272183365692984840652549662321058,421300191665526044141094305908800444861328076631728268521834981806,3109777922941762106782305298863,680645826161727554313344897034982282668466,2515795216154799009279487453622,421300191665505091687130920155712080079213341549391837304735050169,188759219126310872945767119712854616506,421300191665505091687130920153052001494875217669950307404071479744,3451291170123817711105727716434080534324355231711577011182382661675463,20528215254728510756178784722495947,15543233665716178480964707378894908894077420683669439681886577591236768245926740273612,15543233674762987713670704037235039290910062651184570796515637160611207172295681288654,231612229760250019163891010815707690511970095198773760752994297323139875383807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5890602607701608757348901718204510294280663892027222261416615376226594276664818156368244567359087967071111112829401016558557035608531113980335845695296464123715864344170734230389826226052019475268382576514387601162238846853244778938534287183976803404384646095670256202099960633444681875374062385843507289702801100482948532497019773042428602289147917637690701165136829715556093134283696532122886499175238599308779674668848396318603947931211948437948493688020755829791498639751952286959133937021038740887492112652695955700390381181197041074309226027424596406887966128978889196263774397074352769667284132747695181117931273656265344646063762001220562897190372381897089442291346534726912743328770564784566892319237117307142452966848229172958778787736587303832552698503414203311014674144320669839265059313812143498291905500970885347326845459146729029760936175590328068848402800908846045757102136858652560788977519877121670803295420895992715299724156792361242653489885064146857210534708560241345881661330226981598617509260935389281205899720812210220981981530692752262342541496066598784198763785659215180974451384244328510597816697998694207612275298266291054555582555663725937818393915017648309033121846020076134387447561333902590424173093009885897615387708866462564334210899248453698976200718376303228296208316664779829520614241207663056568713299991554671298585381249683840385300326155493072088875720628272054389345324359505429435603740117851165963492036491940574372330000406723290814667776238626821319896922180644030715952399637952730830103813193016349966458082296084770474800373109607384261882842208099780881120029739438524898082925031800940837518524320192461203350860698530656305913869435577793087958032390053458471081872792518161698610983004712609445210551716600267504738300524643704468825405123384339831963757380475521053220844209260016218474883094604767288446289860029415565904598156086972751924058144391327003273997830005013127643591702721374515399975210765384871145024119655754232103788351601053596675783473179848111509729159443700029421086279088483591878700994454303000469492684259562860620908450108658013839883933202592383815549603137206511945657147994941066666167756922870819052042707222112876727075242152967259234465615253665928674433976938143351217864166930129182341914073236528895419139364308537145895613618367635559092661803944640356290487355857597997665856503726522673248264488031242125407468471222440854852889095973350223697208227052013272838550934020892975525328236524551947075387047835600671255763092106146484327296315452333166298252810074169270444080550529952947264225045656944501856538937216190395135624742504614692662864273503350034568700796618241302411677702720703327878333537337826220855080418284005903165561265295826444591870342220626344951754196430165258904520110245443696154325910614896815094015190325747615639993599704239862830285133164556854200273834684896032121297545207934858409014991635726838181599333795915584495661013425726046832793300124059654348421230515217847640955929468122620266149829310906789281279033898084602209268454316246661004664477720934692199221)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272141490852385965955946936322154134409290342546506471996217428567566911,25962752094399687247816815367072358,51428246052918102012589241596479395010073488240185799777102452,231605383093062745832939420920494508765802809060859811161144570904053575232117,12683466083697398532576877422788929935310771294327826608002538660672196110795278223494854717844086,645089213195700178167775587236156518952899825181904415390526515831,659898754211591032547170309881831454047482019402273200234017237627,28272141490852385965934987905333802339575538215430942562078107410609875580,28272141490852385965934980597022728964229339292568412553746972326859254397,28272141490852385965934987905333742445891032645052658112277226680425556606,21371255125781318150127945620366289641668842245556064658248985812044646550604094548608,28272141490852385965934987905869096461548736779123623513611162732561607297,28272141490852385965934975481454755204188549183630013658710128284605229698,231605383093062745833037545539383517010278395586247236210981213074805469653635,25560134924643046459298034151677382350531907338213637026733762510169396418492607539844,51426725787409643027700353408307518553205905412323435212515974,231605383093062745833037545540845330858028119984444714136418225325507473222279,28272141490852385965934987905333851347547615614945902092297752910267853448,51426725787409643027689464372566048522376553290534295729777289,12282968514462227892127810852895617240044599029365449284338789189350579756750912589869114991749770,3451189146832566646232298283664541888620246346359450684374744008108685,231605383093062745832939438887100850130102127199097939483773260810855107177102,28272141490852385965934982058702772256720502382352746020167891320611941007,231605383093062745832939441878429147903946157025794632698275081230084427655824,1499385804988064928238258160745630396574421642289224017766056708739468590100595298858636847761,156175039006828665883943601801452240050707135378358043824299964452502374796074069814749842,28272141490852385965934980596710485862348762896526928165700697079027116693,2379064286674516981527675427141773038991280563862139375799403252888583230456474263,35421009621313155246745,28272963864676248741633647853223868639755508115548005435784338343231138459,165508683375167337294772764128053963423,51428246052918102012589223651495249117244572870164873669782176,3109777922941762106782305397409,33426054830600637518575690664913570,353932878367456156263132987565876517218981,2535607095586705468466754136743,2379064286674516981527675427141773041087566947406939311297197357053048424454073017,208713946784002256839533280177427557051,3109834742898240070094595468037,51428221532989448158367486593899269589032672584536986267593478,10385792149422749001145461331372812,51427216215914640135276405513065196498697277461253003164953424,274490611761449387114373332245171972948,17000250118273427740559155123951497715964170127556012082657874301516738334038432066389,6277736354481767594638232851101222903545294384181264952156,301050276248127121098681182,2971255582984216922732542438239,28272977366041141562051398041762633674288008910505262331879988364777008027,1043088755346280022032551819895665088884370556456493679401709040604003239782569131567280106435,173312846961839780664720787744270047870345527425449072094858860326932038102989185433084049178857277589956792889638959055930797024,573444107652847683331831804540322466202760939164165533890028753302610882496311563055199629548270664985599]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 90041225592673395526848972167341811782279139846144887152137793615988977748572504299477238923443723393255088823840265711808458408932527773943461341669844058912655351133083367200948576935139449508301557213312793113628656087163592403450980495275964053618838692228949481493108889322192274134319304738692624096883285835272777927283226629049565300966641678773517883682674992279634369867022013428195175195909927597921810199818074691980688001248283013912777712890001451880137919402563134521670752664324497174428105402415690057426560756147563575175280562047976812271646125687416975889776902303734318820518067475492378088169834718539511909491227869702984535634345980628978279559614813377451184389270839341596688224532389417352492649449693785456049716926051915755383561888621926832160335221822539083642092657762456923151336336981413373880404296358235362184619314675641058137523513243978370981219233612423501922951914419116533090592747226516521102723227312007372580329780629444250251118272443891088378703294070710163047655661030127673925176531820445600263530086612546814913998720957093430811636593134515715114423418322064373447665757852879530678952877920168309440959985868303581784147272301611038059371201355161496100376324548107192283770605008249320158857520959848214176712902927757102252537984539534672107458946330821262818216821433615512819986229919953451742785187209688220402763456457716486477646179562264854594966669563180615131335583521373350904856454471490057996662692919395382280782771050062066008665142911616597855085626035779628324277680107971233772965109287971053594950733998842035047532569339533288815577899305953959436691736666822140861399337834674018727211311288228390496829593133957170981068328484601985906666103867432460115802120191147011794254398834453606927777315575244537237358397382807747504122890058572391957722383055591674882682194706882775780929270297581253930614580297881579306751282858785132705279779377662927350814582902297883109688654713625436748621923975571470346794438237832368280491504215763134064717273334348863976257228685806883587526718179243171435039623870791273018668305083844209372986233902736688772456130269656379842874658511161400096481966603630926918946592920008633532350669790972661884290296177763414805882660276165349719469080240910434035368946408290754035281335342344620245850003408655588379968264877601532012188939891923584841388401914441359332135106270416975937224201939199508278197883179331917470495072252827404027815502342899758444037515769248870338587108330635847776396376305527640776472199770924105841476761441873041111239769474806749239610034704859830367573146036896019343515728182964626729146756164610775589055512015882850684939188659163983840018942661821659016058252555830429836792267406015003843887432462595177898307383370412296821205809058307313910079470599685595553317601150571194775075418200858159863776740839417801727313965508409016481297092666966413351814531101739469579976714388932238624078110371658615953561231872163672767087599420830943323832)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1377629194755591236724185251129220162792523,1499385804988064928238258160745630396574427630061655208041583150386152782122735331872655453328,421300193161361421894130810184146340491976699050337336268799520003,2967258610044179885421344265885304309313100850552676199691,309522350427393520863948044,231605383093062745833013025609633268967940315519543592241609749492202812124430,421300191665505091687130920155047466427951348610684114674031439120,3451189146832566646232298328211587106974142475276747292482386522156306,15543137330317208885504163939756368441894806787430319944611999642650789094565652376852,421299188138415007315421170481174389555569786963722118180098714902,2535592586705766480248910163223,2535609513438290645730796743962,421299188530832643557544920896332263966578342008577075467772669246,309522645665364093011078463,2535609513290716693142194072897,2535592584787070889605378649411,3451282953650176868076112366290413048491694212702608855566130659372514,309522645521207120807570915,28272963879486592956749590842376599789401261725240300904001209637733838332,1372170052618029312906954976799081322425855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 362763403683192363687860559093111871570016890853232031526138128389488366032879550124962613131871743431129402521703448472382847010442688284898135320331200715196716617408662555343839963539707253180092752655341908311060968216516693648067887649952918387183331638955273049482735977875023230814343899563905924860171232269495174725442773463253130879415233803430048535602163333321651477909823722059245515110981778600902007945557093999928464383282886836556276576458294987969831401013310025102311794773584070602064962511635418448870039742643782805481617286071572835694879978609270650996020273195808578556280643441421955998388748757138550326185788965404343427110638302102629028480643693967592754408872400416615282007998413480217380233007116247871728297294126894635574826372429910939697711695423557639321944281727521182047938421205591462333234739622164716497344975719718922040854656199948556208119781417588226785344457356790027799234861346835577529617742042662918440791688542470286438734844305395549184634848532610222186413983830331102854216612458114631217793358963038377299129322009333290218621531863481061024742941158945754738505862836535082797367139064548440743331691623252358597317998934502313187301213248996843740152418041141258268109166866139012269496741796974361025740962314554183315168616008670092327840975468858125886300571879185665881592927642897885495587997938682814803046219271384981391061756363897107082537765824688012439873599373424022416811515042495504531532231313688712345701618743238994507367330705178941282502755386023708079317426342308937386433699730252052005951109021281148613187959554953392390278632778132095589656229748339662269306283168971689838958268867680362852357635550845510974060245702076372624069234541098831496382915646240170768359813479093617336268807028653734956521835626867143357372406707795670743481738178725388588488635283053496466054724734892877368863575593016900552799668842272150175816525275675675167282475492871119031966389870562097127851462580685762220926760900806994282497850951845129391077283803157762162751910982445629915920347629906947010967628372874645784771519832406729734253356558013912465979862257891176531738546976136464183783710418657701861341296564232505541748805450556140437112997631459814513875211829184235506938286250493303219557843456180437961065902606193242266283883673243871249344862131763154833489842462370925932286739851598222867175592239137602425708525230154746628974549221615683534706689732692608284676913559586590881607540194419596965302111378630931033765317366930313850421594421484065803550919022091348134667249978067303827178949132229909938490013055799848101707797003370592538611701414173500857047553717455047451239275666461560855868827455249107506123668396202455432616195354596973046163779904198825672982785846055586848597345800518211861543804613565379136107445503988003388936959388854133350608191092714516405340265969331240656)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24339891873029890508270741239016968,3070215825937757376390993587762,15543241093599986824708530806962200052669705721257429007094104355309899902047006666294,85080734083975371739830841334800854583,421295371390864625917745179696144522535198223122474982071241453112,421295371390864625917745179696143386720260418628931241025169436217,421295371390864625917745179700797550687191160137773568883268955706,3451287886748443473519127056441478639480088069828899539240732840603196,3451251682433963015518168512070819251678333306108997312645260588625469,309522645737445873887751742,37783489987423336541759,309522645737445874961624640,302267762221753456221335105,276876482852898336198143554,379611415068972046080716355,309522350535453520957976132,2258268626773776076794390752837,3070233959382329738054484143687,9817617250411839580625432478527048,2505867515848834523959157993033,20203548137384151657264068176784971,164842852066229718428332432609404694093,3451189146832566646233760499023720466435039481754353054733675189415502,85079273245348761317871070309357366863,2535609513881102610678624530002,30505942512520507894598563736071763,1257864355311818869322107760360,3451282942601031105072959313717407442767177330270581579071124094758646,231605383093062745832939373024893110327054356327549889003238163548887857639166,2080014540567569833150925644613477519568639,3451282942601031105072959313684731030054004290554685318893203186691852,28272909865787646812757682697705316598200861635576503034077769103026597755,28272909865787646812805575376055922755915037324835795647156160924295802815,10385831735697826784416850179436482,28272909865787646812757682697705316600863860936416363694215189185648570318,25962603507745050016952017342148559,64283799617480571087058650417277288086973862667977831178285009,290413121700322808982486868524797849229876835903579590611310088921505548120063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 143137176288934650893146689666499809115061516905016077586512547775592441187324404628631163302046158205663837556593943586669416152397675806222221120771438831944542418434277208931751934912777426197295968038985544151625453500392854141213524709812862082721407740231579078780272747789672552959413916419790060998048418552366930772586502121406592662506871231334825790162904530924081703246836933361925950883460475369103278608782333653245988407391122662366933833863016414030082581672511507964461299797151958599947656851590057548398632017732309550379844729830120976196576962547876343620347528340249847593852228762475919124882648850093199589465194141191832317800767079944664007183734296051771096493150662430619905561144719697581419527294065291274925385131077222531746853083402732306349196419275427166826412106698986676046440340568871945955540045000632778917219350190995435559237381007218884128318333090958793605738076826515311318875374220327970084336085262705167710736561245453865800678022562310445892296492350405910394032519743147366666246961876263415476575105898660370479219052745128263105603015627164264743245027450965104876912743988797278402368201626392516921560021091173827385861502197898527049346414755010213754579430953853777427560268394650343763765188053467653353985960340608295964906948426583289689770837688569701260898880377658097873329147795130184721063543229343480600146593489293922443956769539899929224202237533115530984542709190673169289268189405690237645484943730099768727024915403796509296857477701290526081951872596160617906828057002776129885404821735450912251081868629695365107244159271683483733276477194068439473750941207273581390503286336364983978024750681020359934070625192933680210775647017664620378815216601135102692618494979310394141642881584952890056182796035666488559484850861786808852267471212366217574096314098082072028653819306093821510807993622619239953937737180902062266322152857609585163795956627867506044288404593390686869465252613517341376202800190503453245679353250761194232458605368765997976823231420349949647522945983935059766040983293508501099649136721916847091222523830105653904379381867845473456821194868132595448046139437053676617830320585586633257364618017835022971607696883542395234820228030738194223557759447646785716346698906794847753908270600109938345456711338852050444955156768594834697683539303086816067915644596506284199410251044899228523731891462363247391152883974982754518651512426814237213328345367263925635063602026701064172793022109369004361963888601654842293222104342419337794197540766022462048817021956156005272099482735225503586839505292926272341336504584411275806681843046145004273911557773566943746111078849529509329942107184094980044682628790031463875191305194265713785374579346911355539257922200815222596086385818502053911377327002994007346270779599585448406872965717307140614084611996669746806995317386238230685756793866096300953331944783683500086748627581795705427126357886885559099459485)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421299187329227429818476478721280643317116225148280765540515885066,51426725787409643295467203429712558813050473703880467002863707,3070159005391055660314035794012,80423567765763286565339722536773791838,15543196607723500108079551457147373764823322002969999555250631014576778678902125932644,492057289364828016247363453258322921989505389677981488099105878117,309521760131561158234910822,51427657640486404530974753380876759351806036590697112413319274,249909630307245490656401560242137870443,149212513697091652893768243742767171122769759886886666249420820333210818322864750939680877,51427633054701755657094900913969736470804709677633471482081391,51428123617904954418559437142250848780095128287816801212870777,421300193161250671492261592734076587146272513684234598722011312251,18821502204735048744546150662383205362144754497197880665702332855606993065705600069756,421299991999890700417128399163469253164352673148194020584858759297,24339961197672090489566136931364994,1897365583018730758639015037903253867235172469135142133577539792372398912240005252,301056327482821820817911941,231605383093062745832939438887100850042980536103400304773653276089007406493830,51427755732175102862513775923929286806038294970041987488460935,85078461948960988030855354577700204712,691534193151132532921064790478948058083617,28272141490852385965934987905467683047309679009904314899969369392022204706,43204697066339862825089473821664915748,43204940484966876809023267388385046823,3451274715078391627601446347279442479135422360706328049799307920847197,51428221640746694674331250810809504343545417912716471837831594,421297581494687717864379716175067748337560552409093854677087203775,308311653630080059215458752,231611678173288654710444446758186810976853476130427417412866031045039597826497,231611567691366323835560690957100145766177009857848450387919019601976164790723,3451289524619382992540494690733800684487736211938140379190714436432351,1742414542923573060815614360396310518706657,28272963854800609216054339078740398410139413492856884491356286381552579070,28272963871255856318574973131826572507293716017474469912086608703770243583]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1734388840381465113030409064611710263287580470672468746946609916017408090581812280009159517357659702582001318923173680953365188268777944430816655345170575948804687818864331968332463790538231001796271261716446105944580060585309323261766904836749111016728003289627258401806969906082756442797766421434166036339098749114270004810819784329829880106225093629503416350889240205676465445889680650035983055156964894184152350254113861809534554303194364005098544226025672643206349041150387697902057298250022765128402070980038171396724266089471604446778459823341046658903215101876506655901039676400447648556654423372051894895349401841771127697070779291618466426514676696800562727733590499370009386357395405522041066924342663437269765652480853434241120013597694454999810478495070024066290333063927149965085877461565504134952742016300599452697334297016860888190765024255494070575174459015993318417859099539418685926975647340177764928849584577553953561431198393120319788553592476279243923298077719463522606101849125524363838259877293801652615433906499903263110537939230630717933471796409751339076594108661186485000971205894189493339161847646308383811392905669794544029027525966892504662229866228267451299423889824510513472035218616479024243862169603080637775977174801608806365588545468426693984309261288783469483458457151483644519460433170263009399406878453586551184697006412466742928874757727297455143391423310149469841848632459917526379516572423036124310163540642134948258734759830222011249236155014412554935083600559884779216264460801274738664249701011577398178602105390733063295142426089040283749297536144297949174133600748847778130793271429934148124771798750482567240392771925612899921552354208740943105276453041603128691711503642781615967829220061344743975247453319041921034395678751614327282280544729549114242180461866789333453438822904455867214276598657413141857833422880071063130014832630780759504887016499571435395022964235287109041676859397743519695591777414637054727307937123398980337691407322090420951097605857178589478979628686092613578823313076248886322249435071890495345608094476554898448406250798104785567857333245184247878055473141856800752171271784284244706138041999442947793322595711026103652099365962950935906970533398983027963698170340193814464092043696314677379356768764299018860712042122540253146028143232840142797474584095192214097142426498603916689801573289065423775394020050793751761227156574391977421537287257756066145206551172441471428029777599159502746925234962642020589689272556650866033590199261568886921677697135243410642203917975563622129598091396203030839628427680871551827397090288747554758806962551575128309709898862833535233154545578765549900375307362071560339043342482329026413476149374672311287876561822336337172164144673490146586471524185230171960589926964623557049103917363259215560006221752029296382833767050973042169831284926484628097405118399769586447227296993985676567432929466764801140574809372147525)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421299990798264525456603355802465903868131861808782947171871502855,421299992171395495849206041337427245927495905069294477397619126920,3451250036728464878993791010026359999837077010298037177833646057239177,421299991999755995272226489201292378886661276503995695713055683459,51428221610815141141794359045997692339050943907967675411641221,28272963844921153874732811892992399531616299179562520405065580660409512846,28272990846014675097359535636425361494807617124638867409178077627127968661,3451292827881522828057326319764065105335478023002293554182521090749430,116206239484553530853465100351453215270164362759376041535892539388887207363282664550104874574485894143]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 125718722273534797469518308665169829798011966846419305809013519969849450343911934803072150545703641666007341553211978728305258402680530311934669884348405357431105038732338000907366105937301774565454368637605147403483876625723957876020353178045340639744312766366037764793303328878576287511980818568223421291019779492852244236543967905611162601678622870826591365672574610437567268180626608401679629145079720192306828690782926048823759860789373943413435211811912643238321355120031894157636830479268591155936355448671092883314572067086299103760793251405153683282842867855801339054398767154353135679632095383203351948559411362339709854327151786128979586555170936923066329223776716838019080621927503051302207302018936991049709261389272002594582146578742264935633826500065377443110409556947580134418406925529284284959845035602936076113785963341587465969758896713515800175281890019088033618200429379755196065616619396499138822890008009615512152921460596580383163239180571836241865925237339424100772805334557834314544452265770714584774778489975236800988244451266425243433834980347777630891245405801336938448215941216542960177357401667975301851750418138101141876398541419734794151213813024254027288551265453600675752161586041370218574815050199306697088435370646582752979283435493016302179041604605520251534268846475817664739072822131835741877915750324883803650816023332385400603680353923805950517427406538456969584340363943614067767220153457672325098498603702361586771927823163097876454587639224104328821207563066591169012021411932180848402059949960285539518765383051585825001182411982905670065780652976838232571155476984664338346259096227678488785579035059190249819835915903237403974698235952785815511680526894843334835483921798088160288779982923090676019389385896815849445466095331530289054303098874416163584579785415972641889335728689344585664492700322632412942570148516729316582281838897370070989679065024332521356384333711836921556278884214851261538123831917694751236440431913523469643936959820333515884845596479883322925785988135478581565896083463577916579517193429830885219096457054431070654417117228284748635276274081688523324120230557586217040805693070585041288777277478696725607971859653867028452007997738454347561397841069540301774712912966484864760044214892462068976301063508801693399983146932535379705307276521713374924443214082526914177900031649386342971978757010996152709052755645639687164013098295834191901475723149694767367278075658494911267047562296657204456150894645263824178067197890001722413828417420582489738691687355459779721291753531104296552807203592099370862263609479776877459943377623112971231569928433318366496266541421547558653034508338285213979339623643394691875591658650034494891966032803020352750785525242967765778518032925)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3109815400085126236027799712939,51428221532989448158367507197906759916203982719830702376629539,156175039006828665883943601801452240059686601438119111353743404064711217668840119358797092,2535609513881012503499825984809,51428270737476877543889839543565455209776755686772530838680874,28272963861383632419185857411296397602316088709972559090619117251391829309,5274020775876254605336801121711426,3451289534462810363714435407815576332422136161488437205559994435417413,26861594019615181092166,3451251684643919731014467233122585743801866075569152937600137483433287,421297581494720652073472169771984682510529878511109999777071150410,28272802080309860632244918616107714547181296089559914304671316767641875794,309522645683349901532935507,2379064286674516981527675255448388359037021510860166964722223218733530666717066593,51427902773916948053484950052533637135780338581561318822557182,1306805259109851919562018543045829444154879]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 40004969186438497615350015921593463086446132256103741234787054665604615885215395008033794943281482740357530014307099389822788076073489607000882483908859009556754660788456169234942401274149131597641018170075721639742247612986860212211720331044419495540818508860385859181084680560157805795496304239411701986512292223280676610994013057533543466407655737415259015476495669885837427242635448898923581857906214407310009604955407537930441203553268298592639708132390721204356269023595609779516267362853757375854453390648153524017587559560332172184579055109599249786428656183349441034248193424703302219346950861086728365335203699582812240869535828399264711168685666394582534208347160801104818762070777302083168977749337784087790678712499369234359974524733405881680120728712356368012694885055173062473533982989995897963546853720168754315584652558819582887061730504094254837104225762514985972586293017697889677892787864473681418738044150217723326163219489639553552312365888475587585229766344197147762406375039512696630919903136611229884160254873182045393181714617692411256509851273186507369376505014318572195585751302699895213470195253749222066598217954332891037109910484266614310004392797850012549606851262170396901813616154151336667956552087407122434881568054843217607206553959907357170591758752288467516609020477565907790301703603649121949924343049245065723324257971661402666414607988257393712981327345513215674093958178259087670133124837962499704671657755259319768418784215071994950269509589193460488927643687840446227765897864547751708068989885496121155846193465473297915695252753282917799797566463552259649956313902242635575752220036189715735985368102221244409808857126375126185151399183988496730352375037585440088963817802633220015434447083716287378506021149072924851604326021949015482497045980673697345974002946162070307668574980561765267683687693856241759909086389758668437539793500339045461796011005393896407695190276160962411635526842422771436935999713599061668633623339578592037312908849950761461435538515702908813893604065939243820269929860303732340188698997671202721763128330659467550253344191344344446037846268629156291922619885232437356810844978871307548631713017824003427234194416600167737436707763842464916548829591485042953421609185624588976666430250175663533511304652885865434540438669830475279097006492967315285474027769977341637275285649228746902161132477965344216737151336570275624802471273330271476612625932232555648108507036542107865163242794447982584754867574809971323554357801662420785069993705221283546896210552759530393875075636655800917914066143164797057565930966306250347908640301538882764626350550478794648421771607332509345817193611177145234837612014184821867815809686271395585369224032269541429288323031911724424649512736225837396939436731046707772296908374137281445399913976464422529098072904865835448172811141140454964039399461393604587001633965449)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1372139477290902881174489321208352678590010,3763492480381408793662777603699,51426725787409643027836468353461206791933325256546486328243828,3070196483124643542324197963383,3451292827882430173174765441931956859678414275624202437135013560366719,3451264850086228344178464705676457302540621614095177210662251706365568,3451264850890285844595652344769047953969628634082788303376566627251841,3451264850889697366307959843447438348711202915356278707553648124016258,421287737650459803357945953242502611946297345941495800470956848772,421300393685227202712087034672846359730837446559845529754046215813,51428221532989448158367486594142658504276492629624353283028616,421294366931990313934905110990343418823353852401457523094008542859,3451263201769137096728807877694478738183178969701348211050158765291150,3451292823463252468754771414050936995049332961497444980673163664733839,3451292821052600122260899121943563994441122910719464421685666547414675,421296777559709118253028305380632226468730525036221926814725879446,28272586389217187517387627185528350077800313699441034673636245937926878874,421295974360472057021857385586401063579041551681563144533620733601,421299991901676280656809602245754405394260026260068380842157586085,28272990846012064387025907197444085902280605376395228081849951532046268080,15543241085456146721757901792692017723448599144702658486603848470073631718475241010870,379620269830417386161747646,85080409535702689889463579377669158600,85080409535659167674459661008443979473,83086567541981793865103950418023462621,10385831787682522525606837301982947,51427608534773101802824145249904305434173312387143469255014116,3451289532052452373094179363192683883254780379706724510251747722049263,6277862067006604249583645465270416152007394149190048069370,25962128096456232308585561372669718,6277859073851250995894468577921082284428853491797779724171,41524357211438864311853731970224283227420939594888544447414365172940683152,231612340633080054966313934694358097355301513044997460258508096417590173153202,14006555826428095419675884380261888324557977523,664274385007897570729283539275122165594038,28272990799937334253876212690572054468445377400780618015723395107099948986,231612341010535769981375687165450865599983979177783445867754923737373524015037,43204940484966877989668929101764442050,28272990821329496125338417013794203811209114335937077032982427832882739139,3070237586602510439711037306827,51428197123811196173363206253737869845536430055094553896990701,28272990799931307353408988433587311173703131305013798441378575547024455662,6277676487720903689900839963888076821417227763034880915439,19489294636437643112705987310042182504704460382833758289269204983574461865168414357503]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6685920765539617926032922872295604278528855986201072916277018709686287185979414236180082705839692824028642568771268180733350900689664763733239678601047861936844179892068311786035054152927681212425260574158835212167293408992193053194624548022210514575049955262465009344949674611829745080772879112084349049424915246311158206019233929124071664501029270988241861275768657527764792124923556026376357247881601259125526679519736103136748461610518680870680671480098298165355228766119583380160003819981560489242703746068775617117851787293672951168740060405628875158774836054215432323949442262169529805318561422214918987764809635049408590877789260971638950934228178536687575215564330704287450990737235909513735859460651839866182129936018701261209715208204879082018155318086232565751348496901116175811068723393374888645147527713007228542835255354325178041955925991486943397443726840708162431383675846178112801572296663056786281983995724280642218201301684488694618226303620422445191816030727426601604672041632353583218647103510660649769385496878237774728005950981427362770661037480015326385337993799578725363626703222451149970641844078283576663252525247636921861923005146482030435629514646536844532373759889033036400792231363957414680430597553459600594643041341798856803425782573638232392995175982304005302712268251804812348881050966130422281616390838255886975018917664559312491573597283963899770786033411525307119354183329605418048595228662313806047102702252296945906573581996824402212289915066290546525579660969510273996273513548897499653174042783481393825524451605583968217847129586345024980253220394133947876015875433654591086967745762240711586787843170421117968468014969854336798325863193439661247285531700686940521689626773363023286498959171133736588309214462013585086437221463780124030561201473785872443728411272054355507411991220794891717232541787865347560589021851526904874715975994853182147017677386349084974773500987971970270756627181249361513580134575387219848885061822016750449861129979105813529715673390930698079786548063130618871876592142098336005184162766222039636412594111071658136044487116466181792600048586886561365291287528572565486765479641664284896248693894262904197096343835762328800844787108758037913711081611237063434349993328938122202695322235917977175619045974777881625716239076153243233538499958565445987005432180856933744115922732713973035107411149627250058125121392426932394021332441386857889868586748005606337177228580582418932099964899209739703404724793078465892213346467330225476111020575092584138627279894781954447298339180239763715554226556332433139601139760141941486900239558333796216865152574646060082048554505121067933898087593375667953621777512516086551967327606454314471347538825771580539332351189080180580564685645724532733982254980206886559055743736212692045176919209818768862962815821542301015009850221698411575597169629455572121919399644626666090914201595885051675093595963259523876731471596629259663457659576234930991285732103963754291977880131137149492718284206765586231841302578156093825873453629650921708117158140056899508294467115496059677361633327335047740258540963603174425140)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93544669266356582789135516727060201308421608094075]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 380 s20 14336 (Replay.Compact.unpack 380 14336 7797920494262000958450928407354901752304405928073493873474293676996121765967438732259895777489899115071828763166650721317041711950664332472858990303223389403867862007445570495706973501989684211612567639648706690777182025582287086052308426550360470103421546025969160221988507168731045664218480748193145197555495080618447237750804151609177328701796512338517972454918642921207628468725196317453826391281658529691562635264841010006486235693178451562353771539388938515212315212446800776623217660607388971002792538461438783764184430468336639598505947529715892293648787422032129136280640845108396586945012985265217474062641366041608390969983491982772263567011727139166012541186005049558093363129979206114067387425956395057838582053648862996297664358331161887646952770867847408593165371531690199427372286741718066937312022279253537637182920456943877814087284412808604248615413236051109207412040378586250511351544433328783277497557136631749133405662687858649774329245326444007635748374707556328722622029291884502938595640507941217807647659238766437754191356399668388178315435455137163689268820933153716087822793124132774576261025829000124419968875496187169077354413704378691675079643572965782673466501102814525409573252150854764560050129167773667044570305387981632743320491470320005858734912385315815246092963651957485317830851304461659005279018109703616337725299888335594957519638019608919897763004484157864514042435146724566960561286711739173214985309627383240899032033138198959958618775290623394687972340686249781614840678387164927415582059748129732650322606875090658772376415298324589892245763915403439650656392607158106828194574596781687625722746429199721933576620268739407400580984322705830083251919345085901275696732848164301488172038808702166441834794856380132388540339763214996752553516745233345073248740016482452399922263660746858248220138415251091719841253891112394963835828107257742672701424434620603095831752434288402412050428831762796305181359498904840077638994386203616619781450997797227731625714157423295066273793798980221928237970132948121854050404296276331700924555871372620055863112158487562534874538067069)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857281717411127802591764059390432444489769198654790303744 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14715
  rw [show get s21 14715 = 115792089237316195429857281717411127802591764059390432444489769198654790303744 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857281717411127802591764059390432444489769198654790303744 : Nat).testBit i → i=29 ∨ i=31 ∨ i=41 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857281717411127802591764059390432444489769198654790303744 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857281717411127802591764059390432444489769198654790303744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857281717411127802591764059390432444489769198654790303744 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=41 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
