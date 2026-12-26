import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (.fork (leaf 7379454317793767399558) (leaf 1138699)))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44531361898505) (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697043081) (leaf 114910844559501)))) (.fork (.fork (leaf 97317584773257) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 1204243)) (.fork (leaf 28038955950083) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 46730922074131) (leaf 15944596496389)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (.fork (leaf 117110136283283) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301523) (leaf 118208171548823)))) (.fork (.fork (leaf 6715326495144419672198) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678))) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768341)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715631349911))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651)))))) (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (leaf 51129237069837)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 88521223348365)))) (.fork (.fork (leaf 121506572181645) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282391) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 122606218043535)) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (leaf 35736342749213) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342732825)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863938201))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 23642117529603) (leaf 54428711542787)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 29140078338083) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 26940786663433)))))) (.fork (.fork (.fork (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 8560118005452542083208) (.fork (leaf 1400875) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 95119232770189) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (.fork (leaf 130304007577741) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))) (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 61026049810447)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 131403519221927) (.fork (leaf 131404458762415) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416622121)))))) (.fork (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849681))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833297) (leaf 132503030800529)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497287824) (.fork (leaf 8855301943827363070096) (leaf 1466419)))) (.fork (.fork (leaf 63225878454323) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 101716973740181)))))) (.fork (.fork (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542169))) (.fork (leaf 35737953443865) (.fork (leaf 136901614280873) (leaf 136901614280857)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 105016045559963) (.fork (leaf 103916399583387) (leaf 105015911211163))))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026805)))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064504365) (leaf 68723570860085)))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570745373)) (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (leaf 103916399599773) (.fork (leaf 139100906021021) (leaf 103915996946589))) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 139100905906333)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))))) (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)) (.fork (leaf 35738222010401) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (.fork (leaf 6912811079) (leaf 4899528711))))) (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 7181279307) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427)))))) (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691)))))) (.fork (.fork (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51133264076883) (leaf 51132995624981)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 117112149942421))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 48934106587207)))) (.fork (.fork (leaf 52232775721031) (leaf 65426915254343)) (.fork (leaf 52232641470535) (.fork (leaf 65427317907527) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 121510733455517)))) (.fork (.fork (leaf 139103053766813) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332689952801) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443)))) (.fork (.fork (leaf 63229100056611) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474179749) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (.fork (leaf 56631493189671) (leaf 61029808136231)))))) (.fork (.fork (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 57731273498665)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (leaf 136905372803303) (.fork (leaf 136904835915945) (leaf 136905372803301)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136904835670185)))) (.fork (.fork (leaf 8855486620552901755048) (leaf 1925227)) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438291503) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 131407411994799)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))) (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863)))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 136905641107641))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (leaf 68727732019293)) (.fork (leaf 68727329366109) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087))))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 140204310388959)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3391749)))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3326221) (leaf 3211535)))) (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3326229) (.fork (leaf 3211543) (leaf 3227927)))) (.fork (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3424537))) (.fork (leaf 3490073) (.fork (leaf 3244315) (leaf 3277083)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293467) (leaf 3326235)) (.fork (leaf 3391773) (.fork (leaf 3359007) (leaf 3440927)))) (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3326247))))) (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3195179)))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789)))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3522863) (.fork (leaf 3391797) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3424585)))) (.fork (.fork (leaf 3490121) (leaf 3539273)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3293521)))) (.fork (.fork (leaf 3227987) (leaf 3277139)) (.fork (leaf 3375445) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3359063) (leaf 3227993)) (.fork (leaf 3277145) (.fork (leaf 3178845) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3293535))) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3490145)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3228003)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3539301)))) (.fork (.fork (leaf 3424615) (leaf 3539303)) (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3539307))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3424627) (leaf 3539315)))))) (.fork (.fork (.fork (.fork (leaf 3228023) (leaf 3252619)) (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847)))) (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14228185172)))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12482723851))) (.fork (leaf 12483387450) (.fork (leaf 1695755) (leaf 1138767)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15301959780) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 13892714512) (leaf 116557896908816)))) (.fork (.fork (leaf 125353990062096) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (leaf 125354526933016)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 138549069316126))) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 100067101294636)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 125355869110316)))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (.fork (leaf 102266258800686) (leaf 11677589550))))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 125356540198966)))))) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (leaf 125356808634426) (leaf 138550948364346)) (.fork (leaf 139650460008506) (.fork (leaf 14228774996) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [6, 3, 39] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [5, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 0, 24] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 3] (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 0 [40, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 58] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 27] (by decide)),⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 1 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 4 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 12 4 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 35 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 41 0 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 2 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 58 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,81366276542481,151735020720146,46182978195475,81367350284308,151736094461973,81369497767958,151738241945623,151742536912920,327691245096985,362875617185818,433244361363483,327692318838812,362876690927645,362878838411294,433247582588959,433251877556256,112155823804451,59379802542116,332092513292325,340888606314534,464033908625448,340889143185449,464034445496362,393666775060523,464035519238188,85771840229421,94567933251630,94568470122543,217714846175280,367281180872753,376077273894962,376077810765875,393669996810292,499223113076789,393671070552118,23356280887,27651248184,19596021817,27651706938,23354118203,27649085500,55572729918,57720213567,62015180864,53959954497,57720410178,62015377475,62015639620,57718050885,62013018182,178140481753160,230917039886409,195734815412298,230919187501131,178140479787084,230921334984781,195732665831502,459649822396495,477242008440912,512426380529745,442056560644178,477244156055635,512428528144468,459649820430421,512430675628118,477242006474839,512426378563672,28725121113,28725579866,398961164933269543421546588,55572861021,58794086494,63089053791,55033827424,58794152033,63089119330,63089512547,63086891108,34536232497912903700582,204530908565607,178141553660008,204529834561641,169343313154154,239718501879915,204529832726636,459650896138349,486040249208942,521224621297775,486039175204976,521223547293809,450852653797490,521227842523251,486039173369972,521223545458805,21745864823,25503961209,29798928507,21206896765,56109797503,59867893889,64162861187,55570829445,408630210234900743977504902,32174977212080062009479,195736426352776,208931102888073,261707661021322,208930565886091,261709271634060,208930563920013,477245766996110,490440443531407,543217001664656,477245765030033,490439906529426,472846644777107,543216462696596,208932176760981,204533591281814,208931637792919,490441517404312,486042933760153,486042931925146,490440978436251,481642737930396,552013629591709,427975384820241810414702750,34536448719079703908511,244119770468512,230925091967137,244119233466530,226525971714211,244119231500452,261711417544869,525629111111846,512434432610471,525628574109864,508035312357545,543222907769002,543220758188204,239722258862253,244120305373358,525630184984751,521231601340592,552018464051377,521231599505586,525629647851699,552019000922292,525629646016693,552017925083318,31947657399,33021399224,31410196665,31408623802,33021464763,31947067580,31946543293,31945494718,33020809407,33019236544,26577834177,26576785602,22281818307,3664450022650534889795930886340,66311590085,67385331910,65774129351,65773605064,65772556489,67385397450,66311000267,66310475980,66309427405,67384742094,67384217807,67383169232,60941766865,60940718290,56645750995,302267762492004626020765908,274909317206229,274909316681942,274909315633367,257312835670232,556419732115673,547622564827354,547622564303067,547622563254492,556418657849565,556418657325278,556418656276703,538822176313568,538822175264993,538817880297698,279307900653795,279307900129508,279307899080933,261711418069222,261707123101927,560817778692328,547623101763817,547623101239530,560817241297131,560817240772844,279309511921901,274910928015598,274910927491311,274910926442736,279308974526705,279308974002418,279308972953843,270508584964340,270504289997045,560818852565238,556420268658935,556420268134648,556420267086073,560818315170042,560818314645755,560818313597180,552017925607677,552013630640382,218839483159155665702949121,379611858025047785011482883,2317670402008590994683928187142,33945864616760112255241,33946116849130403926284,295012731564574974149792014,196734912055399041382967610202922291472,2416686261896018120986900336913,2505885644570463920013420826898,2525699939344351588941450088724,25962752021863400147132925538177301,25962752021863252519119547878773014,218841106616742743149580569,25962752079892577304352679485509915,27451673835331179581726,309522645737434884140306719,295005647204103767823323426,25962752021863695240977312612389160,311907879299243541086212394,23909610725211147211051,2416152877,4026765615,6174249264,10469216561,36780085555,38390698293,40538181943,44833149241,3490025787,4026896701,7248122175,11543089473,37853958467,38390829381,41612054855,45907022153,129756600832330,129757137703243,120959970414924,120959969890637,129756063437134,129756062912847,411265941475664,398071264547153,398071264022866,411265404080467,411265403556180,391706724319651455163306325,33650680691584670011734,31289353326164871090519,33650536567599693697368,394124871286943072905269593,33945864629959086248282,191337842970971,186939257491804,472847183614301,481643276636510,468448598135135,481643813507424,472846644646241,481642737668450,226526510551395,235322603573604,222127925072229,235323140444518,235322064605543,508035851194728,516831944216937,503637265715562,508035312226668,516831405248877,2525699939344351588937154498926,2525699939344351588937154597231,110874169712,86178107761,26714110299565811962227,2476177510334501902959958921589,220047817025446136090661238,37635807919851809476984,379619974628471217820340602,257527913381994995692802428,2079965361398734984301899256190,276870726549865660946780544,3109892780192054758674024436097,111947714946,111947911556,110876397958,114094936455,4209126706414113260082641113480,461828554846805744978694538,473913975381508598435877259,2476177510334555939557612818828,494455678061052546466845070,2525699944067294602927847412112,24339961177120204072243441976840594,158197117715687752731464747466059223445,2367220645020199975997378335126,2060145022143449308805405741463,2476152119350389026202514690456,102822875545,116243075485,1383073708244919693518825412262765475238304,301056917940763964056211874,3793203039553154290014651683235,5709682305685905030576451060872606052309701028,36750364204313750999462,20771653705709708026163038458679719,461828554846805749273661865,295010370147117758516138411,19797493857452180194914308276294061,126291426936989628764777006963582243248,110339461553,252563705030938630862968033646086754738,102284235187,110874038708,30550979072081988686263,1709784646780773366659653855012440492937657,102284431802,3773395991840173693419877044667,696981374102783336584288512231770890441148,30551231273664879989183,113021522368,83493360065,110337495490,3119763651097492908273139454403,696979375635865440794415236090395668844996,478750269027835068952154565,304682514663746579754258886,484784271504135513069195720,272040926355635695628194249,37783490022612003590604,2198811231504886504404969624014,113022505423,27747218134252147839441,2535609513438380717716632736210,37783417958417406104020,8600633083084024076584563507335641,2466236504464184582819367490013,170161387127468202615645079795671437793,470287788290532664729211363,105505984996,20771653705709708188292620749050343,8600633083084023788327799076557289,36750364151517326021098,470277161668759962972721643,67797605706495997883648211980384342511,3070244840157428127491185906160,309522645683402684265075186,20771653687573164220604610439746036,2535609513438434782898367205879,302266581756288517379789304,309521760167618551144026617,105505788410,309521760077451992008266237,11419337390112333567633306467140779668836389375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 239846740636734946468861315228083664048941835388179486852049134114424433765706942429221338356969106116964614736617103498635966600965388743733475575719265042840254880091488959563921526222942654924286398586548637665774324856979760660835321871568626143615378850949590979691609163900273050468354034334886303958720106836353690028391248229171344680874688872928487609993065330277508011174992956713886897353796139539175617477258045058769222748998659321682648003128462797365974965850030873849474945608360440831579179090490045827583871052684026682114471943290330633309923741933559178945455908315071775505460055161543648990994803967171302520481103399416026744513160611985263344542098407832562995949475655074327438482500215410010047157332299001798856566253394032360847127458563211999326652434205544705014001151116936401049248923624698486949387569303725669665062982164062988537817945172593056653259502773811381235193811696498780946149194643724027971050143078306726316369479314591761462576498628646447988102463765268773033650969151431322713158580448750193642285413820408027920736103268622168664210562106601792373986480179822806214262318431682687954209334887870549650358185550660105385967915276397061962557727202938515414291440359957470327829103579733815512184871641567368889207041429922399328018138760889865014615465438386327249245333182645214756583102657112616125938020393081069451809805169767275602892002182043335926595783771221244482158486740655280338725543265279038228762570198819042984806065994779464516237817163463633293640240369777207034891788829449881843783735168191165802008880028113038347587449947027760935141402455905821102673785541989634063445633043817824936657232029788481055255159907335548244880382818009226648880665353825609275835001460821118668579147795125824222520584207440206491194793341612191117481079004339349393233895700938459459689855243946553748960394277164548498776986821514574468152560026947486107630923030231760116212152145872885006851662435232550961870438592837211706058126766805792142077036443012873255116869952968957889089184727766823288795497194112695990220468351322126258669204552135552810131091303481662630951189530669362157108208478659404966406102945290322675000798097670087025429238990996698712491608241002259855208793685790190984291529993403313400535508971765672045128051970002986094817993291803217077032161911535102468118335633139023100491906038841385820728058552671280680717986953318630584379556295356263916783609794809043907044237123440604837665319024800261688455761066275439619037726090421166137559577098962717058248648711631257921773149080544602433230087012300238472191231290689224347643569110992784893403519015488875248458306768807954697559187158361598697222813466890071204408511223624024943110234373468873424231474019032575550869997089104441075891511671145518061818533496157844054376360078524959742330054892222671257406576415321745028469606810876207074201946167274569273973999431393510194968239268664315270710174848352969163362875408579424064643693116129955035045490434801374739238112979915501974215134347398846967197896016083553640995159469420900323094555836262060745232809205091461959996099479171061105283873488350143283692745365856720308933628742690309359145976859282527882014313801445385264428670709378351934949537384527480313869392033371657185484477966189243823654711035013388197797515412221827464824912764621070910726750999346822918522859230916660046905080562586742126010640153726460720025123252619672219911294182225040869932080747228467747651302860186359762103522130614814908502077745857846954991528095380276075970820695702122118663594722642895633172620848851954502972210995402953023126327417076819686400793800773575905136818603772218627114692962271289285235760774869182968410299474781611908595124455015516507035582331768591968261399101630897979290124869699622462233640329897786764782017563427921224988928632797768867141211585150689250780426843900621762330291650495748102343078932261429557239369911122155310783860979030656755148214983986632909017824008462936327455272291880904236688237651497268454706551205454898765495859764900501957986917611533401985342922647295916096607063133938705257088472605856181322516789328896591274260727755240139115862531248850439247042513566144363544766048319561237125280603443809305779153564773289084541070033100717263497336759324806320423794315099949838969874162558975254317695686616004843362311071964766320245654716791671618167100780022866153282994178)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [170161387157184808187556202357419348482,102823268867,111948763652,28883300220580992939598538756723205,301056475002715806500065799,309522645665357482517565960,2535609513290716715134036709900,25475914766627096899847914416869901,3050424501049752422387882791438,37783526058004213338640,102286004754,111950074397,4129922732009881355041239863838,3783299521305122734857978090015,3525801946881099906468214346272,20771653668229170118764887961440801,4169529558678970041954773570083,114095002148,102820712998,24015492156778941603716304036172327,102820975145,99062420011,1881880445346907620353327534636,33208120860027728302638,309522645665377284733538863,2535602256192943061548690281012,2535609513438380752900200043062,297430878405763610013012535,309522645665335495506235963,3169281252668854067275066937916,309522645611292299977790016,114094805569,1393964742453139244577114759052521990459974,696981374102783336584288512231770889917000,207959003208440487017452106,3763492480381408740881655829067,302266581756288516842918476,309522645611314291016176205,555392668548685884668290331002590109766223,3525793483219698919142050632272,2476152119350389026202514788945,25151356598886822673028004585443922,244588337076039802588686110225809773141,3793203039553154298817187156566,696982703330798953933988280747377105998426,30830530399284500837764638853993051,25151356598886822673028006196384350,2357267558304590876233798455903,308312391481982579375968865,36749643318274314441321,86177976938,3080073407070967122474071757419,301058836456188620449813101,3773395991840173693417729036910,70456386216624323759461067773664432754,111946928757,2535602259293131199580342620790,115170382455,37783526090996810486392,461828554846790351815905914,59818018515166774244110451217749119614,24177890131257704209623073411109504,30992789678531565876414272769593985,30830530399284500837729454481379970,116242420355,479948568225676996370371205,4288379048182891887777912722054,250273620792726850219020936,16795578380566678380604088841638537,70452816175774495827795735522111001228,272041074794391584348344978,479958604479581744309408404,70457359891139638563532955323616924311,110873776792,86177714841,301055737186998254549373595,301055737186998253744067231,3179217422392036054068375392929,2050240292608198742399634641572,1227287242224334633140938354051474966307562905316954800,115168023217,696982703006230821012279327862065770959541,206047134687302414383908582686211412663,3080120554292272171703679980216,25475914766627096899847914417197757,664304292800062000911049284948660000199361,22717170333583424789525594194350786,3783299521304960605267365434052,250275686990227881483047624,25151445798269497118827035401425610,114097165003,29856974740725743986936139279012557,2416686262338794028548527788750,2535602259293131190784249074383,309521759789234802748330707,195868859424670205243167444,83492639448,25151356598887265412911171535934173,116242879198,250275687062285475521106658,30830530399284500837764638585557731,309522350535497500080345828,3763492480676610742045980365541,309522350517430323134305000,22068380834827200363113491885986537,3783299521305122734856098255595,1792746345404554734455266415340,3783299521305122776637540635375,3783299521305122741453168022256,460609887939227939716797169,19797682029174297879332137772880629,24015403004544226548948421135438582,2773092081588683954088936248058,25962752021863695313052498836361979,2535607095586705459660727423740,3179172683282165060019737006845,1742383307769751124900803843465589911458570,253892933046530587658666959617190630155,102821303052,696979375635865440794415236090395400508174,36749283285420354081558,3783299521305122770042350048023,2080014525801965732134944946546010033034008,3763492480381408725488492253977,167499523096797569858989167893114950431,22717170344465971189690463112794913,3763492480381300654491941311267,2050237874166209457246847144740,30551087140883816682279,111947453224,86177649449,3179160593728676871368181158698,298640689452888005488022315,113021063980,86177518381,3763492480381408776077034001205,252573765918262041717783224382853616445,374776154674522877107835738,3070166259093691429063660082011,2050222156358009676146361766863,30551086949545167262677,6277856101524214079832481786512342696179686731493600695283,3109852885197285618142229107700,30551086949543556977653,1372184009106336853991943243765794748011519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 62782735535187798860305517314342032437541152294593039253009770540107382471174669227038850100646781175315140850966378086390275027453863084557717377917881959614520138226705819104405729286876594249086299664456118795437003036957448159412291904648351420162530283205311687574503218015158635815841319030228855065570505485599163285418673583710093721744073148498383081079510724364556272098271117032674992060070932434179471033483521219709233717758108962298559271512319243691634952913338725258158020287631564620568094641602390673772664370179861047643351581204030752842296260213646193453592286384435447141991801868592610831866057308893082560936226870842165701033416162546804626229848177926636629667402725335213773767050549170572352568966950468762688615305616647479492474602857982810580775461908301928824826447056580482737456439813933236958804390335004013759249840283619624505919907918421061452501792373899120559273376364843767382106026507845670212783619310754706018366765029616096008132387094297396457276857382862514096022601077809489048584380666358136939114020649348815058888945654170118278737375499133820168531394512263592711312026558466519079033222265300833374124448627471639166478724035492676373615486716443096960614912659996055338848984440090680320544208651466960093111826345358433223122484424211641918793759196456200927405293193957414290490108721789195043177693419249603288526482363439496581274462074444193851576260975353791133154583093760886747525606857293034422745020326125684372428882669436816603166362563788908579375163164609533321424163198079471402824322992644750106020316256510801815012916713094572245123106975638495286766384520437293391220368693004876029748937142686770870871442155497752315303586135894379845863316861277890194908008413847474613587581834686775746308992948271584240516796143042683762903318873542688783220331968276446224613882092659019052788002250423236897558931057176623743446087390927591651243064345466184891368744122187658899013880517042296072599953021522466217557492656207715129444593509725014047334492407826641795978572737822281457297812378605646914153709634854571038947749492462730134201637587098785718284385393754046792929228824847970017825286779534836866140850041240238876289335083636258675817524612463247007747759514112199417332805050143446481635208141178770604455419291258521492369358912513970808231531959076929713532741847652559864920945385817631743779624506606091927836925366169806127207501204455028157264658137153330650233144978399395263974164203556705831556976246467412013069924582165150318808955139436503242279802669672921516306979850970077016855536637240443549464050894100364564400883997630012887388307658469801634414236403682146134006472825727069644024809165544800720208367209443348908257559335242910897363809974592350336606398073959684796251168926738636246593924515236899741428016116862610802576593965957003226848115874078033391029802839651444887351855716895848282096738265119517434302643399252549168204715089977606904472195560148790454476032443547026344433239212661133374912999872471482777244324355684707579156583106431171412333513557109145356799672699731809520898483926304777660220040304773853825372087347268033507535544100371624945450463690670062766224855642627515307944597611676723446003774412524792244769612357191586654871732575744117308462679887971874828550182185564013484052161628294189274084922060089205669151020045490491493877)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [127895220370994013727906730510039206600894300591106,257527913670278155382723589,162181069680248262223133679407543292943,257527470516024240295744572,696982703574227483259065458010140110722420,766339856143092539042862305646804838715444737619563962,6277847113288341586289272049744919489832304352069890119102,3050424501787622185336264857023,421299188138459908299518806763383439418651875380086522711832303060,37783490053392421557717,2476177510334501825987165656534,421299188138459908299518806762718095125238903398234110754737657334,528258391023659197626019951205249365779884992880367490629008397823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1314031621828942846491722635428542125386165311346010954458352782356075619215890036592925130350259117279101169765930491746490922345508246130239573392827774509556855444215827527246843317379630902349082244548393532280851058586212389156600182766401636437040748548789825825836810466579175183769728587141519697337987157709585124947387959888779812853224116521814949348619056820177390857095760592745079769491613129858198269480829573121291314829736984056615267364578120204297778404569996742916059394870581718310561026055738501075159291221149676443204430561191415155416166537493298898974881998470203223882513117838135197270508642628064426774616113620944744279110659353404076481112734677676301016632863781813310680085259968299627544766543115565297807170188483458734727651039691845966405851641950945592450921569304044044361632817980118577145925792502058988705092540318851890872600982794274169807924161756593719481086995937926530517132819229851096628139169411277023602033931642566853282102437002243568332220586441867787275116697834716951199628833048834116147315270136933547855568601929165599164038984904115755091283537001744974247227146433109726503976141959737619952771296849706061460067134845063688280276605182016768465227174173879247821548690579257902444818524146576435564866748492018414140650328797960006433853400962667678909684639059571446123127129975382472528045594979445986097184413142638366101510634716295770558365327947298482192465833945198777495966117640121171354850726333621150915142958798867904584752142451119904559857111066084405174805128696327060630891767530486195668647360669626886729354818536794822831513626907279832366150418569969177347136166228167927534987530571951339771613273980888040666804327571722682542857990467817457136798981862633102542729374086520194852428182049019730349388516704461404794304653616051393518411863111907325419432346607477820327665526729182184656610444506341070989678598377794704297974430988464886375277118411407488669765653353259389630100901107938377042687959646174712153973041804287129782530008149503958540977439562371782540905325117704587212385505737084455297384892229005115070886016959474887393454970363454396349459086425477469588600710880647529528897512625942299537324821548557462641723523036154502371250884695701050268608587640069483177704157973488616320183678497290515408433797007178712358339713107447514724219383921987213912948703406857740528733984759324893735947547548571159959090643209869218650723767976940113058970916185563838552431355866924875800087797268229101767497399894516958878708732667155979447676827127232535413220351490102215785258460326793212980856505911097090888985285859318194860696583358135150425245115567845309844268336377335462351032638701607026036076904456701814483897744006407832150802517817931623506917358928691302181523949606)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [114094020100,113020540421,696956778759937092387248847032820437358088,2476107384224384171163910051337,110873253386,6277847113288341586284619670392294974857703140535263598131,3793203032468739777818263033451,51428123552058094274876272113639556313611684330194117894379320,35340392578516916855234739672923381398202779411597197027622561927753144132,302259497341767517918795589,30551086949543556978503,6277847113288341586284619670550802080378736150088835700586,302259202175810550217938796,23041411592298500866392150830880621,109799774062,2080014525801965717620751525415156205393776,461828554846790343225612145,2416716485041508486718147041138,309522350535497504375314291,37339633152170875230069,24583548243775866126092999677253500,3070233959825105641224507955069,696967412583903376551116235834102146799488,24015403004543193405155310282774401,20771653682736427041510729501153155,4179213032596487628081686857294794835763813515361988823036953183426437,251480184924657299323393926,6277847113288341586287942821749130947181941701122085656547,25151356598887265412911167240443876,34236113163030426649245178734958959294577160317845412438318707281756985318,51428123552058094274843604340908652975410071718818639613237236,29856974723800044570495402229897205,16794845414869311612791457243764730,24892342548130019085865103318175351223655166434353029149674394657509145294281616103423]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1150400561129826418367270242981541955231812988886058308673264681994844560326383228270633154876334177036120174354896367158438526052327343488164481133865787076007458561794806922011803895172248895930069481501939498482355034243190612597659531907453337634827375321802136244309757143364424385708710186766950679376730247333406689294701543707943383795550446578938963737324164153482974185018143240794466865811591404080449136948434063652273685030911420382913313241641624363542339733070466446608809631242311873619507348758606135549624427754872107277354325683968065120748995662515562513877167102868010275764927306631594214535898720157319894272349457566635437496062336905867737804985638355637366452011300699668162084841000359480454021353214144173994200297356528623790742402873279168024950035323772454000350219870268459823893561135819825990960137464434597770235240973017582829510463604144653685777337639018976786381169351350664274587124885394433292900936473287245043678320884524411754973521570725968023670755495790109855988941150131544348072709959495122268690633281875029411484905888395541487796762274820988551726886108644213350639943633853941754052010673123629745512843533426888270538504561774369943426215734617171621692467556698315961514263631280764293141524883299231926069655592563647814533383123771685889506911538759261418228277497391934587991372734396666447053805464499802483778115371418037153812435268566380986735245066275322978282688245571459367039852934742384350914171789726597448724300518100374722012023286843525946045703542776336800923560065195745147465884257845571948056772122437935543652428165798715895265002251400702902936380537771278265165574462443851620841276145325809468148205919873013728403230251352337536524693570875940217705053435101018937379103159788833048962613555752655214249024704284707009064042275355026977749322706754123728638673512086474495726935976624421671867016960029464786439604796468714037720154700786982445004677462155176848445700935410414992635570372192343178616358628479805960608952192437354161803362369907171351620991319726001976292712707923592486140524575642721715167828820404300815284201706709619373461836159117342144550728565534500498399279477055356411645974051720788555396750823220601254869999759325365386254292547052833154230994619471118904619510788831666770484093132575599737149222722332337049489003118185947174054258652358694208318623803944790351449532963100878110819733549685546204501744182885095065248685307215925617764790309111825128925591682424318142933191172049924507033482820187936036327457409726375805090346958396107295306423613076322529047889481100650409120593605409619238199989044159998631514571955406908405658310734711890293005784987665243049648387736896526969925273853359356495586695794705882966341706226803554448612868074699298062144107552823769460691565972654540466991470320611215989452280813032117095202467522614387269395622040992184543175485050799348515198)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647150053978173773905,4209129124560900398920001329286,3793181271361012626553895590173,93547211785440766606995756482963189094832460306911,3080149569840360739476367481312,388084079850297972158831073,85080896313544063617944993504364599778,309522350535497500080347619,34831632655246777522661,25475944477188039748974511996180966,3050424501049698372594478258664,111949289961,276877368242553078756579821,1246944813012393125806699218289617168833012,3070233959382329738058779630069,696981374102783355927101626065837685217783,374784271350003903954098681,2347400303698572666690706479611,30830530401702795198825277953579516,3466348180898822679940456749566,3783299521305122770042350180863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 348872809891459318142512635881829688223223908388869070305055830490010085489366229530609708091069092229127165404179575897511803361892053590232755872463683181945949409714471236834223394690986858381757573031232780694804128279241063385001485963410883609154724432632095273348995224540457961314713080343197419916804960870605800728593093173996298502056136376341155906592595375657509573615997094547818979277772073834007582574237593103433467238119973661171174487586192485947020849595944231274325540718538883649311152401950507456680538733855122353663076452210161043606669413316681583866669590378302431841695311234725763653911543021096829382204969197829040180912550892876023901191663307011257480396628584199951075427909822809979789946065736715391492283431045192313608327639546562578724584239772560976351828738758237528591581328096930870541917378284436235972574047235856963458503534711572987394876383004067802010748591365506464861822218554594003234372010327369238063492236557395675613193695069226507445509549392653958296364938734176386096583180417577565511595412551411867780804181851487680508941120347771779762748932645675068818510378324407400615110724302569063932073383696771759077161689357257510928774809478631184856341764364261595985875361545470758949042543350974686090291200070336742577345616923794576679630220454422965386007168980421834976916073023036137356115258578277338151969695561138202812990622682445763134646416735859789454067887121789081369015034719487086207693432114639622472646249788339904444103012112023938653307939884612455557753247427998511410950495232708653725508221740972513916130220616554516427576313639285310537808540542813339714032816300488637644217492442577592571285659992162217363961045339731098367983423846185738419060569144574500869992985350194616964123632992820932770766385772415471578162079300511494730768268451585627485403581486081333282300363678794600069992468802421551189018843613568268963413465359690930888687135397710885212160605891126596958113080890503828413957323257367743008204683975459421757714521793735348331896709900116818525713461710338128760112694600732691176283912788582502488946063853740294364257845674293981548665802537050766852908823667683825742792757064098114350410954230687279478897830669142072822966984235042620304050188000126192017783093192912442429872149938773050887048382508270910820231501448094345378401861252274260078619386767384384094785918613684599158347654649664137643354388300922654691350822751466581305454915455633226310625598974256440783685963393211674804509008539053109803891625164966790217980895054972181179753453121154870526790880396346942638781757228703829480483033871043055199383065846521322648859802708536199704789659613745735277950933335101321834471902884167392615035536164423592086284276919226620477522478587483818819461125680933847463632563559262317731647535155972378154347460165763453)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [361484464525216039005657602,70456386216624325530816945786311744003,9317956058027188911068416241286539404453251273538647955975,32470161148251430590985,99063208458,3179184780067605682467221543435,696973397761173752458366480077895551162892,25962752021863695096846731642182157,30992789678531565876407676504611342,379620269776376397172644369,37192743583977506773523,37192743713720954690070,26043881735241000870702729293339165,304674690433802035743037982,696981374102783361978372380764608531012128,85080734054267234404707669726008056361,23909826915584906828331,302267467254038449236810285,37487134778853996599855,295011108088938300936133168,127895220419994674564521869248765150071068923042353,33649779844097590303283,26861378024972473801269,20284846164662158320711406885870136,23909718829193849739834,696981373615926245292694270235690526579260,37487062721259958671934,220050178208687569570339391,34684040540910610684481,3773371812585659403318149388866,3793203041324257920268679125571,23909772878986988362308,32321614270791040506438,37191986873674107361864,3763492480381300700669818608201,696970071039894946381681397786508253993546,25962752079892577412450068075027019,37191554706249825000013,307094019379952799304161871,3763492480676610709047746140752,37486702611429177891410,470287197922664710911760980,3763492480381246595901639006805,459410703171527897864084055,295012731564574974148909659,25962752021863695313052498836494940,22717170333583424789525594193959517,85080896402675740690495679971961870943,29856974723800339790405392351402594,85080896402675740690495677771059337827,25962752094399687247816819125557861,374785156793719442012576359,3783299521305122770040470346344,51428123567030448913571745057191233391340508167499912393824873,468280382616925646485327670351186534472299,421300193063269745985544431154318409146667400545052551939114703469,421300193063314649162563496796149284097010148811036663966306966126,421299188506312721116053994077439462559319360468265218170175134319,421300193063311654180154763237233483298910101387158733624945449584,421299188506354634426544553907323798162639002569189185784984672881,6277847121327403461994522010172062706543667019419133188722,51428270743480362366583047743374940938470101568242834925197939,51428123567030448779810836655194720917766727753563397426551412,51428123576011376831901852705420363544409884819677772114074229,421299188604413393665485424044985448092837155481170422841971350134,421299188236593507749999296666302145473575162491266115742469495415,3451282952444850834024420263328477665389380238390958744395988757420664,421299992196014202283516465749905634850255670755235975633164343929,421299188138477867231727537328405319268110022725226483607326202490,51428123608937181843800647113833474740664246421707138859833979,51428123567030448913686086578698014967381419307799374250416765,3763492480381408751883483224703,3644650234838908650420291541633,32174472690159508331138,34535655966782998518403,33945288098829449796228,26861594246142497987205,34535439789602838223494,27451890065298370402951,34535655962384952007304,31584104822205959608969,29517817271173190392458,31584104809011551476363,31584104822205691009677,26861305980577678695054,309522645737445879256586895,33945288085635041663632,360275537912893099765471889,340930363327552033328274066,442485446296811935570008723,360275538129070279925766804,336094069753274360757033621,336094070185619924984601238,324003335781555780356020887,355439244482743809409620632,423142632912737698656754329,423138205676134613663029914,308303831273901293110205083,308303831273901288814713501,253902021312832249476520606,305885389230775280165755551,406213243949297436000262816,324003336069786156507732641,2971186666981249111185874328226,2773092083064675681564833225379,3109856503562975099229216086692,67796956609947007405797159546214554277,493256788495342665231178406,4278446517043463291804777192103,493257378863210619048630952,483583611051007752809290409,4278463445251997265129083443882,4278468280955347790035913349803,4278468282136083506145896503980,4090253029095270880087980481198,4090296556919147956344774662832,4209143638755366494641562393266,115168221875,4248735956100614165207198210741,4129850183324784999436325657271,4129915476241102157048018442937,113023031994,4169507793586349827613654260412,4169524721794883800937960512190,105503955647,105504217792,105504938689,475112864947218479671548611,475123491568991181428038341,106578025158,106578549447,106579532488,106580187849,479956833592163865285171915,479959195063670864927070925,3931849907134657444862888712911,484794307758040261008235217,484794898125908214825687763,108725246676,108725639893,108727409366,108727868119,489619974782594029768022745,489630601404366731524512475,109799381724,109799250653,109798922974,109798988511,109799185120,109799906017,51428123579003070371253333020847232261329019459651705236658914,51428123579003070371253333020847232261327838868030987825355491,51428123579003070371253333020847232261325772832694732355574500,51428123579003070371253333020847232268582869525244659637721829,51428123579003070371253333020847232261325034692610246771579622,51428123579003070371253333020847232261326953424315449766877927,51428123579003070371253333020847232261327248572220629119703784,51428123579003070371253333020847232278254276082161693035371241,51428123579003070371253333020847232261325034692610246771448554,51428123579003070371253333020847232261326067980599911708400363,51428123579003070371253333020847232261325034692641039540591340,51428123579003070371253333020847232261325034692610250262223597,421299188359193152481307304106780526694713265579389040756196842222,421299188359193152481307304106780526853169590607917715944627280623,421299188359202134505619416709809604595265877955026650869389368048,421300193063296685114474478577179491217191076086374902305989630706,421299188359193152481307304106780526684794029229451008377732209395,421299188359193152481307304109439064043702479160388321251765295860,421299791328785620366905593086656405926540445535590427810761841397,421299188359193152481307304106780526833362549979351631545704422134,421299188359193152481307304106780526684803700636007925411130120951,30255578934535570725624,34682797512225863113465,4863988760683453180,4863988756925356799,6277847113287672509482819862452471971691459776684930407170,6277847113287672509482819862442552735341521744306466233093,32470161148247404026631,423138205676125801732086536,295012731564541987458784009,37487135036140255419150,3451282951038632925727342416210477896955205636691736408138288389724943,421299188138415007315421268488480104033339254721428597077592808211,51428123567030448779810836655194720929859380150619251731110679,295012731618624756815862557,421299188138474874076285075201289178864690374799122624081978235679,2416735833167861145145346497314,2525695107773648276458404780835,2416739461273719756116578147108,4576066273292426022,2476144861072528324441068772136,34240472021809630518058,421299188530868574942592176035465339172826539451788449576289344300,421299188359193147365516328341266224361245941062936400400489945901,20447046011897116604632826269276975,220051213280179667255106352,1742414542274605278140960888175974121741108,30831778316589461103425851427265335,231611678186762044016921737146463265073209075568014667725113112962325807635256,286545674791597047582169915,167502525477800362327216208234809531198,27451007124446385707839,28272909934907476517720937588821990340501714914639695856119526102054247233,295011698492852656843922243,34683139858365310704453,2347406355559875410397355842376,2416735833167915194939288755017,208703562655783283247874723706804443983,28272909920097332164381810083806475311509938873600620764018567316864539472,94230649681,28272909938200293511222926998754567725135215694468823766244353254303767379,63810651965122397204138449283530169175,2476164203885642158507327036248,421299188138415007315421257599444362563308423893441159260473170780,51428270749467403823930869619279275917353863359186406076619614,308309292086678227889593183,2476109802223759500195002424160,308312391481982578569747297,18256337770557713761610021663284067,32764300128355721911141,162184964348604984166547556927038167910,19797969280835569356268003460782951,2337456890013122228009368132457,264782796933714012697238379,308303831273901288814615404,34978161647371867462509,388084079814264776556419950,295012731564508993519983471,2179001772729533281170834889584,6277847115116021595894988410301664229537357407322373397362,85080896313483610685307660606423374707,166173297343346817027320409715485776756,696981374102783355927101626065837685742453,166172485670591416561234960056685763448,1897362866822531148654083462370784365898540831745083008878109143823656837350464378,3486308759976618446889656785787,28883300214535773545715035251448701,28883389355890008650011861386042238,229723652998950395410488191,421300193063296685114608332049031511571179029121954262649647963009,421299188506312724039280297969302088138166044739532616730265557890,2416730997464582686614689028995,2228558059927122110506181630853,2476148492572930182322506865543,3763492480381300674281539541898,29856974723800044570495395517995915,244588337076039802588686110220977740684,2387020430027524740010880670605,210375526141816237342858126,51428123587985825122001384665087849407973567679510482666167184,37783490024808610929554,285334240449004164513962899,2337458098201018016701543390100,3109858921414632362678089489302,3451292827481186102599328272833467802748075215746889391740219316018071,4040787420632753455921579236250,117291216067217618419757989511375169434893341105071,309522645611320897482628017,3451287890565583477466690089448490168955481516133326495483898761616307,421299188334685199006939977362803618274675826393761989095035542453,4107742508908420022,295011108088942715088804791,28272950399512456304837184936262168563790071085251348527611982649576692665,309518217960358058123631546,309522645611320900167080891,37045314008291889781693,2238421686427551918456736684990,2416724951802412882353000192961,2179005401573027461312218012611,307094757591989314265684933,28272909920096528989604810745625807177410744356854607864167789582722833350,3451282949229895754894073485345841729925772360101050946641111310179273,36455018197933184129995,51428123579003069746767126601319637672903054473211210919877580,27451889966313866501070,34831632655242214120400,25962752096817538851017280992877522,20771415994624026314210533200501715,421299188138492837393355556913428884584312848273619364532001741780,309522645611320887280114645,2179001774795568621825156586454,29518339723916216671191,20447154954256206821151155791469530,309518217906306051203832803,1897365583239681022944220728219886580660203523513471879928333627065241581200382949,34978918342278345530343,696979375635865440794415236090394057907177,309522645467170511610944490,309522645467163914541177835,13955308070362652726132898336480236,309522645683378491520424941,3109856503562993133419739552750,308303683537808117436685295,3783299521305176813237878627312,28042438110221288938482,27156489905753658498037,227305653569578170133060598,227305653569584767202827255,3451282951641210172395808933986177927065581455136710981517877494193145,25680714168521618856955,25680966475654404545533,25962752079892577412441265270201343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18267709549131579605946214203994842500106743609778476326405457460947288597410549230228321297589665875075230761922801727202477621153324196521154286914225869862399585741592279207257444433960746191380820351399120799771232608422274821529075069787704767749183478030640243081592770583861425693598715501658772510425643213139464221715996700069456875196881042546113129608804531980198115369390595988702685600911727268985704051425730765545879085909416156258293007550914757172612774859487621099951247651052813618560035535434046345563573813313894579142710742562179515766679076327588291604552931783790047813851146639997606760154686064689390155441551920860889889482399883429120397995993917312235760252838769368809035984155255005860313475133028271574353846835876635027161913033391725375334485184964471810078162431413409891249645813114210118339879158026409936777833348835865696790947070692692490218665794366744146667325172889908977154088532461773355472443521921488534906151088265228196084519668268641635917915761709621710487827429045989379492834029692025067128163532507977291614010180155266769464898207441875305753080070583508962582625870146651584932515892373272062436537360791400184205040031458510058328961205934413280534933272199852253069887972323561874415619052046764667787156480693384206979821580529664021785844304910128935746050848551542125845366681365476309751025993368724127652825006356949139132319552797048449530128378061637735632033980938883588326200118044089120783754555202485270399981217301653067568432212571010886357870874006597101782859763221243799020534068171234972969219059931707118797303819652580541710008738086290747092264369602610292392910868381735998976683059774673906914928523626158011969873912052715789436159621186114591553957256292474119845599762491151923759435085343841951923734864945342384842313588683595309644814351112411239585712002925418668097032087905847498291123712123459254707913902167976407080900731975018658334335370417942736307213506747054046339849878049237351090889907933750570598087532354137958594557178912878183980552579245641339451346423931858300044441168123767695215153047483319125686148417084648755792684154844713095716228454500998040067052010549848321164676066041472234764568959012486658385377685368732545105524283110157279155969251156267402565088739767438808100326114198600800604345617996513678203982378129374749127315547432234688416969419530758418072754594462145612176309892470099383835758801886621157304951276164021922706576094199528314438092637455027283326991487604743750811241086685646110755100525916373480089970513233334706656437573547919157366635910411326452142831297569484135982445186986185234513556313029209394208770671680443313452094952858741819954577312438550885176109180066125261016012279008054818036271692103894541694186937419463483427705690380675313629433804929056350989432178869654099637255945569389796728426578146768878518074685862010288037004693514594173269118708480326827737760153751589636772498276998132873103684962728451343543393786210389018510685708544442756129493644581818403322444661292105348613645109361053267343130474905255599828230199481779388063987149315782679308972441770483228970512998337800777798995187333965898210746016719905722768649400254257523186117785867994063384410703461547666766980426940972282310808484973911173594586298917902801951411863179401966100044157804850750918634657275258125485223839749597833306685392392706523973393675902037377551917950958184060572152174412660679435647508623626390583769498571373967408509986956168734076453691976560902697680143119949637314316791531200907123542815317938039055869324815657803790997221417316589153588384817301136358645161379800950171606239078123197020178317114469355066146382099140337681881420748216322107923170530078275946618532637199431010083902348794232476411396444683497188921501614938500540509794959045777543452993687327635321638456744414039845757795357569841159617338356527783905848824719303505829419122111669540537431077631659216564332930010125714079074097694607928091579272264148638813660419761197452525403162411226841022835682882004242516018414)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1862070986719092325309359889409,31879811277092125318147,2476152119645536931389383810052,3763492480381156550297638575109,67797605706495997293460516603259198471,4090308651047897084812523445256,3451282951641332784014258405646349811676009530294263380023151416351753,3451291181574600004243736535770945989769808540045125944882544814365710,276876482852898333780483087,309518217906306064357268497,30992789678531565876414268742540306,123626479682905264308842688850356739092,309518217960349229013048342,301058541308287839143500824,28883300220580402643788181124979737,2535602256193645803445099731995,51428123617914090186634967550598658879949538181039392927554589,307098446706524521676905503,307090477604956506113711137,220049882736481432115584038,3451289536271204234589713026304543390396011319282995751785065274973224,2228556853214911784722152954921,421299188604440332062594184359112155394381103691529894717916748844,25962752060549764298589608973474861,273244834714925284021345326,2080011867345974132072969990744461946952752,388084079850297963568536625,37634727000958949563443,3451282953649882727717719901345188175800032744892684259155123457268793,25962752079892577412441267955047482,85080571794990405781694210867874372671,3451282952243910018709008276307116185515650876148241809959080477105219,51428123599958081159568697020187739528466182096740226830736453,304676020545159103629892679,3783433726238289540885537299529,421299791377870375004288355688674351735801108863935611295992421451,27599482034482358164556,5709671416650001251754816520731342320740637774,2535609513438380730910772796495,5709671416650001301324402345093825744422083666,51428123552060286527310490396533852449718395614994853726035027,374785156793719442013101145,3070240004454149668973682400346,257528946742000473762339932,3763492480676610709049088318557,3763492480381408725489834433630,51428172663757707754015935038793041521990281769498934997458016,28272909920093716553776242871901684796063957498753963228800208436806851681,28272909920091306048627144788796566737912363675295340968946229409452694626,28272909920091306048627144788796566737911958027103267935537750464426974307,1383073708244919693518825412260563230989414,309522350535433719547337832,20771653705709708188323414859717738,309520579431856254428028012,3525804365175551058874964515951,309521760167585557207358576,85080895838114635599865756829499792498,2337456890013122232409830595700,3466348180898894686956422929526,577178715886279451109385750502753301634168,30830530401702795198851667574824182,3109856504005751019983640272122,421300193063269734657300908502477931492189347038994472799338536316,85080896402679367025142574303210151293,421299188138415007315421263049943759368491270341724511961154362771,8118206347258430104812908441384344190081375655,230707051869454204303182814810333265614283635372748429149928118732453554986445,126832543070192828013039700265913930167690245141593067736833372548637777783574145294179839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 73587528290157299464845624983525631276137804075545272315331473753294072213217883700097459379300963686307991901092727233616495397141397926085629008059345513311720504430961561694715857819857340999497705052879006764726685764286542324541500563132021072778518029378251334127526374370762745429595158351001607624625309842658275324152066893272654781447772441170238167030115203554341189192758603305317365233540104399385489716994772872924335435858466160982125495564547263908040650515029759547970650773274442151148107787321463595701387597936846372064057270337064070174162724419271756709128726418026352113074666489451249628661632060029492374001582662078805937067016763294397749873824604706627827007449093520448562066001115947846342465248679146039062649827317204460776749871161051544477410845748757089206823742372185361599112709490327277662053416204538908460803818938366165890492922897850792863301551974785423093489210635803000497722344947486289146756973272314728786843931367820123041921489395081128990865743576553317101008947726801990961350708852347917589968536431047629209634979999313970486180668607642555720342334704655846703001524139926217764234629129327943881803984002306556202449301470181922148943708402797221295501998333803865293782781924942991533198295472338909430465871006784920979356327576656231494633836061372106086802165870882714555391951976000429802316928580212053142029659725067663978260704125474065395936099854096176173452789474896789762738501429778759783547975602318605131083023194990974882908327886244809415382371945222869218738513099548844486722255381715759897670806950133148055643927938142433085044800648434718813864084036788917276742075594853923310133701946972565080575635647426322208395440375433921165775625678274280875441904938640300270727132820167010616294657178224085341328520541211076039168869834592272646092342144118992885208867446545881275661448628922860198694255505300725024003497686939405867362372330335922799736145586978430351367226658199619964609870702815312112053320652031925661342878021701630187687446481118993681212913421526398532249144929130881900732352131008407148836626153639312327782804341653744559058088652624028082003355084643779069057245929894200368023914380065365038806785719194834675412177990296309562347325506778882746704561303044662302911469407425635357360960133945233891670817603145842007982119480074297373223934273090211800956921810020602687054191789824697561875926272334452329495352078374296185700040332330823708839615108476958323211041597219720508320352204216000876335974412406154475192854806230583085427271725954821924337201545773265795960368986269296887922936857390851754860457048056194436473007076751507422681309488826329808308995124247738374134869117151089105053551836448084515894271308956315745366529704620777328995425504185227405453565431383525157754050832435239899786269889689753398156322953509533000504994290613695716816570668407646770876954846445555037811060629309412636226188840986356460912564686387960413671214349158428058462839944727407984755502241553392929574105550435690481234)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522645683396074307821087,229723357652873638582656549,3451289536271204234586423175749583696560769597024953921784385090395688,305894981537693609132596784,6277847113287672509482819619053650788524900797142961266248,421299188138415007315421203150942422964417569300086422102298893898,3763492480381156539303864475211,305885979526585640750292556,3179178727911263133164805332558,2535609513438380704522493206095,2416735833167915194939288624720,2535609513438380717724418383441,3451282953449383283092160918765199746339027071750741929575179865071186,24015403015424706445376282373135955,3451282951641308252111887101515517064251656941798438962961421807427161,3070244839271966386558696988250,2436557382677474330519436205659,2535592584787124941598610726493,2535592584787088910602568506974,28272909934907476419611291419872522956994708185435604723940874707860233824,2476149696628070683185024573026,2466271568626570575564973416035,302264220284781517201022564,327633951208138468296433255,3451291182378363301438962184921033991453773880731683896028474939580012,25962752079892577412450068075028077,2535607095438789189509510110830,421299188653489168836362388894108703821650285884877277584350813809,272040631477986096472170104,28272977359456712705098661966462044949883548289525945650196879781144075899,2941424122671004531685369847420,51428123576009914839528341395451053001414516079340699916738174,2248773312146818621128288048869790425095816,302267762492004611255803529,615300976753017211059428764651775691267723,285334093019179959473774220,85080490189924980418096507144166088333,16950254236503935526301952709224730419492757134,213351479155266679680882796648219745940,1272149491666300458289085926913464087531104615779212953,85080896432393562272676988942349213341,3070166259093691409269766528670,295005647204103770776641183,36749301299813494136483,284125314881608709078589095,24014927624686742370886763183382185,231611678065434054081452120903293081356278851928932694261072015918780564938411,2337449635720280714297320447660,257528356446190115056557741,16414045439516299805913073099222574590314290866,272040779520321841877622452,37783490022612004642487,459410703171492704633396921,264782501767774641478082235,2268154009510857614275298369213,3451291181574600016218916156470406937597581562593725205325803943141055,3070196483124643542324197760709,24015373314535170207209913720807111,25962128094038823589387852846210826,231611678321568363790793096088220680881539074970934065738146230902853471608663,206050948117094091949500404585345523550,91546230627,51428246223543669628891565695727711921048142858268885996838785,2535602259293131190783443771266,2535609513438380711118757666691,27894846130026611875718,3644650234838800546445638770568,2535602256193681843239114416010,2535573241531037015198573436811,3763492480380742148762907877260,6277847116577523255003962811445427652265290816982474858384,308312391481989175639515025,253908023169185270478725872963636600723,186096463075730926634090414880080928660,276871759855834540557344661,253907698650631610280138872415893888920,4549776740750834836536948293493531763521232794,33797822254624552361884,276871759909884328860098461,295005647150023189973278623,22717170368644487329768272528842657,2931567749578026543114636861347,37634727000954654072744,25962752021863400093087526422355882,362693684952237913229598636,304676020346983128644853678,307093871986212386994331568,227305210955804592599900082,37191897052389272592308,22717170333583424771511195684872118,247857539806734889492553657,162181069700055300785376177381485387708,2386996253282290156061313081278,555392667169343382335576779598782557102016,37192960029470452228036,30698553024673011179463,6277847115846772278440846879800716022803058706962332295113,421299188334688192162427155309210660557806820501481188077052665802,26861720371111921393611,3549205980934086604,51428172663757707754015935038793041521988363236057675166162893,3927605124642086862,51652612997558112591823,421299188530868573480778186707672131946960991595752222090044153808,33649959941898096779217,421299992196050133668563720886379929229360118221651314200148221906,37783489989615380242387,421299188138415007315421203150941692748154236268535949005287628756,27156868263103848161237,459410703171512495842435030,276876482798848542256013271,264782501767774642820325336,272041074776381591135363033,51428221703618304777774695375750040582976333495407868065914846,6277847113288609195227002037870023628836344896981292064735,272040041236183747312164832,309522645611327484350406625,51428123573016759441673163151217904446514382891797866658176994,302264662988605082016063459,243019918301084286475345897,2951402603913293970901254086634,3525804362961725590651708678123,2486073775323033812326495166444,421300193063305664579954354928686468318402663920589835310231494637,3525793483957514632296224038894,3451282949229895754894073485432963321102560039696111750309666943705071,2535602257226753569969767325680,3451292827079108285593932885390968345672061604394324043345009386495988,2971128636475674098945734385653,421299188359193153943567166779750479425771780175303175211064795126,3451282951440342919859149111927906764682678304063781852333410090262519,1267792054142494204109090365434,4090256657200985375872209494013,24015492193048044501874462109605886,8600633083084024112648552952438783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 25457673588389422707925560972881528750787021794020754620783087209374723606688825178928067989968337915201009343041700739799347369151455830190456092563284976092254036700251950099278398915713150139062685009581393753793749799118165970972525650888920025591273176033982257198284435400027888477610853091013356161518539799402005576243311467897751287762803340540210124744437194346539446209164996042830152962432833726778223511412900586968550097966492870091816079652615625662614632844274776135532835620791534980397592369424767642103360559711714388658553440820148138775203798714775099155457209287032112859521644612176504582608015819646880223410574633027087036909442723326174713176161412337430468755610080072526580748760776698186734848415571398753535937311022803413651342428042120745522538206814421191281644909226398840400495947921020272351369707065921692475302014516799651368972755671736923621734624353835235273494327527115585732900676709668420518708383802733109024164800748021053398150147364679817959751929862703978829869397245668616557571404967531388306068528552907273348626699266483866277318597189572435513276054533318922214380759243626493566266272812317464984897833800527583929997329787994919123341301922524261914345193496385576295980967340072876246530267789606635387630685264963079744466737111900656675309340195520354018553413753378802708359423852643408360186465081330469230359167643396148882122922227676910410497931150682774620662144013478300128866763251483802603903654784453307924785504092503963193330873682690002384845478257306197905934300410336318188517390331135753720560290882997900832455663421852226522881773698243614995070788206734195044980740538427825269921889446238647179314324215616899099974036215085106315325320245713296612561712104194522519931043181308657395896966235762597530072388702253871904753919234057408697678246170189318409866525386916271811689647444146695069409183143394541046764196255564542236307706065138163870413241419544261920890244754513043695922759909744085879998333133006687122966840070843383927336792857550251711530021251814778267803374210709268629181145979369344342409922434350835307748902907481910551987925859105276643679058301465224756888937300766142037229201122230805398892323088436751557532481379530166561679959558717154768416592279250489134203204570287677081620047946434567860527220821771906294756183134234981923317463482203358766438160490721126423168233361112127493436957372393000317271386906246717700528874429736277374478268935098089285023483205852749907557454259361928260335602650997923017585640271678782105610868425449138962833054879068484896392656433432515902401097517320661517272936663386282926947618377836958933286413594445776600988044526953887343791492340555759112743530350264994144006773356300587375794956094874103014348183368229968175746692913449124740190685149717247576452639894210013480820199352327184110550643885583264449338188967922205296447920417379403998034140403126515897809198557206786878885348834797930390401068965872378789855503186284169678341865913328578523570842124465594529964174006897472246065289602706345441665725843288090709986941999887861600924683935011815480237562988020544990827884162677852367799886000972467231396096485805321959836789605470790125558519564081749032552262317947599428455625422464601804044073252069734892354340657010966117578550412683716375503984141769409803363728977354933835540788103809188531325069945645580308)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [7789386226204146541703005213368320,231611678281143255540696430825419889348509438637679973486803729093112464973825,15091123008167146522075523541245954,28272909920096930429864760852452768716925164186297392249645805189761114115,85080896363065285472934564519535353860,253907698650631607918955630976775790597,57163132643667681455728475384666267654,70456386216586847059251190246918004743,85080733846238899944036504130804293648,696981374102783355927101626057038639702033,555392668548685893131951695983097139044370,15612209517943605191394862202922440310777487379,15612209523925131172426983630989572082039037972,14317775398827192630992840816747663542198673429,1053637458062697760418277394244034501544837821656932377,1137445807864647083870656279453923267145172274601893914,37339633152170874707997,276871612173769171545464862,231611678065430763072337478491208771401578853982073712807894946956688412155935,226095842306254599969644578,421299992196050133668563720886379929229360122206418355657807011876,2268132247813176961412035649573,2337514925536680037839022497832,3783299521305122785448399151161,2416735833167915199338140573754,6277847113287672509482820186961087048593681130429573537867,766338758946249085630226865594662724822563189534531663,3451282949229895754894073485416628437775581379253954429212469845336145,85075865770822369042751486915555172434,2535609513881102575485661978707,421299188261113439328105678349102215121114495043077625634215993430,1897368297116745556011455033955484119994539770699079287669447180150444754652667992,696982703574187846202461666431055875580128,5709682305685905030615137425024102322459287777,3451282949229895763873539545177687991688737475446926338255396077838618,281713808976379604833345820,15416364608281867225941056737026333,127329866580802805981150084755989342007548962255696255786828815163752904487380381368361248,20771415987368700022588562332885281,28272909920094520022804356850824287776853293277462698005299776158589821253,309521759915375181981065542,1897362866711820091462320181229846082283612199803284348635075063029593282088051026,127329866580802805981082683242611606447008996260182915060998288911654754959658695984980308,421299188604413393664771756635843280925932371967223721619711369557,3109858921414614328486222700886,37191987108970669973848,309521759915375181981065561,421299188310153288596306220319640286445010797739756100706616254813,28272909920095725422502969558119128872102094447316475984667347660148351327,70000501406165496204709901802154070088915488368319988006056435036825515700806058726321472758984417643,1043086765810419248301840216312681590267361319044504328942225340268844023669101457194723090800,10036348133989489350237345797988909972524540278,1225155440657154046444208679501475969507704,149555107502112133697378280161702846845,127330231009125602462569020620785243015231528650861390306478011695147920512411786680770945,1897362867705954694208919023800286052120457154459349613279466475596192879954141576,28272909934907476468603252395476337711579685507745484538869215451843699083,3109858921414632362678088966545,76738991798911685016038167299531282260972196413661281750098330,8544962702495183387272676361320061093532438055979703768636184284332427686835490320550520732033510,1897362867485098788071343254953168377629459493042015131512370488561502406604792303,34235695218029872554487379331765183999974713210484084319357868588972319223,5122906617464698450941038640901806114206679843567982451951769674785279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 62644415598469172019242036617446538722218825526883041466609988325718370543112691873665118728105652670484520744268797220151751013536069509333878707323981117462532547351267170513139546377963593354448328437609960002606052523663066574328276559811487505385709153095729412157440100768137191917436461291786723802906836469617738358151067376470240021969661611889792574746231734362125483949652034954834116686828661608917331167530817159308352365897599916858160414170419135990525432215053702443627978558006898326395055526548816212780639676415549813319044734098195225392440277580049462083301515931559692891709027340399681524248343870134833683985900803350660648731706434940713439380586305947167617534764959010239866470466585699612846280826597056033538818853501945982700189973254150104993033310038360202249356543388225558916915941456084710266515322980279362558859800124826389887859296532918830444070255171943732715475029844492582298987875284966476341007388367671782314228611493549248532282766759700716381221980047607247513586835177632304132770698224703216172388440526932763625080457936926692117474966755130491641481975111701818844109716890392925560023528877616704086037626699759201937767625138188123184127088570298010695552356694756722820557746118249960751372042607813201061559414464995828520052747916061520881345195493026287239733739252676807145567768924856210472919973786423169612957149597983936122935482663837097778891313071816924710383726226708248550179622533765828532898295767089631486069453859497814545828295811302018390617211342330641664992016108985737595102095846330987637371784336021573116480203631617908800569973364545364588825337109261744140788404460964700995155931810267604682142904377798318522476739678213697893054594006716450300853639603097339283191402986401648806047761248575408165496469833787619971672352468607886111845551344341211508910821885655665617456286241658623955563719074124807535863469380040854992811480929362224347126160666938808445331839956415628403255899593384659086475494950561216686739394000621314762628252343212765113413099916754555761889480764796075752635569033256712065685998687900867084322149049845548791037321533320133495024450577156382857351960294648120007177006530411641681231073474028008093266738949488865516561819501016200335520260230213625712237904383066904975943595916228102603761656346667387764029682436245914267357219273835730252702974802128753184352918830893268162839000878981229459115166054983504320097761176477317707045254067779257725538240275795000342543945443077717576332771774202037832746046104467491009365248341577922803300675438426346966277280279783273576951075176915681072101032893092393013718907930266674191697315217487954236587903664279853736847697768997057105090323720452235005085720921407326175472893201573958970914015320248555027333102583236847939421370569222104057638540688308978231083254610874203885594646344801945711120174601091630173490411279308103805663463919751661966108204472520726148132473527290914491609548337361681818913197462192872576635695243565863388792209402072559745233207738117439778142)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [307094018911444295491035848,309522350535497504376365806,461847149182795861154800368,24340129601038615233457584094716658,696982703574088819461061451322748981093107,696982703574088819461061451322750323270388,2416730997464690779602815689461,2139382856949714265776266060634,696982698705854903083654755735878830334811,70456791864816395907587973963235599196,3070244840157428127491186434924,696981373615975814878518632712514185765741,51428123552052613197683260977905777925386833263431527334421424,3109858921414632362679431144369,307094610036051128199586739,2228559270771673331353578808244,220049883060762597666366389,29517817299764519412662,51428221709610096115487402152174407107461168151155213612655544,421300193063314649162697301267340467835859363120672554135342851001,10385851542738602978499239236576212,430393531643407235837731798,305894244640800547561448408,25962752021863695295038106232693721,224881455133263923552756698,25680462072496139051996,3451282951038510305122484751924791777845754193108910888406925024994270,3070233967941727076852239115231,3451282953047182866441303427775315264609313271611321716409570793137124,374785747035486605189784550,295010370147117765495497703,461828554846755158048351209,3080127808732633588212000039914,691528875508913310793031386910261880497133,2535607095586795531661597352942,2525695107773648283055474549743,2525695110135119790055116448752,10385851611655196043942966307628017,3783299521305050719057461847027,7871280268180362225164398689557100546661639826718425555960,1842265156787323341012868408313,37783489987422799668220,51428221703618304777932589717071345493521947392388488391599102,3783299521304672297927547266047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1259740975078106988357912229534263448410269230555533679304895202473746000601786959419773673875642032385038812547628242215807682489275407225119765505431000960877394347039937981543305571759789898843470601516287712664959873332438483064181308193738547779042365904290243574124885758650948090777164294908792598848309970564274428201328207200003656317547272730980903419656531598290118084914079267534741532614948340055713707511674578373919132226672504184781847782576711170198546536376260418770548385891201185567717470467854766244403335522832100971608424888638013360900655572659983806483998190157159889428873470434966349673821026739463688159916047915027604418423642126363510968484016139812890257681573833607293127358314182431113257461599907735033392563123622786069855241605588571874257904496891200725771033416701972206912875286167760936448596857916262594475571715352983655239268042810121672049672016038842069287084199830145691954988257827039776282915313988995474456537563847349849220787469726837113693331564309326513302397191100490822943285278687546988837223280741579349838321708955995098126832405962611431655051482431745380929707074249299864542561563182537054403625655248353070698903077695540429162548898039060686329747670726814274220354278578544126492424332917716820984296455646724513862476241709432260248158500446235713687998991197852343743558967722018162268713117590322176120776808039073588429918741225338424852543029732977958915758779147005209074965737406307106865523232875027075761661422253448116737439929657118659021390813314365541124705756825757123423866417635276428665431498994359667246297290475481352866280994086399092932618132353575056108951925699054598939233143386772697928822163671490658714747421269268462167862043207722110583109134208591425392541075633619342678260323310179765160099964095182653934144343604336261908753674286343887557276610576272736606484394741911348912038923779189594461323221551384118898919497041509744602750372270035354838299411537877846239295642984037838735085502791731857741201151022960236964898901042655096406067381066221493153304507739223061933394272012421279522807956694350377077256038006611160068598887571754141045111744332992526383080789953901556692905836542052489787202835978191094199381549215435256705048778467225434196618058833107823026165609802013644961297140941652417530703982397049563139107964546265616083295163173582907306576239480883733214154826021460503156889884617314810101733999436323145068221519087927128491288188776877272299229008698681531326953204063440728374039525405098961522560619918782635968975953040594768394291961238287214578670796944294717086216907906468042612990651578316451203445428921064980859214352636555870187366786641933892037961676592589118490596980097230149768122678496175602417540036454390588716254729654636746986456809846361653004389558657137008330018071736757096867293378351672132295237830813955849537059095691215650948342427483644077234847991567133226176378846618636426751633540109944862864621731692525290155053331125397375109762389387644128)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [285340734711847580704875520,10142324031407546594694035724641283,308308849382854663074554892,2535573241530982873046192792589,30830530399283172329801207826523150,309522645611292308568744975,309518217924302857793676304,3763492480381246611295070233617,379621450331966117467989010,2505885649293406934004113482771,3451282951440391968695922880132441761230986726166500524751369509577748,295005647258153567937766421,302259054493771569484637206,25962752096817538851017276697388055,309522645737434879845344280,421299992196050132206749731558586722003501832185016498641263961114,3451282951038510263218309806400366562781226802355137106595227026891804,32322569069099636368414,220050179073383096072578079,421299188138415009142342954760112839917526998754290044001552999457,3179184780067605682460779095074,6277859094679567251857213357990488467905411025358812390443,28272909928325457552736478483815051099777913304388706018165684026656203820,6277862087834920505543066687790124852242555315988808901678,307100807313368986607199279,22433835009961551176753,307094019776269566512964659,231611678078922259357187922652683638415349222625132203232190949476271943623732,20203696714369596246749858442814519,4232920628522029533862181771214393995498980566285186048690255703516226,2941500285440398139889424540739,696967412583903371714232239643079863739462,114741705684016548300411384215042643276104031052877,116070898748993955215156303,150905753736704127701821282953430936052896224912470,2416716485041508486718147175516,2832519253416520878227651765342,5709671387402847277358333035455413774404756577,2535609513438380717723344643170,51428123608937181843925876341772363234882259892470270683030628,210650096470336542270531732825461177694904248393563250946416092270,696982703574168062137769316963768482571375,85080734143406172115689785660422923378,85080896432393562271902303833058976885,3451282951038510227298983798077148740039548897374977998592907867890806,227305653569578170133161079,494463942418609938515960952,33650122190237037896826,10385851605610567035968202602882172,304684285785520993186751613,3080149578991026780494838080643,33507808469383043726390169877914757,2030447760270347919835995940067,10385851615281973502786853831746788,3451292827280318876998507485698839176312474051858036539302386381137131,3842681952546502449131768653036,94229996781,146232605647891251157237260398805656815,1393966071762472687780312526587237726496023,20771713132875189750676890151986462,421299188236593509943188427518467084194282888770748601822566720803,309522645521213707139392804,3070273854377098878590574175533,6277847119135150962435378445640159816940020536281165768010,2535602259293131190792571594059,257528946850100063522170189,2535609513881156653861535982932,309522350427345129734841725,295005499630151179220690302,93547211785430796585721052929035724844053102437760,960924869463883328243811861555991990816799272730634637679268257326638874147329219604839513654760801772941,12132890419179621167658016521044547903598896526,421299992245125907378072798433271280383233966202659666676357047698,3451289536070214322528770841453244841052552280369144483086188596733336,85075865770817532749033080858889463194,421299992220605985667287985320994103584078319948848773772329919901,421299188432764913622535270259326073037041984247727652986810574238,2337458098053444077306006513056,291384329783294536016405923,421299992196041152740823774964906999503175242533766228809964889508,461828554846766162560099750,2179001772729515266772325410215,17039707665120274088873382851348301961787221416,2337458099824367543776212198825,51428197183689650923710855983518911071645768301275030354175403,224886916450593578097124781,17850382531872038398223483368842672,696982702600533162111968560114199327712693,2535607095586795531653274838454,421299188138415007315421263045956075381149821792526610434822022584,220051213172135061398169018,253902021709162212166837691,3070244840157428127488770418108,307093872184388361979372990,309522350283243135798519231,703349849378264901812869765707882617278446223730078872965598961103734354843414972164455282565268701423045,383170292933779820497694561782765244086701916571968985,1306841153458658967574555208856757248894428,17850679645947489401656219202364895,29856974723800339592247008747103713,29856974723799454220641849069544931,691528879971449522330355999681588249732581,3644650234838854613822638237159,3644650234838854561046080103913,231611678065387977945002842495404015231511937166166282234222555086411331151338,134471443490243762224105332146567265596027457283564,3109815400085126236027799643630,46773717399143044332078296709919941144360583570927,4558194811560863217,285341177433676756256204274,45749042318667342390772,29856974723799454220597860818658806,719039815007405454330424287144421186229879537064071372066477808992974270786877365990889225618495683896831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1889952056145471968284494771388501808999891034741698846707075897807325724051398016312832046140610558408953516825154731130027106961147940659913509129948463853672552468743084465286302196962016024891981133947692287011445453698938976787946578178165669257328049028345659050754702062486429277620878780554654722726885353571659652447084228779757960574994176586109397868391333179508699706076173966267162365911261660462828732644720956228049358172273059104508460043419430816993462296824574311953272815607267441876877667366796865390721129183189107696654058070667998739293593472599596109923269009574341914525490472553188992976482562968867357989436068275149676149411723568644900123117897549852849245741561116880723287780567702255754929903276255634507453753391156532641701988439787515073525777311825398545987190031318997256559632533098907335391835722920991200598523740879028246695228035831619487457436370710924212884179073660091286115471730933251247514282922152779092168062346977064192859706933527764189510677171884478251753266752431737772868791416424746236429923346388111803930097377973999994190253586382509057590409833498946743133815036664553861060944070425452392567186322109397872968936047679475026893847170982788962398635870103779594714768798740470012728780674446511973866321650633343917213472914706585881291132135288009607219730178548223390668259925795766656107138144217292672882986722723761473012639566724378638977366962353055802462459165114235516485195204801111964400480380693025703091624890569200678968677272893366442197183500598314371941115524396724743285363558321305665259808193191050684135300348448237837216576468240352214998381928660386488025523090661111615713182746997435403427026856951088016927716025043894059332932597859701302427587004197503235790957071671862829950228638809493699654098600374320207115490886193383691191675051794428055243306333285332329809379467022281869985369298733926519366041474713306012151250103375518364763582883727031726910760896108879140686810710531228052823242419207760358059659770660025679799411477423294294449216151667925021465457225371553000405415397313456570993813710931099558906263420484277704222017715244787879881308050667150975976858812481402130699071560432425407968319108002772199873718748917016427375230195334938393605039940642899614351312677808986029871937720154540444837645098876146035903090054276707400648019412671595910128631243367894121577745649832470998691469552872592699682093356942030085100790957570911980371942401585910761045056419473500120041697706482505803501629387067525034702697627444218121851844246952073923545305926002566755912431764244516779370239450133017354242601960729468855374152314899151715396816992116336987650404723428436431420476315922213959301394319411650651112883660615598808840530636615916118274861707749367715910426089376277275234685223047508814912582438458653319066688552464666111727152396664525736712381706648415127658260786304887870078515691115981516529354238631500726643660323012668688155961343177844021653581988712239704014690255888221747171294431457547764288732835034307777540701093092516671257597289610082545130744089054823776175408196238581911597447867218296563211505232475735150849554704020507772383078332504168495246341208265505317716083249801748647446498947568118961795037239260227063454608696160917395015798216982666854)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3783299521305122741461758977562,1897362866711658315325463285722354808344737340654758660789743982964352263882155547,85080896402679366139698865363563619868,2466271568626570575566047323677,4159633291181590822587773494814,183032922583417439018744987666131472429203998444164134996786688526970676121660335953585695,295010370147117773816505889,473917517606792294112372258,284459821729836256161151891792464782885,3451282952444850848994215445421291334113067931023852623418765700539947,309522350283243131771987501,25962128094038823589385652212344366,3109849250008075445639591142959,3525783811222792113366019253808,309522645683396082897757745,117291216078102665422525656852680589960493959259698,284124281611710407660217908,78429725772089539681106878219762542134,231611678065387977945002842495404015209747825173607716621813841153578521208375,640152700921501203011480695263821684799502922167079022122206635576,659898755609355675517340325454509890859295752554681980482389943865,666480773838640499685960202184739292879226696017216299935784379962,671417287510604117812425109732411344394224476804637677309742327355,651671232822749645306565479541723138334431646417034718949559019068,659898755609355675517340325454509890859345325745202618266302064189,666480773838640499685960202184739292879276269207736937719696500286,640152700921501203011480695263821684799552495357599659906118755903,646734719150786027180100571994051086819483438820133979359513192000,673062792067925323854580078914968694899157639479750619389178816065,653316737380070851348720448724280488839364809092147661028995507778,671417287510604117812425109732411344513075185860892762488293336643,231611678065387977945002842495404015231528555112578962196472755812129019405892,28272909920091305901489604796802247939774197002321431041577166611129968197,231611678065387977945002842495404015231536531454208383591334617407275487405638,231611678065387977945002842495404015209742507774777409739224048396307544548935,231611678065387977945002842495404015209742507206770888707839809711268665009736,85858135910432727272078828821763014804497830045211567748625571884954228793154623074634599935261222473,231611678065387977945002842495404015122630221843017163092600148893773540402763,28272909920091305901489604796802247939774196932984697517328329086217791052,127329866580802805097645631378534650592947928633914044725237700480553509453954646731335245,295009779797226828402894415,2337449635572706761707644036688,56377825827973983315537,14318896375058342937287865006267905098450173031250158513773504753645457547425070927092039492511315,28272909934907475782015315975505566460519363313682142119977656091020895828,1802649865276115912289163093589,24015492194255641885658020816922198,5709682299703242670097402973287401824896296536,295005647258153567938291289,51428221703618304777932589717071345476595510178257783181583963,25962752060549764244564007510255197,231611678065387977945002842495404015209747825173538362964361009309370462447199,24015492194255642137883793501070944,25962752079892577376419072032876130,25962752096824622490822376517248612,32765309057824266593894,703349849378264901812869765707882617278446224734415150627467883317460662556641598740832153679514223486567,1481088315787727312504174319048944838256233,31732093114755835897452,3070215825937757376390993782382,26861594019615182005872,274490611761449387114373338842778412660,31879288760580645824118,421299188138415007315421273931004132834093580294012367317856953975,421299188604413395492763884122187647063990839305431867918994679416,26861305789239030294137,309522645611279106643568251,2525669716493504679048043243133,1197918893760694118541687762760823757022849,696981374102753636903678039636835883296388,85080734054256348316190362540132574854,309522645341069726071629449,29856974723800044570495393638950538,10883787349875775530180547668575841328151340686,309521760167576760308508316,28272909954657348026751439661347782002181702778820467595212989363641427615,20690553698058232208897043009971873,374784271350003903954626210,696981374102545643634264981916586035652259,2535609513438434760912161187501,20447085561906633660997556066199224,19797474050411551790983690829244091,696981374102753636903678039636835883820732,222469064811362123680360125,421299188604392429519196794539461887463417086527497374139719919299,1306841153458589642932355227561362897938116,85080733578840224238141605506566137543,2466196609469649651459499435724,343791999310804835635602022168552918865968451730827456599176390872956070995755,3451292827079230918163006187187418763410537878944060660300620882028357,308312833789489383155115846,3179184781838457049551477843783,3451292827079230918163006187187418763410488358920357889177671913744221,1897362866711658315325463285722354077593891471226302217503529489676603525821966178,696967412583883564674636817351792330418026,231611678065387977945002893395489233519413530859533407457838999360478508951448,165503652862159829997147162319405754313,3451292827078862987518651197432376125112709715277197158992046839867338,15543196606819426267518282646785404603948690615465666933154043861978799035245330048992,77750869672367483301658988553712084415323290042518979844122049252515117687098043783272843681359152158442884015407385994233343143099310161814025641994239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11449820964600189448052736961135883302493502084649811771671927297476552620480548862129895618987145487541105098143242522499387364659563719811971421631916491692472595394038811694301931178825093561638466113403880868594192919553477594551488143897263021592638431623520317245174739440847808771414765583286311023009194930844096196567200632678018483887842293400452320601513373299051666601899914924394210925947461620539295910186804144988285174266165751731384144791999779779141464283045390985088676524781236303860944192613863169436663717806836903457218545183321726131785322394026314660854035006428645405664722385890018947208564186035063633738622882478146333576845540147232677375915087514260443882817784374482832646859883465620104618945642220880375932458326507835138049951192329035146327839173172442252959797199239566338651967765084946903635917252612583906330865334755584984920331200422683878354814079008533719919639795270394100487364170816211989929268737915793942640271106080839931221345396854687303594591776646553915711015872123794706777045649005602860265728943700965588488629744675239100011298779045971223169509295925154990204992680986266987829631730363037122716527320120668650633394690189627854357845885276249468967119731718109945643175596256476794548647640883923323912333814414974447009671564427979020705143234988201775465599238902956784292174563679639315300522748987404373791639895106520504855215756137544337777714177217016827180949778570574192154088397908560389819818902457041516922611097649419179046139156263013090402933570304866432403970508979648367935997621206493112514281441162094791003721957313398578868587391971155903723543207865894435937118449892954641691065173361570096194545884005338238505908000676612711278155035700874897650382820502824511340352668785229159524376185545976351466752667078775392967977319695270310550040148721007903642840816747300765619084561661188043665398949591472019748794115006277683642510764571033363374514239569640832759227071779896457308183104429527849800857726715751612459110187090641096398200762524659214200318789348992283335284117016718714112905576417758836657949894152174631207605979357744372205933846794155326446004480350417200347305749932540465691668963399308363894049612671213840510089663524604147331030102627184123757299684980904430263818201443453301441967528462445473849590041759198149011223406028730132736479259153599918597305414563782142339265822935693662706118736708597538378529252311196320875651400581875123439735871114660324232847621290187600860496878824651808868587360089447193518231399824402364171292508555353118022856772651617935743298663977271883603559931071699236725826004132285883124045597678814789875067908245159349388468792858613899255132117250747596011834567824277370260323460488266494883085355995092384000618565942080570920324149646711461587963399512974124620175527587468986967591837296618675469582563273591790246248435717790717483325695895796494519803478183277148838102707254669347062167752339794433518151010358758427391247635630891223159637034650888088224069624397008736452415028466989562118604960561550430860466981913852096531993039701947093920787138328800960343684803032069745744538679730139909372698975448397549688496099066437240956553053439102555201773535406620585)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421300393930570180439820091209401704517881879751020225941617289263,25962752060549764262578406019606576,3763492480381408787072150284337,22717170333583424789534391629162546,3763492480381246578311063054388,257527913670236370182449205,162180501713348564617873144020632086585,653316737380070851348720448724280488839364811748785102995367012419,29856974723799454256633254908504132,231611678065387979551965478531201483559729935365841400173639982509197396060235,304671740017608549830273100,1604554069186609381551642028109,28272909920091306024092249992533031053287308401642887605586538510582851662,3451282951038510227298983798077148739958419258960371316897118862747727,1263089635193962176291533972445192994502503355290696063614957840344246777871830700958621149267,3451282949229895754894073485416629767490374804116242776413100244772955,421299188408253965896554657356804310880783892997200305622491637854,29856974740727514964432610873616479,1897362866711658315325463285722349692598210619037867120294622835710999564644460640,473913090099949039000692833,467946024591570787109665334419762016093612808459806930787034624660525163348252337418355313274134583834921045450434662,85080734143402544896157597950016792681,3525793483219698919139366250603,2773165826211092256276739270764,10385851600766894692003453246679150,24015492156778941603716304573048985,15543196604101904919146195236637530594344682480408647272310233522815546798017776756952,275657519914511885409757477,304676167740719142908242215,168826154864908128775745931917418998057,15543196604101904919146195236637530589958616445471315050261209773743460893311153416543,15543196604101904919146195236637530594344682605641198524596908688034603201924585171327,301049243086313020036262282,304676167236186240122661367,421299188506345651670411018088594535488375594733016299222118738430,14006403421800830655049917016126188904807737855]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 969458402431515789787531211079959955845911771031511709766331935913204051598849109612069279779165237383880830223783801633196479651625094234682830203158619848216563959562296900691131656442595202241203395205088010381939809015918894560827104001907119175105588002820142332271931429118865267744071299608041500089332343249919958195645608125815466263525764573647600529956045682494045298265272301755292187409319330910520211388243697940385637012238532777210989407571694671691996290258914793265544913001388928446339992795953052924411360639491588547574271202410031189478641693169082783994157459845010861831481971019248426339344515359037345915928335013793244752967423684679328274919378515790592075284111320084259283042729972206338006518200396576381361578224323067147848802453471764603040850271702911463976872363551195694224696270357340095206812884620401376054069388216172612547907445524215002260314952349678623420660526001738082701063992804391525064700654070325626321489641118766699168189336080194141009708261227899719012476064036223587237386352927803490237865318467602902700210164315536457557259370834080236849068489114882832000326024016431545340422926318109830145713841985207225561865444816785553932762788904880508443866145862743156176032894308618948818650666516892967606909689840981703359397974877584290822791139336676734724559359392014341872755662932295786990271056270470250769050209188953881127361887074438448213075757638047126854830045047159758682771718639644303334942647256631745956457571593187078012245048074970865875652184069133576787767331438928554277565722167987161906957333026515756328953251623110080123391193853481114871484985995701181647097063904487767010620477325631062431580871094402084025736682357453084850809048369293926745970373089223929841153065754530966234907342914516136890735306873104383277804742894698696456960187288023507190956605300474753670682974261319390575765066050022445296335003766531196242820864035227420410888353805952500974536204110589789963284182128689455960002616804177872938585093133962628530700076743766319757575000859624789669437759962295487648873377901348233385549398510594809478354952893478188769235270122691450670484295360411936672068339103185177758145773641001839024426809479398329715284145947829573969712975413877656626607603957350389242123693502177623308602001930960402541082194138072363987992878358006747469390427441149443094064981801241970554241364584597767823421553135450848529594230802898927277492826827995318373082961830782217486380287258157247049087133702238790758482777867612828247186293154494343598696324895957878455238056380952172144956512652330891639550641974205975095412038095143181789607778403065280740237239441926075808908339596283164074567689701127775360545069109849971884761045441760474798464897746312942120504319594096864528604825595448383327125682402913893017445787936000694280522575531958935059233816417355785352999739968584049231879293418410831712849257799121684)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1897367392490859600732178527979097410752945543258995060641780188009984598555798066,15543196604101904919146195236637530589958616445471315050261209773743568986302501300787,231612230528669384855002261716563789807885648490658715485980057115971716164190,51428123596966021932423219981517887626813424198003773477792462,85080896432389933723555995882995460823,231611678105882201604817549091725283162851451949397207202369088511950495820505,301055737187011458352425690,10385851615274890025139938101013211,4107749086650346207,421299188138415007315421219487819267418211397213575695639459965664,37487135018548069378786,307094609675629017053276900,116986263029307291246060154489382939369,22716853391916786698027702912461549,256317953139404413196348142,3451282951440244738363365991553309196905985306685502927155817572772593,72450228210301701258760147431847209715,421299188408233000288273812238963426893179336327952809201637829370,206047540553361057245848460719685937917,37635303532075701676800,51428123579003070505134027462221261326357944415985872940608257,2248670961509706490331322045985120718826247,309522645521220304209160968,31436512846421143694089,1862055270683437321935680580362,6277847117308273915771749798044017358022314034235943725835,51428246223543668781408802307999463952769552837022112451701516,28272909938198484896672694202804725274608336332788898225765788694151998222,421299188530865581787238780782177997638958239477196456796571872018,309522350085040767702575891,309522350373315124319398676,309522350157142342205614869,309522350265228733262506774,51428221703615016086880264741604159966019532033090189260008215,51428221709610096115487402152174407107459249419450015181744920,6277847117308273915771749798044017358022314034235943725849,309522350517430324744301338,6277847116577523255003962811445410723024099529479375072027,31436620998791220079388,34831578539479455083293,308310325320560923475389214,499298908349729660140628767,247857392611126455057885984,305890112173789270858410785,6277847120231589580557357951876509183945480246390770936610,2535609513881066546688106081059,301054999191141112865401636,285334092911086967051561765,28272909946428620061111187753646362795202091222224226658402600447301167910,3451282949230582327863985091574441322297661993331015472968935249586983,3451282951038510311108795458432170130726917622246201815676291638405928,10385831793732464394066206095878953,2228549596708515042955090209578,10385802025136883935279261779667755,85080896432389934166926411584543107884,2228556856757407233812298640174,85080734083981422714662919032020445999,10385831768339709429784969992776496,28272909920091305901489604796802247934456798172014546385622926112407563057,34724099332255402363421858569464626,9573941134288273868821874663762739,28272909920091305901489604796802247950408670065129194697797974769210272564,10385831735697826784416854743264053,85080896432375420562882314982115388214,85080895838114635157125884663571360567,85080896432375420562882314983457565496,28272909920091305901489604796802313291933223696270884243656282885352270650,257528356446190115056692027,85080896313541645765621162123046726460,33797804233626825141055,51428221703621958531868019309894351450471005427469162122619713,10385851615282417269506126032317251,4090226434055945436083524840261,28272909934907476419599314413865393226784608411547198628183789019753392967,10304583244158525925768669290605385,10385623761771669292130675460713291,28272909920091305901489604796802247950408020899264024500468713577255316301,10385623761771374396451268792036175,85075865770806650350441064556095122257,2248670961509706489121953486469736703077203,3138931043004044030167635030884277595882137088229775289175,302264220266747311642553176,309522645611285702908029785,2466237717670549623838492699483,295005499630151183516183388,3451282949229895739927930986872474163526652115876024827281254103952230,147223221173900947982912291646695606158416785177406083235576742209537212629815877203372903,3451282952444801794159073136181044229239679025889761493531400112221040,421299188604440332062594184359112155414192982827279536836853410675,51428123552052613197683259649164579792510028470395428679232378,309519988901836724865346428,28272909934907476076284394664559608637294305659111167299530881490127989634,28272909934907476468681080281113535983998868575796552857971349348217564035,3783299521305032704646066973573,13784834427444152812034734360637643945403455777516899354781117557058841735047133417742246507064206,1897362866711658315325463285722349692776747270325497661415285196622788512744418191,85080896402679373814427116549086620561,421299188506354635522670781905500986815402627106401450526934084498,28272909954657348051250413669878485805689593016895009959223100953289075605,15543196621295204875917150000866531572342099849420935065271498371158109555218676231071,303466651949645713753877408,189996297810794800765388866404771199480137156667001809534524669169811819173552383714962340,3525783811222792113367361432485,26861197702846362201086,28272977359456712018432893275858476262590110671665802727698087564914502655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16792756130491070534651055052086788189236209441330945803924493428699235686259839741911401009231533874791606422916567062495174521730786366589918448240551914289789830978818521340596184227289919434314276769709951848076101654954726694537380015738887501909625248759315345551066418013555396047439592971155170913737185522292919082611609717048257991687512836016801247733242170613013091465133452873950083217702980651023951506658162315624602421018132387023320944027928842137941844351980743540670071964767174954526341288339475920297814072413532441675092301517184317729058240063443791992222171548917877214280813685481092126140067770554535259984354651762199701433101972655221141375451018234568592098376742657616155940252346664445021467525305137742475741441454117683087415604218951956222148743157375522957488780841681066828788034531651215796422826837223853711354358906762664068534701315987272146859018372803243125963923540267082154504928238418813023922354176103998800815818121318742259344198563172289791766282944732434253480007191190652145798073020996629081208930281484032222889384377139539687635989567422947348251427292422931727971972114029862295996134594927685449619383457822829544181101545319853504866697172776532349653984800958932177973845433838783982057880229393030502475414724744923316041809537377975368094243227804597037738452869695048264130544628570564948455016115230939978268940058892635008949534749785295601440708080125851548352447117085846343131424415550665715834530263150340082735461211102727840170912064626957854776430708993321317414877995866108307532761184386841596408157997750915796160097561073307771395877793635631713042524088605439665046119014117810980032299214527860659420967613692179999469032160040149282703178724224876961748343643555801580315755988309411480710079173825532375928275797248946876002587787779077897090797922465658624754438390604823562785092133709177813876068282435030369441016310736479750495520021609980607676295126894082811504754338314557552869368448731054725161711823780549010217950572755415373451446648585101971606176600047587602663105197810754212975662382960412594728701697236313329771424155962040125561800556831590233879328439276463582211242049278384931601295294437924922419646214877988925797949361048096736565766433157904843582236956737003566914483638272182312642496847637063891426243923527957590344902059400156708987225048817964259524983257338873485857409855902350121179752736803812371611781546567966682086412914093415138978000447819441749671373697068764176669898089031644801909754606427456807626872647115566100146994457326071030947140322998587466288798742845417203265555150871915756590202610989573545653479773665759286455329345534824288087733076247270421184081366043985951416637298095315535316409465030403863566141489622453082146712006711302074433384270710996058944913670716442489379534281356499860821656733397238070383714628275916096973772195368536838920030772600393879747971917058587593607471678645327924812530617524884903928893021670095027832644361733937070307613788881407458901036131299672419097194614506407998208792474048884094814785481371590664440529965081457116326138433439156818665027896741478711525494317923649232411689834558431817039245044114668052480167177717277085855672900)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696981374102704119302106624425839918328853,309522645611318701143829561,10347393257869764808166762406751937785512499786455520871604894757929754998028113733571925915774012,2476177510334555939558418132081,29856974723800044444341829394279538,26860891458071701007503,309522645665335493895433361,1862080658273259230326254087315,165504139649903510538813032191514422442,51428123552052613197683259648677782119918778704318006887230694,421299188359193147365516328341266224499902479312964584143592926441,286548627387671304760995051,421299188506312721116053977743885850354273114226284061445300989164,85080734004733911041550745019358293231,231611678065387977945002842495404015231536532022155476246983056212968131996912,3451282952243713841314267495185574594124657723215552310395418390605047,3451291181574698083958716748215171380688623959113223345975847520873725,2060145022143683495989250403583,6277847113287672509482819781332737078874800648991882390901,3451291181574305666314070588745576327619517963434059670845667623087478,28272909934907476076284394664827250261407190560566093497633866989916433784,2466248598592465264361053760889,28272977359459123234686861084647605286737153512932660395456245192681893375]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16719699061843630631145671429032086745436643047469245529858113244680982243617908094088084551462377897956169555001809475530072853560009419076122033696742870426563877517589283364152491430104984787540911883221581562055448218459427097785963352265104374667152176198931985245390343638651623915017613321652378504590855534238756934582446737009773339122754409873786343805189494167108653067483062984196589754447236939529634526069662458996631832343026702552902307327198907723113073647225408388246868094063512997988858206879619732034894860030642644291337059140636192590979133826959183765877690555133506565213090007905492717572514633454692934317809739781552149599353182345810045553416888340740043762413172571244938602765904648680084744887064590676086704760480014640582947375324635225061896336385322024017681514491799646726399979863824764668533615801071421360348579238875172561622287090234114984946230449682651373238915898382289119595165428337168137711549575301530472769000358326707424182378115368891327395970765237492586023576744224707989169489274978621317992534756787064309342568793903328352510756694705759218515881574736222722314782137385548232192286630516644074972214968508881118729276178113682384129965362859852729521240217489452024830645080094518701184433083137410023601449057192741582140903221366610786062818547697378775611254567579548917104658834194170067403726342338050472551034678947605642678604415432428559337758732843368013663245416624075679781472232608107516967786731110151374652624601986083211893658200593190987259891393859215594102166413674215169624849700665072305203164938410723045756537346530792532695904109321173668638000765828073732762455709996302006082689875712462270639467343711366534083191822153823023172895978761849774540855921037629557851747840276706768908531853461942068908357830165543087591214042096631688275280755933795483886635612622766354099749130799540552025745732403126077497773734592932425180803681696159882550616006814526218867963583744608907171356787382314511361657922905903950771060999623592045756087707853160080405552015399631097383185315670993321702098354983914766301503565049246936421879012892949480052447203734941172069315484696410340238805818961326804929096723510057553296539162972598570659594472159331400656101407286627481453133759116959019690506231576672854605687239192986460103177610776882592591043593950179391477572897256568090869949187715089089938077904184257929546037240525682531065872155745997841844686320993347098638219404783912679235123987408809096502088433974867906438208892005784358233991552209473332154012210799950040020049550763784241256032439611038887175001996335880470961122920924649782861217414298383135185977950862996408402704442885687081678863493185982218635379107301459060098014495517360926662134844923267153718606172245558339853905079758940112839847084623574449022481335117420068409986524350828243586309773976716308176040089859721446333121078824)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10385831787687245000189298854505986,309522350427358332196892203,3109852884902137712962876288556,3451289536069748428928070784031359514105345017522873647159288511376942,25962128096456822802554303682227760,205412468221857837915737188832738410233724524070269907046815533691737524542363433647779383,183032922583417439018744987666131472429203998310397783406228328771988715228036464649743930,3451282949229895739927930273047158713497059378843350104533758836518579,212697088096018671608212570949981580980,3451292827079083765658701292503119276121482745275154529396967198731962,85080895838114635157125884663303548604,10385851600766451952113692179738342,13874435973048226756009230633053927,766338758946249085630227024088468881248191102626082603,295011107998866309462503212,307100955878227854523051823,3451282950636873894732113134714898954962971730528764676094612382986032,231611678065434054081452105937150225967532964250849466875920223332095745109809,276871759909884330202279730,220049883060769193393958714,10385851615281973592885236000534331,6277847114750646050443999000392232483020864736572638277445,3525793483662492838916586090311,336095397918854265183121225,167502200929530090801243688399400021835,166173459780896683451999504693614686028,309521760131525973862297423,421299188604404414198355140088994381635932268320038830519740575568,295005499630151179220856666,224887063646023873126510433,220049884628039459394695010,253903155925727317498930467992174473072,15416493386689754300513593473183603,275661947133089575702146988,42186924962765500174467540439279648201472806615765270808808645009199116208,1897362866711658315325463285722349692062992741584697616375615462721261903030661043,2525695110135119783458046685109,24340010752750362510993420037795766,224882634860178119077441463,2228543553112470649139099873209,609280570206797124969457189924007957408605966840798867312044998239527376706927918354956923254064892030911,2080014525801965721247528984259043729518528,3783299521305122776650426036163,24339961177118580614634365438308292,274495966981185901733040030688575139791,766338758946249085630226885436762349731424422052802512,5709682303027043301730011855023843929941487571,309522350157131355680288724,421299188138415007315421203150941692777862378769179714448609783765,20447154954256502023191889649479639,20447115340175244891023092877504472,1383031172137163905882826822793440141946842,46773717306586240691852218624334817233959721381863,421299992196014202283784101929500811107577101247961290228712648686,199392961962955412395102782254962552815,37339579102378276302833,231611678065387977945002842495404595089029301169768889015476220574939944890354,301058836564314606005334003,14006555826428095419675884380261923514299494388,1638841090027471652714579095282313921343480,309522349724715409822101498,302259497341767516307959803,1328619227943772030292357298115928788185084,32912919032622482010109,3451289536070214355465538587633659929431078246846107299367070901514239]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1080625421116472183463446638589256233025330228410136622008018267200637268088171577370739634678763782467349652411836990958380612223939145209650734389868453087668948591825308913059912744536189696641768585826947680895078672690945228977075002764940756671130985154312365264461535964460651818880791297261633047483108556819821726379767951114381825541841656362228565334827990487003012104686385516066271105878177565521684852170957661647175860215693710887567193654249805035780237438170267639166772759401369345857484566980692168876703813896243904624901468799996004074394788326342767375592092333387531729371275439226388040682289719291394267266127869565282851883659834166285363257774017380743967708308049959277054773573172977666786890597295720891388615015743650536253750727611760831948295414483264988216875560680748665955617891507119113849250034597711372481171067794608586326255317588275750894521321493614692513537493146370389151966216670155132807220909172794733646446543253804879977064003140010412151647089881739413038076773933700378350603665066795072207766266583995947692666178961308459385195926217254177817143701867218383598773150918179557087488284650710232922155456908966601120583767455917641340126391568251732608003341735487398435711834407474801249308225092935521314174585275070643124532279873231468319774569350601926310120804896144541340625071086901167219888188026898843034590983186743798485109688476848723285843790739338295133624620488759245904886935949920572723115341019101794885617429852546898137658685666684495536768019087160529508312917485691675822250319826770484675698369706431646118402327124310676478671052509655875202834341516818370321043815514287064944686209995175607258000114878563714368742404754775913149192528629364760330644677404308446475072564409297828065476144337368256315850581589576030661138987618152537475512903370221045203871108101156173225567636646427132969302109363270420383158343861637462214930665957826700878893976947450689284687536491640280321887571326500416799491631210239525468009132646355847309287622721916725184758381822086033913586549866890838787482038142882574897202350054541483453255522388276847456029501670153270494573723246642369473206552173286038903109943385304398949087321092904337794481466992567163703253750325648149653617421323619182448781312187584472853646832079509335102955422870982224269930578175190278577388168934216218146089426553617377525596901130631889613786404486649633364968980803110855601436882528897563884834056646971481828157759238012553961304056829211911576953592379781403169572393125874659184750964189359861081113637381307497513457189431792367625396571205655218161648576022171352807188623100771156795570482158909807941365900101432471550566287045078842476670119398091664514308598714441060514445271027542570433912104469447172158904926158679681617250420186485243072655825025270601586947404836191238945655541558777108335813011405557514668487215425741477983900575386462665527215752391736470098542539630403202608815510120448909569920707700719728308100266432396664910287189241215256616626770325397135086508928688382144954810200949835880385325762734550857177)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [73112326971500470408255107627605504004,3451282949229895751900918132075817670279639017431745176668670795231300,6277847119135150962435378445659971696075770178400102428744,421299188138415007315421186817388648321805730856755283442659536971,6277859094679567251859207605642271106469015174126849273936,24340010744287881575528233358897234,3763492480381246631096749011027,51428123552052613420696161470064825747092183622784083203240023,25475944480814817207829395441791066,231611678078922259156590410284398875152339649977398172956282701384313654784091,170160981320802880477821166983538061407,276877220794718876200480864,1897366487975913980685945190839748847176773621070091219351388932906539455677247589,114733454310287781233566183637665365503833002553448,421300393979636972125641683923794365673884596753408112374565875817,2535609513880724191750686421098,379619974628471217819824235,388082455365773622042767468,2476164204180808097878546821229,20690553701682943596173550993977455,19797969280834093634738913020620912,391706724625896229824508017,1017791214227927064858658581561290757905919002899263605,3525789855851890149130914541687,92966700765977516026289461059895284223795080565075253565810336064540608425475915950081361247404699773,29856974723799454148540266781782143,11240904201946077245576854656297719891614707841,3179143669062061910571241386116,2971186667128732985183248461958,1377612574131652851494290345598026775310478,18256278320419099347183525222592656,3451282952444899906810456254761247371332317118678013976385757881086100,2535607095438789152135241969887,36749283285416058597666,421299188138474874076285075207935318863417156874455248111224009033,3451282949229895754894073485400290896317050440624564299486506345869704,37634745028551598256540,3451282949229895754894073485416629102227240734076361443967942201225692,127329866580799187147010192465356715324248263332027725178581659193361668824725920869396991]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1240173691589594982667088760366354392760067980554997191096574456160610637101148011313897577848984114100494569868350277640931790811902317126480829866052360572014146471344245688826279661920078705049178313993185825882072402869840742214742784299970239975859979971061662511983582754649236117145004945519122797142798711650650907411315576148733188966530754491163932241861914774943446932499678750677311615042865199694727073424388444934614715829481224633101365364357560038476362807373395717504944138840752240343620948015601537903010100313818605958188272101073538911228972050274671494918908812351069273687115349820053985053360431676135222540581125217776844106720401469227045220390408057128920833933340072625071292234824704213573057235713058066918450911846845012440583712041886414707887003920931532960095254184465622756178894135276447836677641268034899469856506949250306871800603595509741528998383719468734730073708667467784088914768617911344785644722192691173667646198589070683175480798950230049909714582231606770674251823536792033353201418831575880335981389957299354919663801502327146756177204901373008888617474902334051030396973601874532236836858607530587560619554535063051415142900801970265897887700512354557345408481990549347030854869587761929818543843282305850282740991485681833974365822493582002499732361523252134028846630232957505993463313859945288949821740887203702553858739672302146302446229485144031619555017696029111267959370598490957822073897939405155509270748813357586735540870288524956275076684054265022384491796105087636970449587950757945518563777784570881559388096168337003068224828748944007651520637236518850955643671618458246007414653711052651088135163506642661690240306713238168008340560537636193299339937893855135949713573382281952651156053123642598529191831030436874362527950126840818035496715701992943838039276929373057801887293171471131448556449662576520427622326857086403105096318917231017230638347790287197434112412148519246611922942433822888059674843331400770934763499998529780145605984095579266142364098677575656331329583362602795619491924285136986530946446976647466417265539901838830814252121524303775913382785713423177097207766140582382464034430484872562413949008349959539083755842024665277270899705818046025833404852002235302877283994158200859332379397556793840108403222804025539940777926077219279693262781172589099407281248627095177063632909263212668090718889505014282953803358706374374624671588965969247246195430178581513169018961253597495096724263488818391999719102416311835194874362172447254155824911307249838961489969805460316841960527838379794542724172840998867339089422278385625594499065296014196769659798564777023353083026339880198071147194506416257904303791935428598964453437948783552113916959212061578352835414045913324205364983473797344894788445516338656371194526880146194742769362747244638922471458538758483417561085003847571983092772387873747543211787313538676299975621206213773968644271689)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [227305653569562776970375747,15254224195458713541794656292778564,6277847113287672509482819700183256558886690912913354699430,308303831273901293109588650,3109856503562993133414639055532,2495990595001978371718526415535,991016576467242102102880978314696284484272,51428123564037292445226350110127414954581865050362567403549564,3451282949229895739927930942287315323882511013657358890029869391721370,51428123614927877055220016846241134604394039537267566752084891,6277859094679567251853890206782236733694893651422562530222,30830530399284500837738257286869936,421299992196041152740823774962248462292835313352729539103904019378,28272990839433260597886747329711011273539226118506131676285713792244167615,51428197183686361072965334840407648917481630892665061403571188,421300393930573174691299572896755374307276964790019527938860692478,308309292158652228169577471]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45411335477744511783443459103320518763378633922213830073224057973699801253921952302907258192130288752272100317574221546258896153290073053747428672849631654141202932630376986512829154282500764880107016777306752557609605422909293740647806037203967941497636555207473167388904840576244776268919613480104570350602822414748604503957714382354350782306177591957160832621190996567546474019956320128334696626578091315645719554458827826167335376180428410749102339332320905365692171034385700625871444130642985511402958592568788465364461864791224814486611872054673449557782236460408465500879141151571768304884424340895585348898846058910885748247935846942413555069532163456586894784916586143294991949380694153236394430810464185584021192270434750318217218095166567731718304840433468049242423888791178130967565121734951623459519539443632342204997059114492049941020996742698719425499797451771899112003529251302727281903021930735587694313720758121554936794176100037816909739405203375460478883183252249156437453236771442054085011603232240750552622460222980481855903839477260426939321555105966722442639266331332587499292482154682921878688995200034260163106559489430865031427765339989040174225756451016464419112435002902179111399143606588737692794752667295078590749957647057333021031750465520492160503663988374116975106204504874165319223920068313612563065671225946463245902653963878151415043596469787912467406043298197207238801566483756382967950454410979483351373196725077260754408278600446715114244771315735418131247712577897852936168090254616007932772412098963862281939182767701486029437771045915401551869911456576481484046002007978983530181891310061978700575713389193947314888231942290319092174474760608519850273778152979526672028232939870092789205907292360534048323672137271506025618602033898787112144180527646066201520490085661518153563782476251066187766870169994402281963256459281563658838289517770704639799385587558246733193869545947289936624114099003404606487713551569542655865015769180808510824437629819719717188302978428560791522475183215468976755808827118119848910947244076839795494793076364306400274386906189294963829185236765626167576009009198868756485480203191270937977901810669584752883985540312233746114189877089259894482714268260167926002335645997495693066968479585185232243858446544335877277920146116205423620151633028268254502477936555977068613010590699968447926532568541307433186940586563702839618651187678727539611297680290629576972270439748340667634990264203612845605131710925982451043327586750177457040149512989518845155201842743069240601562268547439500471699777440534461299194493928592736387204739510092318601553851280378074897831360968499462132537219342361771098850462614364855188266565893492937412138008787985015210506778086361440281510952844342101416444742398261838399619891741749789124153694436238366321807731990205)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [23204007592447390921342438517290051,231612120114247312095452308771284011866922962678334482629425930966519053071428,2535607091896960275367265743992,1137533503806243035861737651977435468490087391418660112,766338758946249085630227014182526435410973008072062230,208698694095027766174269825507474257175,6277847114750646050442669691029105318791171477313368143129,51428270755453714530372910434722759347306501837643966158517530,353934872533978302905974837154210313352475,24015403004543193405104728184108316,1611755414727234872059421899379363935597854,309522645665315703492359455,231611678065387977945002842495404595154371491554560398587866722670066992985377,3070159005391055660314035696930,231612009672786287556961063797797432284758429760587476237972147191222752130340,696982703574049205384822085774369082193195,257528799168047884085933356,231612120127727283419987217540734708141139600283044499441253710099096423150894,6277859094679745837491214407220572404902615673171369833775,231611678281141608429127406787145233268343287039424580050995372567881493820727,6277859094679567251857213357990469120812382244655005480248,212686865038518680231740483573186868538,766338758946249085630226885436762349731424418563142971,51428270743472322635657759295762970146015631485475700094580034,3763492480381246622286159459651,93547211785430796585721052929035724844053102310876,10385831793729217767115830553130466,309522645737393087933494755,51428221703616477900728032411716283853673059023630803970340328,6277859094679567251853890206633648867918197926919891367403,10385376173763369764460298434426352,20608195903425058553630601795614194,3654553757219497260254886770170,304684285785520988619191803,290177175950145438522717692,6277847114750646050442669691108338316123000236349156799997,6277847113287672547598433290849822909076211156735749305854,6277847113287672509482819456873604538644152982752713815551]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2094601587654832082311068317026433394635639290750951451879294766073128691536649979809310652797641896975420416521087240582379401519674324489397661870471643444287576546348666513204332340975885507770597299506578695774545782449182706239166873410310974901149348198376864603615690457229101948029246515726869405436102519711984475008866067027113524083754146276202345746122275650442951930032084639732463608124051904064442403014619808328997778523814622146310447696895687191262853573880341823285544670108434940284687707188636562682457357448858546229422364469969433976358666537894668285028741061485120656323812179853046386305542535523983613877309113433535938961094063346294441182244166814415797829840035979275095385444392003503444513644548844849736057256649474550762117935349739045048345319139884649270602889736209434317081347308970955315260362792437335874434420703638524472194271343953266345350001186668461166396686469312733640525146339599641995948654759140276217693474930719616618141066219189265369118497111194289805772432959030380665497218486395848208065971085351918028280447090844196112770785531610025941317777147919593388667436604628231858199139167421777248882356717158417102147217309610152115641067111835345625099136197154738159528852292921156701163653926202997871983188947369080395100721217121702072892796683595809947467100050713235861166408294155414985955813288778265151149274391026966979319653113631907897423229054064015711611513800136140016428112772081168189220143941559938543346800260868393818991604046613238717555638868489976031829579951413175672829482924519517607376293727435960418585447835023075899924770460771566202319809678383394859278653413491814967675731316776684174685212112516006629266945085029445798574825276262073409625527470381258181030641946528849459391079267745792077710556225614112152688682911376004126666656522497202114061563866689285597592024152620791467011233438549715918041878099282283077609059435748460062784427422490417196447462872625686030452960231047211019350048113422658327241305206912342351756339936755859868959417396871439274556772377530991081392470520501363062823018303494819196130809691599544843944613694396591413784707154773931641150732168389631375740885946844353202811818562504276480483500323381695253931858532485374423420499598874106877847113286219070025737783023092724445865727968000982980958562190467595219415750130812323856360725004584336361831397645766419480744999747205445735319792678027977673110562368421593898550705412834888307372995222179698393273051704626509019483774214727837374342461662947207005576077975538087126326454753997778697386198931570438656976356051685531639707326161853040092860706767919089363414128125540814740496747488900428221160497499514861757879409096916800563443238123833388720065367970166611512959967403316126876569514643716392449175358540963248437394840211771494466670291788550901279802527609354666382011518497674951330126578026125338115618810694248624779446250742548433377949727330525833563280986124156795468789088067795637492704133269569)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277847113287672509482819132275793703483491110902956340736,3451282951440244738363731366962638598835360192279286389560810998642177,3451282951440244738363731366962642587006194722708484105900816191501826,3451282949229895757887228838675761467919113213552935143410810148402691,290170534095339431124186628,275659882268902548737275397,34535439787401395222022,34535655960183509005831,290170534095326230542202376,232139881090491989481666057,51428123587982535271255863522382314709102056617752552744990218,51428123552052613197683262307945070094448772984196478472074763,6277847113287672509482819132335243839588860115198307251724,51428123552052613197683262308431847924936413074371212502939149,51428123581996224564775708423712272578611480214776275824588302,51428123587982535271255863521408679800621449059231424344012303,51428123599959542661157027262269328074559286722252633686717968,51428123599959543107280821590296491213581932049598029633992209,51428123587986190675838457050545325523125164139286464203896338,3451292827078862987520843717546326158059715787324847319027711856653843,6277859094679567322639268747535131810876560108113494324756,766338758946249090282606218199829425803373300795356693,6277847113288252383303825547899744549348433110572645791255,6277847113287672509482818483080230061601508869403827287576,51428123552052613420696161470064944589332265400154195213202969,51428123552052613420696161469740346807511324409033445648676378,51428123552052613197683260978879393021991108977409741456455195,6277847113287672509482818483119853814265197955233996912156,6277859094680013446433596774698270833521887453509441599005,6277847113287672536706074398141849130187885999089144608287,421299188236596504925418798655321444633766395601546168716785661472,167502525477800362327216208232658155041,78143640249206689820737389558571983007751821553598513442600485,80554047315595175234050332697083726911535126044272702695552550,81357516337724670371821313743254308212796227541164099113203239,82160985359854165509592294789424889514057329038055495530853928,79750578293465680096279351650913145610274024547381306277901865,166172485670591416561054809473175434794,3451282951641210172395808933986177927065422963750619210023073817605676,3451282949229895754894073485432958003541510066436869445693134742009390,3451282951440244738363365991553309861682291993573338443624847234086447,231612230542188856926817943370254824628063238024227101105403641805921018230320,3451282949230582327863985091574436004736552613456111861759219927922226,421299188408233000288273812240957674535048782285002961662629951028,3451282951239377482831357805532797152359473069503363724825171305215541,3451282950034173988549596237413106176688988292706307409696973481358902,3451291181574600016218916156470406937597423071209552525628452059264567,307094609207254655270565432,51428123564037292445253573364825254694029062130121725462230585,28272909946426008002052764882747795993447954920950187334499659208086304314,6277847113287672520372520785817931625954837584873761584699,2228559270771402913064722806332,421299188138453921989035312286186195396835973570313467548723885629,421299188408233000288496825140784813916964405237481335515738584639,51428123599955156684270620226684110001881540525794750553699904,28272909920091305901489604796802247953065422017354282499294745493946644033,51428221703621958531868019309894192959084913655974358446028354,421299188432764913622535270259326072878583237382792707083714475587,421299188383725056314603819339873661778331389956235049716935865925,421299188604392429519196794539461157227311651804480244209256019526,6277847113287672509482819051146179467393201707697445320264,51428123552060286527299600695935064940662828676282976583333449,79750578293465680096279351650913145610274024871677869017937482,421299188604392429519330609900354075707296906455026130180440897099,34978161645170424460877,421299188359193147365516328341266224400860018335301527739603138126,2495990595001978371716375033423,20447115340175244891023090726123088,15416493386689754300491601089574483,304684285785520993182594644,6277847114750646050442669691029105317905457440238914025053,25962128096456822802554303413794415,51428221703615014927219739669680014875785475873185228735690463,6277859094679567251857877971988361578748834148189172184886,696969406425897053925368457537443566368594,1897367392491115789346149731107279972613409738050667121958050900185289507099424629,25962752094399687247816815367075707,6277862087834920505543066687780216496225228108007193491325,3451282949229895739927930273047149408008870850306161231945764914214782,28272909920091305901489604796802247953067450555445644684614252801728591743,28272909920091305901489604796802247953067450555445644241658181463797020544,28272909920091305901489604796802247953067450555445644979816234169475872641,78746242015803811174065625343199918983703108723244387211196290,79750578293465680096279351650913145610279485594358632733259651,78143640249206689820737389558571983007757282600575839897958276,80554047315595175234050332697083726911540587091250029150910342,81960118104321791725149549527882244188748105078686721718400903,79549711037933306311836606389370500284964800588012532465448840,80554047315595175234050332697083726911541177459126777987512201,81357516337724670371821313743254308212802278956018174405162890,78947109271336184958508370604742564309018974465343985152210828,81960118104321791725149549527882244203256248274034757555500941,3451282949229895739927930273047149408333429022881548369356234405590926,28272909920091305901489604796802247953067450446482742268260539668881651599,3451282949229895739927930273047149408333547882053380924059339705333648,3451282949229895739927930273047149405574773703386080092826476617021329,28272909920091305901489604796802247950406966114912505476229925796892161938,421299188138415007315421175909076829134407176845418172256808122260,3451282949229895739927930273047157384269499385089965506567502168143765,22342886057546074098967894002213314505518066216328629597981711130143994071162914387862,213368183002745254893420115206657426036151841748508192803006073731992019247594799972792216,3451282949229895739927930273047149408008870841840138593660627681851289,3451282949229895739927930273047149408008662855824280453628154224097178,9078987988930897786758202164232849440106838447463495542288493075854511121572133228882564404000668,28272909920091305901489604796802247942432490665282536343418913282582525853,3451282949229895739927930273047149408333547890516452137335878938048414,156175039429277107541709172113338381316146880643087600799062315441901193216048449312339871,1385311793774031341467640713749755683895872243718434178319727421748802897956724229419512772513,28272909920091305901489604796802318744430113715156298655709396553310713762,3451282949229895739927930273047149406710588641190573636567521347024803,212696925836676558186980704946484164517,304676167236186241732949926,304676167236186241733867431,165508683375167337294772764128053966763,85080895838114635157125880259350738861,89893234766345910418460086647940982112835218094000,1355839822887437019949258499388484027496372,28272909920091305901489604796802324188947903350246279142755312891501787061,29856974723800044138097054733088694,6277862087834920505543066687780186272784355544358290470839,28272909920091305901489604796802247953067937501666206716595199557673826232,28272909920091305901489604796802324180970425499793178287134229668725307357,766340221518501861798570581864459090321948877077657566,162184314865784846490311425783475124194,208713946784002256839533280177427560424,6277847113288564593736604976623710332778299428882831685609,696970071039894946382862043457019874260970,79549711037933306311836606389370500284965243309846106870167532,3109834742898240070094595471342,274490611761449387114373332245171976178,3451292827882920595705143186957157772191410556494753242830296006834169,51428221703621958532015027938625384657843668722948366182692858,3070233960267827496788071069692,9456463366119341968247645978637839347237992446,1897362866711658315325463285722354808344710138672414757983245194527965951357237247]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 336820660064180798924236048716685862115988492392420584070032361573114804453175386374830322344752002181688885313724384232060628090319956927597458802688198339703813912959184600676660540508292284130097381751359537236637442673153639982819619424077433370621294183904412495501148495675828125806619581876269289035104786584515181573855944293113084249575843128415195952130080703593674458474592628631936865141142845024873395684490776504863933693863017082703474950782403431378927714878836505894313889794262704983725101856756046188129067817464306488969090282616127402226549891851032286532995018736100796460706440364315949601894536780674691163090029320583122410645240505957602394166293473723273803082937680364889281937080134975709134268964815688884424425342723278290368262612909309589582062740219421612163004728766246255980390234689555791539448236221103451133509013382622930772128445388356386375600639983007685616983764936739471990888519710329025595418491711519738653464057516868977879116129698466888737573122480485346966282091770992308855511438476146513957140697509116830835612841102366564948182329074741555086345638859562915852683128986517871610167127344334263163161812549916786617043769340126216326371276673456589214655239960759173824077473181788682560798225209426862026155834774815813689135814893378792283249640017858774033343280578652891513588398092802429535791870654511316605502711607592650300211479466558397914604419373767110684444647931717319211877927493801985096716170600589781913509495469791837193981251627202514178559990467947890569012263805528235916567039909493314558932223831784975377556520437559186521314311248569049870708282499738564831792442107611484612379875291409509831734932870147535059680755926650095588205626780076175913377916490359972699683633547925971013876501474444155507604146418291269471187132502114003173531728697593918831285047914733904681553482517599781443167770322652322122272449840301987314857371222535154216827273764516649092122320982102369638380661782521849331794914872179092025044297170373688408265669360180337854158524255682091026305447414428698554591070399280235194503993737402442868637836876779320497543696837301700867191634002370543019601986371935746674596676928609921990031673827229252946388085183415154263773782090064245424837518260691693306920764928725218428628601643732817876783432498392496101978044258088538751634927837662643554383790938812975671865894618150253107683090310526411979245084199965493272715787009260897357687296874145736395226867921751655628199578033197771069583314334905657235362542147711658296168309785279105697550783850642998439848259810306678261140510669251294606901500203574556730314176717701666700326019510435315030147991395528020567132324670951669476069972157349001165304199280617182492727382438586228706400050186384891843414229396297171585012969827269334419915587971487250299618605355817763413469324719806697195449357952130286117519138452096264932029229771529094206039797007005573667272932649575410346702912307523938127125856869935262701131178572620107624832382807514254851426169235442217153033448039419659075286415452833628541915008116490486751600652502899921579321781919542165147655559281371977565893215979545702441581141535767842977378533093478992261840457215517286622032699087312073398800964634389791016040787136369923656756050498518642948356918131852717467161427849955201671026601702718314636389009872097741680783410697391313044695792707861674430147019661774249979795470795131844367603211912081407792218)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [231611678065387979150353570109821474673413300036718378828970861172291943053392,301050276248127121098684513,51428123552059921151890267968582851891459253089786243379935390,24340129601038763005572956227254431,51428246223543668781408802306295285946651064797682483695237310,40639208133845812092179427842514153217196564420209469242765369989457787076,28272909920091305901489604796802247953066314631561862736191407831717656774,766338758946249085630226865624886018121174242855008456,4576211425201862859,18421798565158431819317093642528166484890040528,73724560627494466562996993804633785850821814735549908437481681,30992789678531565426005931521194194,1203323530166581812971524697892494775433427,3451282953047575212241451876297702777341478517700777816577941374810325,19797889998264751588655474400475350,2436561008569273250905637697752,3070215825937757376390993590490,24339961177118580614623372737951963,1897362867705954687626097521658747929903177809672859950181826877943757846208624863,85080734083975371739830841334800857312,28272909946426008002052764882970808893939221522927780583339761857304246497,51428123567030448779810836655194720917768646214947063219927266,51428123567030448779810836655194720917766580179610807750146275,51428123567030448779810836655194720925023676872160735032293604,51428123567030448779810836655194720917767170475421166455797989,51428123567030448779810836655194720917768055919136704514275558,51428123567030448779810836655194720917769236510757421925578983,421299188261113436404210373882013691117265572946324810884034377960,34683500108955326232809,34683752310534458980586,34093276356190658509035,30256281531265033844972,34093528557769791256813,32322316867520503625966,51428270749467403823930869619279275917353125219101925057018095,36750202129710532737264,31879811257309774592241,309522350517430316153354482,302267762221753456221337843,766338759124834722954427452532709032883316943987456244,51428123552052613197683250343919512734595426129975010185754869,51428270752460559177119217935090275829330219491070903561009398,276876482852898336198146295,284125610047548080298375416,3451282949229895739927930273047157385080835408710192444327554826156281,280504588657459513487669498,421299188604392429519196794539461157227311651804137955244413073660,33507808469383044645146487315413245,3109856504005696967994166819070,3070233959382329738054484146431,1862087913304042560185091045632,2337507670063300966395765471489,3763492480381408760679576811778,2228549599512852503118748760323,231611788816918006428800409557913806817186105883397933281079266266178573875460,10385237513598046985390305850472710,20203548137384151657264068176787719,33507134947786305012396238086387976,28272977361107038199074455977814309646980375725472133873970743039187269897,253908023169185268706937721962045552906,200053681728310121778990834621716150539,85079273245348761317871070309357369612,28272909920091305901489604796802247953067694083010172461665859619514366222,43734587664430958917162607191674942905635046738612267581571450047854590226,1267804152256100289898004003091,696981374102753593381905757600422527678740,51428123552052613197683250343919265142960791595073940860746008,28272909920091305901489611009700907764626846812379606229563651550185044249,3451282950435908538525363130982156465070236814660042562741825063663914,28272909920093113952006650768273351258608874784985805214536766920580184364,3451282949230533356851077385012481231503884415930982145856996329699630,15543196612247180801013242833822850958886386637999456310460323642792702877451251136819,421299188138415009142342954754131070547568753173801293200703666500,696982702356718342301898281168583326480710,183030494195405586218099813513266706687557822957433877775214548129238883564630950073743692,421299188138415007315421203152271813219476895944148259591702231378,28272909920091305901489604796802247953067450555445644241694236652853606740,421299188383713071634419590497918958113739381271818054208322845013,231611678065387977945002842495404639755855241177297929734086132634111763069290,2727391323062479083483069041888890048483731971020312573052636915573765026618849647,24792463857898862434194571296912499448145551075951013136776134050627681500164449631222779866109505591503949221094467664263545,5709682288401640689646366534165284651285625210,28272909920095926093593083467315310760464691536128755691030032364122454425,1897362866711658315325463285722354808344655672887752439714654869516278111660718490,421299188138415007315421203152271813219476895944148259586332735939,3451292827079255405154893321090230489310137891591674796710993369283034,28272909934907476419611291419872522956993410081495901636183666629014763996,3451282949230631448538314214914172871800487269200366171658191868574181,421299188138492833008404597336348065743928091259450007210010393065,573444107519336263412895135744169188678695904070760162117771065244528968975014671034278764095148706281979,70000334499581263171005049632870599277240619638772472436569143504328125869974672876110056507787491839]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 538010321875737247022794279111532653628900949544007648578748468820256179963563337248661027509428202828355585713767965839891957024028267705334880756029427340222756158316380028323081686413471938038724817481499713393576480317048453024378039246182767727756433386868061816194180961602580031294553748540021155560353073068143182271473618178080628386887719208888184745765204118332706644437528087161557904440253921635985537279487376216047816084405160252823859109292637295579073385181617763098195807418740113929536306790380151212460981283769959914115824098516275160091473664529041053764270760888018579435212989045925583131770722123828484511646980754185384906968816565462096766534966871209211485371093444010267736390567568037557105991016987957091238716004474479370053823052371765998004357578246672977851505014602828363315961543865199296491673641087419692592461850756399594988123017312774726991504232871657288468899077104262518233962576042270737040012434225902023432719089970096747761261547566599676066550547792583168252069318762402345961070122709094436969472075932807211540400688083994845743063872703698540280746565426602807322308276647885783446366049492415974498197187790771520182990118303670203279214549118037790951377334967318844801717022793527828804861483114679040518646584259446864487249733542713172179292277743703219508569180172223239845409952153389363064447422406509124099023596202137633724759952723651433755620306129932743790572837628413696957234391189403780449881285090816181027593885931825507405784571158732705104376529459468501837104892919448177142437153150429390702740329672741171456504758536477075603029380547667727387871792350320215021196556481225270291825116467555633964027509010833643068689841174935598269009260755556122842905839900170533303382286620343118840514676881438008701532589657680974503986003128110964933716651270244308922096078053514829725955846493140455995379431061824737513293998303788502366811139212302420185505782889180458042308031595799352305711221575531113128110198215769480619179280544567433215508364622082617936948606321960302127361737819016716632773287990927395446417363796350352327667929220919331024302323076142089258804441684154746983728494420830066689533708507484772226945028505285001643991329926993977276865331786738382715886814045732678236651981446540580952544858528781691285673761420281860925832798142054156655350291800511926849480073425136051685372521563752361617717939261268702484795224219484034895775161469156930852837819999943628739959697274886198570842353666722891853053950773795697887542850324494935073911950335714819598533116615241332727575713989286440281283661895565222814135452001177006009158061350160095771910935115619470829679411766917011003018101782235912811850693416193909487268469451159263667356680333774802810933717741446757002483797692089000722606639043150368506328380395595971652386093444479164364520891877944521646089575715995413366816917429997324072308783140785639584726204201732127193714116469916208048353810079177861281493650521453443396849831790922562249121749949334599985821166335289481727718888058953023762959192296728901338420851556000141368747937067599097486289608110894748403745981520537772491403212431824230880595003576190)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [85080896313489655462177864517324028695,51428123552052613197683252337923805324643175774432160594049868,85080734054212826543962378118666566477,2773053392567967126222205533006,22716853397962448867816568753666895,696981373372468005406674243852929160723280,3451282949229895757887228838643093695512678917456496560816916907998034,301055737060904061247470420,1802636564730466371827248970581,51428221703615014927214291828657972590358260572407095811685222,10385237513598046967382504410757999,231611678065387977945002842495404639739521684968855316491349108011954103532415,28272909939843989453993900244959607334244470599460604924220671157679209466,231612340956610933504145463311273972398687933679223545657228057193904236968959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 30185809470361956270551474279489738758965577642779737535316955441239953314707097021091322374648837219770376862621284618110769122015048239898712293866478417062333293557911788657127185367860107701129350010952105260125701082056022216237131344799648823705024597805306558062655309905208196267581277536293168921305594956294216489781431173065622578358586298810512606459327618670672979543691735235614524316683242545399374050897149776055077835967920892812666551610725866734916076228145381729028424557791907953484078628637719968493464162352843128529776441721894467966183242474729669062816191142721793628241105958655063477971006026800397096806179172330389405712000547684659792931676134358769866373939251826347994025663413521396724981084683281599105071786806818167260145560341814818616015944638384529894399276969310235491503960715716216753820056141819551978629726449548154810422706335326386250749623703011365043522722532889435009801111191147711221722365081211483942892118934313922800368028603649173890211366805299479665244318814292018970115637989634369988034695729038791340642165955152180784717172718389035199961603462323749656633722941027730788251019898240527904485088449915162434980763164274986611615297709506674631802713133354011314588263737389253212184974061498757959336790849600938756332599798040467469175755419298132723971611162880845189206193921586983640344250614816624983517616924198894919813969471798802040228716374635948133220963769486247655216385806503236314048944223990772543263570875428289730131649958122242685556951542768040232547211370354811447635752516346958725604530823691036174761754097318220660900346788532413512161943013955270538025532538829924589114916685940397977234651776449631339294921981851491674777965483775687271440901435499671287817060727589703521301799434943134912280615788766498618395233316309070107178335235430180330100986518384327322938783057114341853394079061808885845249115990853354740348391378286933460819350432729136263179617352476462642092646196765856379306418506381395231828528907408315930663645398722772666649013845221182710682947631326304465451044160716804474253887014308253921011149718379121594860258476691604129549552167591268338644717375364593526340298505695456243730495145250622280126318474813994653394495574200602822301392756028678526668834458596739270571633236340716631942298153173155676007648866603311999319348136226060456147252491448626717192875967932208688995559312202380786304831623941455527014533584797800639184136441777389271555497633371556362883777896624367137940154395365398974503820965343176497665038727089495048005163314211451740569552221266286983778297638474946913955284961162298755877675563256695510475393894444939767711886360566207114981742820055214532271447301729041574201660094626416541841050022303467660355285316089260536118246746362416597746904724870671688888)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [696981372966463275720961035451447728978978,3070244839714706269717056502876,2080014540567569833150925644613477519572065,6277847113287672509482818888886894176289667145610313383036,51428123552052613197683252337761437092164953256839693013924991,15254214270175963456093280316832898,3070159005391055660314035797123,212686865038479993867570992698153221252,309518217960325056939211909,3801447146244127879,35340392578516916487417850932990435241859117727465491338826511173312363667,3783299521305122719464814525696,231612230569148803593968577176784211428864778730659692796970597939212019088675,28272990839430045593764763596511217652782865983108558473899090836922350930,421299188138415008776967545418079755671453944349389837070069185877,20771653708129330714983746105261400,17850550900183403722107629693615450,212686865157380271538707378892490718555,766338758946249085630226915147326391903876935742438749,3451282951038510305122484751924791778008043184126730003484526196866398,34535655960184314314079,3451282951440342916862705335410517377278544177218822068647476705148259,6277847115116021579566752521386074330781963139590615514470,51428221703623054658096020810234202545384477399460828924919160,11330150730903740616823992627391171860297465213,28272909956302048845238499679611053563205384240279881132662324126343806417,3451282949229895739927930362408031191458896372474840675336745305554413,28272909956299839305427643567982183365328415141701413103545872786195267068,309520579377813059704045054,206050785738904891821352977683748437503]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 23140567226406043161539938085736290149578225895734986825167425260276831012868078023013798936400942527607176791466058589861119440339454256480061440875287537595719074005995007249084899137117197357739557481002572511828113726896722662118745544397012588026292954114594053548191606191275439502502732385411142827069737520083777331814933300249017741270241232097897088243633671872659915567596799078572794800701709970529536003605996660773377820286344725786722752339846927694452580484528839143640327253702408061892407818326495655131318017820899225716167189441340931991755140461941128256910256438901931966768763031801713314867516275682335165376276373418852106714170226348030122938772962235067434913086113636037693025398282261035881834364112636947834488789111772557300930569544999853628299631464594399755839399433403401448704357304861058853324218814679405647524848086825468265330787659071800838002468287213694080852838684883059136530503846075706391745465964732926117908026221230979717931225032438793014229145543174496928291690065958392710597203476272872169540279713844492724422332155810088906601114995666454672122165979952396778557439439294786878306590624552919470263612266151173622668230131739656331177814642118554458588764833781347727648113736864557205074342149294438688930456743147522255669779074227919315606076464043400695966930073358284559571770587470160751761237045546315479018384674585372933780171887438563661733324919163938500661173140806969099762073392993432064421016753871009102605919927976241367367381960740531831396507350239067072375718974802206347859226777187639765685874781951198299269513479014308663098433093693560679226101377337742284400189158269592770527770707153267409160748544235100418748694491079034173592373112252168144840535122718093718709050716701609271179382882963352144837091913410524444993799869934758608738886988191014997674340546097931675084624946516914347778938389340518862986065196465337578869558594828283800160479540915185675994002099155915171476257107763710318316326813889637329077224255754816653626195824349488729707777216278475517402613788920890909091658877241623771312557340764886874753472980504030507388048623165831740797900490753396060379553911136883459183919972890059306806974962266637449919842467471084013199969750095844936263723968839239794059955755023638839198415736268132745082512273360634556502704924305528355736835640901795765791199417707607971635613753659951885438659978099785936387161596985851656125968311740374280169360939342263474467270447596986869791616409315499717591691313587457244846471497472341042720231154846165629169546590534450549664784246625012641251810229085472085139694839801919101965642974300356001110258641478042554835988137471547274459442664678379786745354282133985916637993593819774229825288210120410618751548493377642097699096678605546600617213265760634998046331598821090845033179351686252937627777435773368500959154724461957732495188006218586499612272496818775834454)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [206050785818193509776291195886045445632,2179000564984305291657923149320,149212514119540094551533820639282889518820803282029327817290548039756579250253854973443636,60065587251293049220890316019733903729377037873542094045462077,6277847114750646050442669691108338318779601704499727875657,309522350481401517523779186,1306842482686674560739539740471879649377913,275662538906157580147474043,2535599838342042629388156321406,3451282949229895739927930362408031191621274503640183206809546186342057,766338759927661555419253175069831873249261838665039667,1897362866711658315325463334849013987297444251004572157368052516289961567846186823,766338759927661550101529885615905632502511666455691080,28272909920091305901489605528846591521760912776814529919184211883131715435,30830530399283172329838595248930668,2831116609351971733693408444334897375836484106793876086214798658803435326236049262,1043086267029936579359913039260622358058366988945905490332760754597569826269066596552427519870,3060848114398807065413773278598131091655378500079678736403763687896807016470822785,51428123552052613197683250343919502831075111846908617172991877,28272909920091305901489604796802247942431598001545262767757345484412436359,2931576218994883743416842469259,28272909951362522041887157681138253030969562683803966192460111836211363724,301056327482821820817915789,6277847116577523238678385378521390656900028649000274280334,28272909951362521355245337522319396905840361910219883992857178017589673877,2416730997464690779610332053398,6277847113287672509482819132275809419519146101082227523480,2535607095438789136734025990043,127329866580802805097645634675368940207639355937113555766509259411813684076473907778699164,3451282949229895739927930362408031191621155636001885472197690411761565,25962752096824622490820177493933983,421299992196077072066742862528180550448354210323021798415485157291,51428123552052613197683258319287477540570349269777367134126040,51428221703615014927187068572743089228607897151843184493215711,21614088788877947572294339176697370186089642056488896467471344830964796977456031023072,3451282950034173949637115098876325582454564011503783845536393812295655,15543196604101904919146195438215938887660330918717669278348676376932669662752079101951]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 184770143570670010179220252320434592286413224877139430663670910998898985528982267014945733534552552443609991513318436333393293831750788971681894240505887776504450066686843220400591625793710685412245074222328965868357379399268863317390652910732054375064010625032066677986371748721296118051963994451614457144254081446220779437374905104041508676525232201400587055178397534170647978166530774439410870987765811633025840944384753478688006601279059539649529133958436370199337615520090871503542994944333545746906444602218804717371462770856321882379877706975981313498799763307637554416817052837347595368576884538500125455586773981953458975146474171140110432907222044604245023312768778255975278435284855763506646861429061804267225059227131657575789642195476232971586084234322270680509061266282611072941160191706055854055942783126300288880051123013197829814430586149551517270210027581797094723268143929486831773625968968685122314038437093739662156952997694984452516733164323820743293294111266151081150374791749775967769598684841746897845050219198977248801660960845263804908861280461939506305335202113126769164032677929998111489849666452888070432927873381476676982237372874226055512784697892381839485617706751884267096360051351633721547402708658858995754513443284432355558106871101895352327559412327127982284825709757470820298965345157993592136410870412183408654135948115780732212058732789246220702288140847046301177034301845731080484246705212995082241212280538253737532949969085501692681898014911434952369561091168194709272818061534701105834824020529162726572708778198398926337807084982458746164805094507981284166134630528981303837723856453864017315231327203177731672268146244617906591550692669561115266433078121633999112287050098935203191551251430065828671816116576085451975556538142915179055445105358402636216264341603355545632222437276159678175889441045365796482890646844506498639981647041060708086984080244751113558154767380448469546782643960615354627070640798999364205451693834655046766516596474075166645285244723145168319115050198509804992441752798620321962146644699228310728293380882963521256978768637577299975962956461515344754358195008412595315343705416955670504268296979111990910575471890973476202360798702550767991909058432491110788801318663493281041942083017336222957030439065038973828380799766546095413569316666555113405061392804966217133436282575931294816481298810833442724212319403995450328702532352514637096352820627054196347962545899574669112277146713203262846723863733266831038053929618863782562851643452077968374362973456513268717619673040120143516541992341350643960065904626957077180434957866213598754838884022597895205318519787241234808733885063709537999335062290143716464039228623346381197019781668824572844390321101911784935157581150195442286228297044456141402788172858455220749076192869048726236572172018511999354927256337348215794813669223747528527353256632326834125571659426239110686209774150233498680141308978958982061191118212825341)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6277847113287672509482818483189162738215050271678576476382,6277847113287672509482818645497986185433973614122439033296,421299188236593499711561885384747850368170253947317678673036100049,51428123552052613465308541567968367307586815506691387513160146,51428123579003070505134041419926523384656686416237092085744083,309522645683363088961094100,2971186667128732985179490140633,421299188236593507384846938341704688083715073852452696298657989082,421300393930588138641188860019870451350277456067782074149264212443,6277859094680414859847170325914818476450795124016549249502,6277859094679567251853890206633677884351549945287988232672,6277865082452846088253594776169977084824563717024391676391,6277847115116021595909610729561614988134270945737452077544,51428123608937182066987790121947198432525988825391974155862505,421299188604404414198355161868395173939131974538083497074748604907,28272909920091305901489604796802247942431922757813634096647042759546814957,3644650234838872595242509943279,3644650234838872560057064112625,3712402891162483021153123554099649537124543357464395188906854714811417505926700933447058995262867890419863076796749136381,197456389190553128613853465059711865021507328828278256034685325932710052889252198577488383]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 32640067789730013115407000707573073497399769726698239408821284619783999583820916352703184882932148176344900126896952567939375321108466066204267761684795379778979847845749881547417960441431429633745408642567687189138398631104519030954337956132431900319371082468492108844761470029620181282473100528725938237814625623941224018754773771781748088888323327939230420353340670773534812248425659210793647703803132045795705197299277465827798181926395663773630234859306625963880958395450981273102094067568204827181940270147857498916115273098047342547518303525459807645806417393854568111324033725488170281361392739969868241370319603251464387416570145658170720245392307738989454036263991985313336341881093406238925645665830891523730513170387565917262620636850744450324138108888024474116689797890934883812558610346764870231271761895606716824895473231608918847294190897410552423580539864982764704964266520468865940385481111830327040735754658770305853789238061146928719113550327060496973338277578559547993868752350753945567373910756043010253087547857422824708867139801806684719362397954713360574799405009002443072004234190518221051713519360961614137337313003452911038902102383467892009626104565628806611403665772358301371214810202607224270733327422767148320709754210180917865566050361982205824579799451377798389528979523746265212997658406073048275381336235265085851072172382139887624089049469440294130560842887940185749215018940591623025383605023116812154152635611170219903957335098641436437899405824233562649709530419275479240203686077978968048291216369274098508026062631823430788808163176156214721913775880951162497370281574344515590162805761196136671343788596014961521902427161109372776411716540751262832601464508872179735522491791207558932553608237182444973617292102326352924123405531867725152812519427711098027051396505756451987237752661496174222504328959616387357052714515205021117877342420360034019265556906105955403462643235985252521711759375136963489327041056176735597953607013267611621695607452698670727956866780014614553376170024909210859002645295754301252547248562892165012472593885303311086781000391902008716380319904195322997341947387047889501629585037917882851507289813483046336121899576293048519604452900777216523310535615908700610644421744535887611854274537833401726728654416322663617062619275432473380359639815806484958295651676097089006286207953230094833514196872956921155209563388828568811003921708056608867887429365224381202619506329515185771260998643056022393129903356938523605705500678705413129138321087310195185035435824649888615298328711337195800035599518317794368329962473615156205628416562421303995945419041643693837486216108697896844085962921916071419253189619259372105566969244419265802584063726556558191457110808467579103596576307302273254518589384909419095766800384969615709207053300171999350642935589891645035756)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [9541185574693293067928991593813979374950925217756411873145116236261723440581858706783016819995022174548167331219265842711076084042046814895913648666,2816295221929851434481009952362232584234929059463953222897308735700922601919234598,6277847115116021595908946115563722530197819042207311905320,51428123564037293381912094292465309700413231870365295795552809,421299188138498828089503634805418241236411597170916786486816064042,31436620992189586915883,28272909920091305901489604796802247953067450555445646750739694042611794477,3451282950034174012494838885036657999887457938096009729740764389622323,421299188236593499711561885384747850368176298871563656998262456885,295005499576070600296907323,51428123564037292445259019212005352836609591531136967477871164,25560134976211459747599496174932642965206138695252463505860917908341365798337855963713,1355847134209430248242730217326468611097156,28272923439567195102374499167954101227970449639282414015863251071160074828,12750672006461380816857584482371814864896077127428938169179813193994276153987861936604488244970076,82030447142062456404426949924307177392091715402355939863096772534928473971412019726503266205538566749,51428123552052613197683250343919265145380414986438601143009922,189001044253946406940743439576631675450277187460999717661609006072839743984089790778557064,406213244093423620266148545,309522645467177112707252991,3451284599556542370896055579327378178257458571284865158952260287644435,51428123552052613197683250343919265142960792351691875619750693,6277847116212326273425519129079634221729614148637780394791,377257188628364259209253839203412877116523057414175216432523681036625949246260,3451282950034174033454599598236726871590518345480251219382379432166197,51428246223543668781408802306457832427987391582402718903616355,149212514119540094551533820639685335152715669888487202267753606085507265061788712130134892,28272990839430849872046317277977373136077282870943571550093293929933095811,28272990839430849872025357517174980972124128996578768131115646929461363643,421299188138474874076285075199295336692741171228621331232367887314,3451292827078863047385412061244529464211742244519965104826745923879912,2416681425749963730719318262761,15543196604101904919146195639083122583940127797751344994628945683227076558747891155946,127329866580802805097645659358339745617722141334904746630919827375218944630922900350452715,20447135075877885481996813008815086,224887064042325242608337904,421300193063269734657300908504471935764972351354816444354190951423]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 56952309790371602820218427163047972668027526818050032885801074066183903591825975522539378955175375838657055326800260190186269715861832153058450994219243310456658194433755394818915691412016282582344952365124579897049261251683674455517253832151655630129798834766749813337491940988433667000447282810641952669337626402862253399951426367729980009639253803117690006388159261518667024512887939918812235792032008874760871881705168762757759110251112268795387464496576824564799611499033724775476931857183945309900744539505915057194066322891840024988497124750428534898645659171509959333173035266794765665719593976036315349691694087421170167101301363090108015498375326080969802872053289538800663945005481198672106865629575357410711098856580685959286320771235154160205288155247757919404650849798643524004115958612875907583767250347907335234669445551039353698150127549437454964065874324275978520973428062186743793399661972103928192821215375775237304912990196046453498092879054847739481142485887880025829950463348737302806393807396470706267677865104264511314855190200625822497013373807695263201719000903858418635880618961242822942713333912084831882139266796302877024264770930019893090829288938860198463278605789284895008236856837668774724855990343797176819244171563241180302657308897813540488001523838447217630075901492481575800075062907030810099584838612093799204852417949313035458476043660416124148256679545437912889358410989189425403392498836788360932357105135956503388232046411021731155431686042729546758048823642823174890314742442198511569490155347255549179589384454115792324708176660581644381144986588960928714958407427687274627813550334452614951833828425933320607900283277406280778438851318316223844423803624322062137042110916243200286286239527870197707021973028147583789624682797315043007293506475093544511678253244936148431368637448516200990886513187061392071521749235708690273373768099879192217941482352769577471543738999851639858488356838332607481641418111002947108003538542103878738652955487989880068673267242533984731234396900396699920714106745390404395537677208780451992622310964669119137437436092196392160362288555919312535231692833496230157309127231855227847298267336637299501140560007095010206641771240629413275675056720525363714160647876353403744729612796769022292284899588727901714955577761696535767811522487784288768633675774005391723464858018387648441199716527316235862982497242333599398602379770054104479421574545277301824575790790536473520563811039436970191989089634791112648965321647546757583465024850224852610252563214621736287822438724310572975188760366633871201222259001976822284263130537158893907912634373137490134221285354624453845029270806849008073275891107494698486515099587183446030051691776642950974684980375535877948464042342734482516243178109382807994674586072116502748207918449759157061893332574057657492314094180048015395897719943810890585634713569124)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [277154422952948692408208216586257220685,6277847113287672509482819375684545005841392170046856676431,280462239031545252097362468922712829145436826315766363495870590118253844284499,28272909920091305901489604796802318736453772115450303834860946590526653524,231611678065387979552112616069365173333678051851869937791116982849212542927960,6277847113287672509482819375684545002151989312109417907516,3783299521304600310704133358909,149212514119540094551533820639282889518820803281893204236130180061480376369218490791773505,51428123614927877367637369884052253344713467597377870251738437,159656302084145614036796847850366127202836384182147175806321259718491107026367019353851213,24502240263407307255064125641114958,5274020775876254605336801121715536,20771713103859051582579305629992281,421299188653489170664889913948929858311717998245660282041457231194,220050179884031031414605147,309522645683349901532939612,1524570024501010833868859918431609789498719,766338759169436229967649952429402371661577559844636001,421300393955117043471609056231131024245938960759802723606539322723,421300393930588135351873479386139280184835547928102307202025702757,28272909944780503861633203680212972498062763064420493071004532545647068531,85080734054237005503076495481545606523,51428221703615016086994606263110783080899416218350767977055619,6277847113287672536706074398023002050713211034182129862020,6277847113287672542150592268758017466127204753090421245318,51428123564037293381912094292465309700416921489501574101517704,421299188236593509942251768996210135013864056519834723320990057869,25560134976211459747599496174932642965206138695252463749259742717104792014244882761103,24015403015424706445376279420257681,421299188236593509943188427518467084194308279607161418597793056148,28272936919540930780007386038940319448819284674880417079925517977960891797,51428123608934622744031687756695575931281030665010859323213206,32026826679974988858775,766338758946249085630226885436762349947702759430342040,6277847115116200045426677326428978139255949980365690815901,3070233965285395930238063166888,374781615018857289778677161,6277862087834920505543066687780186272784355544363659740665,212697088056368322577590852583236290044,12683466114535506979079843300557618444469234095312171295699220437556125078335963376637760599213567]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 376483231873264608057073685714524185999532232398626830776231736727426977116405775758710203511077253167882073007678489807482844378318041312098747568899228068532204727730277502407808246724505615205698266421538540524769147680737055060778169104831724175717133471633506643720863783154462928723763195629867780348817240572356402358163029668002856560709734146119871409051391201509985337624314651670527029311133374903412273952732751283639165709922972155777455135613560690809749497933635613023889185881423405296135745190354066040802249660689204412971634176713548623612999350030107746656426942392280208200135344580220017592210553246387025840708134702748485828232071843916620060938393982239284401755147687793593364507249406950851942503644064207480234834321986110505747494824620409282046925432924936663223099434748832204572789651083908851701347661878299073944699462259463232855770687824686289338495971951109373444077157073926508033042017255841484609602745327805649506755611675317388180638637537706611880190030211794291382286061768679262856808004810337751452419910792905255377787018043375347170428349942570712607300061659617050267031255417671663685372147859702234328118300239638602894844138028040712675617376067370346856456878700085999382261646011136462002849719804784971569970204414801384942745870425574616665530908497266323081545809081301510501142642120568517523580991716674506113974650268494149185020503159668054078279633030665781240393196964828403367005237571082775122578203734277936090896739884196312643375886318883672605270662855908643096611597604761790945322099123088194618853061367764001726703715299786084913833734488359658193732869692753493615785955834094329949492382510181674663141941036957717924332725669132019749675874327425676491517402457255043781171145130495997802787205247614197324070816180837504514573342952249215348992903567465980146277409711756716990955607938310891732716162430336035141534602430179541331323634665661039005166922695173208483628767609378781333935051632954326112328118369950779282717242277886573819643675281049993375369881247298899416215853390990422910207614345032926689027964521514053948836904604612361029728360157912756667592993691351544557712659314536122557571844449975067209566463822301582358397939731767737428291175895076989429318452559579443222139052842526672182267024524584568560814689504100425108972542425628411089657742626808629404828027986919413802841828851811185177545129166314491339665105709622965669661653513729208066269867362070600686335840248640482435992096246470369584147165232285495441949468380798105519567815733029036274245731078266705845049989916992579887932779750960371150526811377786553445300248694240200640706131061600477314263186003566006589569150966738079815697600660777831486535296821332782223739458700053878758694557972268704412385981391062909808928898009253190501730377666713057017013502191674988000438152699121612107630084788741707721438204965952973441842967793751918489540205744196646767898469554130862)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6277862087834920505543066687780186272784571822699963532858,28272936919536711930021280387330531912564556358375857448483784749344933436,6277862088932117348986509301945534861118592420462783153725,3451282949229895739927930273047157384269063592718108641224508948399738,51428123564038024668101111612966347703174880605094879442552444,26861594224124881782398,167497494786494425800171499262053762691,6277856101524213998164713725487111466593959128485147756171,83313711659432635794570727639509285181012820412046,682505925914072152430259294988827957724900173118490257,421299188138415009507941376995988941128818349116938481853544056468,3763492480381408793662777607831,26861594246142497506968,6277847116577523255017920516707469024570076937496409982617,6277847113287672509482818483189162739839228450089565177498,6277847113287672509482818483189162738215050227695158576795,159656302084145614036796847850366127202840769222424083844130184243583773324857827417638570,244588336937365125875562251695423997611,3070196483124643542324197967532,28272909920091305901489604796802247953068424319116821128449403764956186285,696973397761173752458366480077894745867950,301056327482821818400786097,51428270752460559177119217935090275829330219491070898191779625,421299188236593509943188427519131698192201946469432936757107935018,766338758946249085630226865624886017886881503478335275,421299188604392429519375227724304749089290701601194756571403700015,8564509849893042432369527083070680216254629684,51428123552052613197683249679305267250502855791701949590488998,696981373615817306568941990845322324002729,51428123614922761978075010632547149704470280031385532453144490,51428123552052613197683249679305267250502855143137423760771042,2816295221929649234876184870882917960614284902250111273460845176406682656570296302,1897362867153814937096318743576916973640705488754737325971321097441489485336365049,308303683591855713964443645,28272909920091305901489604796802247953067937521473246164371452075533125631]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 40357989775266916607718738631589617197673752689017790045165930494833802499142267168900519089732814303130304803003337991820890902129977323674736341803524366100981480641961828428717790075695721547219414427742775905383868704991434143398214257109682931879570267515565406590455537571398299662844218715185049458279951790528474501719665104218476962341175570677584860767046028761344710013206175368482037377837682304713920282875566448100569303678416069671788034891204345889757909733987152178218878748991246969206061301717531390537859816606423336461430084972176404584875738262969885754341701544105877330989816581279734756018588760762233083483068712285241959982161848328914316426987071151005044783546902066650670390080263916891355087432096434296579761540240742119000927552942118219908215815151019662072060813553533214331930218141655817033235997252578456839612346238202592906144547112053075829729831176619373136094923905441987894408661218867464822397082448300684527923549642136565455838020104054824591937664481980404634847788559559667572857669311290673773090495642229073473725282986936903552378674433221668169529283257730977506770260505549256042652617240110243109467410122333039902868164355768610379206314657147766225002984894488949657639844879914042610313359403245922850999924159291350676173091003070207553842701091548683196106613216162523740704945109093380084328641373305177546190917929931728792683072816308946617465048856648953631722681105427277012789251564872844393035636447659030915896203289457962147342036052056502552519826050646926058820982831975941204591248766072051303977520478748372347226729793734259337041518189400965761319706949589635855619395470893584456758384825527172074654925616168308665884422919985112562168837116910040994964368502828631364027593774837248673413048110658551427700098889518025011822320939609229195494399637891679037541206863822151348847148689796461381863765692407985015987797944505603826035165579247872578691634658694898506276228547834547833990304803899727363947815298034110776113860989416264220754536752105736970839485387465108163979703006722542302676708179918434738150143383614184603918297565061814879150619953401679468444411922748829291526259381837668768916531900261234036871178808501431928946264084692198887782972031762789547982640518830100865075818216687235118692385699016289695052013489682230376894282729082569664470614848351218275872722047404174014153438602046377007212046478381284763630787480023914770027873328865165282249219135883837509963250804959023827931608127903161013514293700430672047345110025442915090207980079023474047531418847191367747246384069635082070832833331686807029278081546375140445918665582875376416241461953473291477393455539466798917541887250121173921966240864567276580140694767797411820107184785604079756081169306840645825858392344110044905760651126625754843020610467214664379220304796833017973551715084260)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10385831793727151623679987471009910,6277847113287672509482818564368318756164899309464211900581,3451282953047280961120599350898225383543028828741836825531424234064041,28272990841080372117784114733267377969740209183646297040221565879179331757,2727366897395336422593888841767113009775435301746753539593787476145150386111662254,232139881090491989483899055,167502525418376822147102688461461047472,2495990593821332564853233469618,89893234722787773367068593509514224226782166829235,17971584615954705564320348101403272236134950805514509164233191020498996147378308335797,231611788816937756300873470259503248991841089895471485417602494534475264084152,24340129601038615233457583826258106,766340952269320527250029683709297580017634596378429634,51428123552061383590213343054974626610643429773958881853360331,6277847113287672531261556527287956409939252965176581081374,6277847113287672531261556527287956409939252954176900843858,15879818458997718318114331242033903766531164499,3451282949229895751900918132124818331035124517755864474471852357241343]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 34667897787871686840992835097037854593159990175727186438906322345656007496925164913558725472922803750007660212485637604345266594539155645266827964413497678097142816384746937872924381400997257209109457144548382704494537630069968616212809634256684511490470393102079105211612566922198263248958904587253908079594633852901682506932835475379433974000847380013086289660721767268162862988894228484260505454206385779204951765802131271695194016317202748042461122437927627497076782873815825412046721609487893126551484440882835034941237317376571059943622313189644888567832461815459848088880788064902779447643722906799178317423858271282204379601643190635560907929633087493303368799964465246746824075742061411065955138328192347332703821188857240412799032712976479923136949325897096166078880070245010911907014601298133863254811884766764544514692794090129841772545418375997590769895895873818631698752092306922484346777226718470267179219172266179926618527963052506283753838575915897043405967839015448877483027485703868666058855522488956361863748897612482888648444841771334024742934230635841692599691105747943707865624315407063302885994448667619331855890236532131270936312275658717725444681813175036147270195320259572617255756874588649361093820379877882552695781319202464348403902706385160705656993563435998147603451121043631371091907591488011322981763635978352863102007072494204803958537017589837577091265594017093917305919394505537325720713125466038629856894972963274548001006435296183063213750204916765948348272828422517786457323909260316402166024125423902503361486395612496284078263121708414146425954499072456334613842334963296907200646903668811983639550872742613473151229062179379280036084948641121783471889194820423044248901660634286293582186753095556537836474201518975181464639733015331859648665451045959709158388053468897150605308883234973472362983799778155177840110666223359090817417081678869334210184263830380453274906323317324136931042384392355801258739663164086574159141449999465329565201065496700197201726864754804453740021975120352706692324696218729369108312937080935570973117812330531946506008409810991770394409482737961666926447420106939881011457924168658863990834396684061530652031077779869151808642253717379938111368486256959442642437296492796935506409093600177039511640561252360538313815816818093757620924557876836622623276193081495942474722181793824012239775091637959620246536401099948388654771374296121678764787677473095017346702574225287293013643534701186410416268497294548462038606134430900432347702185641872304579648793139205484888941933220737323547541560266177588681573603935681965339528991953056160147827661154635964396885585451203420934032139545969862634228274980229179890583675968892886789797655527620585469208702143750384304064277208671945120450288000322869556961160426401601083090122662942073199621553431603998288605472948143887114259376179568)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766338758946249088288764224522455616447662714132941315,51428123564037293381912094292465101691425568683650703819065863,10385831787682522525606837301987950,51428123617915551777486182241086087218844295983201004673092267,51428123552052613197683249012338480118952091645966136760388352,5709671416650001301324402345147877736311999233,6277847113287672509482818482951474623894798419413299415813,6277847113287672509482818482951474623894798410612374194952,421299188138415007315421175909076910382945864548389711554737916734,2773092081736095763897082104660,2334845142960427283427567434537081811183934651789710011458874516148300345306345453869822727001456439384008535852059908488010968681385,4169529558383587914401835109295,985604422570361030579646041485869261444381929837690218364988516895033406293482778188782504007146032127072832857328216025915984886315174648628952409922753548685775495072645722535286710444029987815,183032922583417439018744987666131472429203998444234921704798845940129692307277029569776617,86139582398319941191529138549948543080380032470321023956479512491390505840365708343527285230959362857510608401901587217952939704693994725996688373763064,24957748014073095588807287007719463456597016996252274046749612749963876539287147484075089248290250986311974791550805696007166,186098491465235632263573554131211111423]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 36787154152301152564872672469768173543717616920404647615322629030329162743299896864455162084749732260321063422808225329594862285401953092348927977401906085675103915279545969247280237829100219768841453966510343627444137911345148500258667456822201998098038944284073396297136048603444753245588351677252873122647242200088460425032521934990905840165736126314039819075824379264764591915627609344887096621456670687833428517996932315717035429168915230177449158988321659639018542063545343772050567564196669756480246208914442792167011251340747308074491273220552457475143604935668573723558759678735680526634923412550112664691246311688315219824455415022650745047236178023365345963898975477387669467838759599998797551652001403919246115484682855329162256962501078628703269728578084073958310260652350120924450559015800049179994304596060524420860315104982981374819944890250832362644836306117027420693658508275450121758986554080900200785855621382069893340337032187856847987013637817432073631674028501486191938150251014958633445603999152071702897940852878467525771826523084964078975131325207331583418388626585274681191063293785610997351450544403820177864217324297080911253297510469182796911898193455068864026327212936720373226795552414521611260456354502771781858427600789567720249344028245303872760377825684838385738285516157799695151878483129294724812202754181895592742730093994884163526011827034220217989665559660217186088960073552412197402884046588976313133890481464440624323545305277988485207847969230450359687727501398722993491924576547764260094570901121488951200076700468871998025175102284273842421906503766211063401858003130158856480559590947093536899110479667500005163120471470248849447737749533280638827634155085352654422984363657326625120145742295118201005830075213069077102116983823082939663330263280320978443054390441224803992906574798572738160689852116893052802197157216816004016958755939251438050615517652906146559655829617876133021728035627667372919921004773276641891355127057195351984158441377360397558573247834729463861585098510872477930817740143843244918802502902313713374713387079875099789273627050384552054968587507027498761226043737845425181862502427376006907579317796896781763517229632859554029850180958167185011220571672288756172185507136187032397659873342549700514430529864745344241483486250972996246985649850705557176517656961220703578582534587448401509607728782140174621887681855229378553414677979071034490659869040603878160233591775843722026514204965051154353135791994338236262784337304141630445494936807849290173390568336100386860186950276429750553927015761189580637864899664256796651094340553568015289595785359550440024104027706796435159481715545312430936492432310800418852488003217671387264481340783512241525039934634174672715036428267419191070869510885372013217874548374991383460073894998863030676219764957756259504203697885152)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [231611678065387977945002842495404595154369497712111107292543080278134354660713,3451292827078862987518651197345239245704253293197697936806167456828819,2931567749578026538715784072602,70000534780958454556158150252946101003144551889308263452472849209710940267284613744282710283330440620,1426052513300721063193009627517943247362136819648868077640991769792348440497056221114789481909,180784175798904427588505267738562022838,100624881814233145385884405360137620804808268806520288302664161946428873948428219955811987732122193339,10029611667971425614193132537918792505926788138363976338888,51428123552052613197683252337761258805825572654020916539608528,4004957864025039050949057350778241475859669046987803132540671417248757411005983012744295294172846961652594534973947661782,34792236756553110833766179285914583925137223685795893298294021987395420218009052851832214428159757998277865331380490772598271]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4791108653746717352982018066355836283769123959503234369211247421648898389670174380915973047490639826837578087167848338020633196060483830322053918808026503957271826228655831198228819118325274128007917642747357388541324739351199255435281426067954234658825016593104438626865828458561553231426101910644711886308247698938535193176525749821156129653068034568980831651763694192331225568869011130750360286268897478548612209222181859439082945196840245403188244374353672290058567426172776541296764358708378496825672972721110567251949626473504943512441307800662117493366902507990854008248973827924410084138380949825076236974807448295502704573979422417836328262802853791613110205673718110949938448532351601802598989377270975174585405787740487405634882147151938580019629050640634345223671185515487957434830125377464336163282699787245709879522785565208094053315528599042537036307947876400849661447969347164064715854253429661258573557287735706658425912317684461686047667671748445188240990992669337284238126609428218154254363475037390610422742789048415137034508130629092434403337832939359248894374835100073028016402871806915651838715385928649684617076686327456333051500868591852038892030970749743601498131949991337843230406333300998034259339316733667347116964842169570361822642084730660232493255858492757370300236626251987825963118034554670359590060697920948794987979198895792269684987138205676412166997735594764446272462683582239836226651673195960188012687715787597574239122278831768149726418609610259771370885234966553500099694628020998066768208764431274197425052872286064183088627882796885048967003490638924713565398085940462396738891990946554998572228823144695318216755614753169165285254305746387984283075937831227897417925905898209914199359392386346289392591129114633539946168054788502638364792472637870048149533762401106128110574749949324976769178992963555328847410043816638787202638423512737027542797570286556650437903787341138957158993176932444996069962122206798367979491158305135434165177854931633969419125663237756318126985307811718229447335976423920588510749932699315944142724842719910397271687303218480110100369091984329191524863901492261497184367886483538772526004582473506603259147908147762840083261998645547868711459961464510770405341497172504130160337411109760012217311398299200744992856809138910431218359402216542240354317600486820983653371837807007825943455348090592062644520162002009586224733040481122952216594451652284851849998617363622104508156611883101726368235729826346950576203259218212889200515958136058014688122245547856358071811935662201470473278481435518245402499613992535463498408245871893385367205235640994557352112200819559315115421407022359325373157440652844589718797819826888130196921801557779409931088)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [26043881732821378235887833511906872,231611678065387977945002842495404550525651858431544635970381437496723774656336,93547390322082746801583322981501353799066024464210,22717140643576434645281518821986134,6277847113288564593736604976623739347588265990341730291545,766338758946249085630226865624886017886881507236433768,3451282950034174033454599598253063748353862299468754106368792095674218,15543218857897699472724992283701711382747062735658812480964019061485286656917306429294,15543218857897699472734866516862328679247503851237380216932384576178754649700036824993,421299188138415007315421181372868749316119389332870043211660578815]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 22473947040142286654290872439435391911035645015957683963137188735237251200284948916701239539651826037101909934637103044411747350864879565328314485355258001568084175493169185386691168754920600932290070122698233100566499526660545451371668561831783928603599969306770944987716665127714917055205155491883188241317886089250341059846069221423821769755798846695509453642434700258903614256544065234189710044828041893507694895171642530807203614557897572676240337893904730509720839590905299783337167145517874316611713369023855526198349935624710759143314017422280075170108633896361774890846034577009525752099745195166619214605677893060338608758435390204332163181630822760561337176702632207422520417028583276737660654449302992547888185611012810009791212951715930205746387685229766677353261337936417937148457927146041642260901329014761314046228396952209752880937984790482070432962622734062047425149903193900979588675604536366609521790462781202538653476492370086657350786981492317300629456407768903373122317274476384668950755544674435478432284852193165068984521077780723732104899639784973461165508202587089513327258816107087678057783919253917948465490828099529624169442739316795488681973516600217320371464459427303696251408766324553007368965675081726189786383431398521521560583748941976970808590193104702788447873475438240889399379947331746429809067875991053337802384732706006867495397705402505542787660400430346016877400650358074240723199197529312753254141264346956552631006744308498088865611295011333159566785208108549508962357190914394286339691566069142640620546676073023717004861353257793512893022318865228004527581990142649772220249683724738501937113628752386316919627245836969527364067101783565455964344920961112743830343333184993633188471812894145500904480259860990262803307804424088860831321663195590514793779116843412903664414574151962893923944631776220792181138403165391391569142826499815750871824365418496671917622717750969150593637661174816469422473324821602878791561059802449549397288151980331414376886196913046019900424749332507863238774940553048280914202052136637203714768734373775068784038555771046526022411938158947123842173427068685087239420787644443551339527606084007443714493357996796869801908410173774286490716888836030827030314760169240750187301923426835230154819296292667321839989674862846241763777235264265272843015120317247029713668666589409573193198068646064133128101772953010757920067551901845895695774128202653965172075419747945135884120588245442040374501910295709822636837920792704030641118085467256676374301809422746817042974662966713768309259701354893654042999569826778853013201733101989001878198845705526187748264864352768450082202292733136522003622421232279214881933326673156690917181293032744337504728470575727231371898727695469)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [766338758946249085630226865594661691804895056967815548,766338758946249085630226865594662282226911763724816842,1043086267029936582978526552429366783165971379958043919545634568423044437529063170735459848676,573442739686438487631031984894588289586521307481530568000830876094490277351542787738092959110512332034559]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1238624119615372274126988009709893655732301975543821210984818823882801017742241508918033896457755255980920008486160460558952691417522403741907304980213410344465892011056523348934822211460221625806873325021151269578581754597352874597241828308874737753413016846171609066137899095459465822684107174797058241312102640884612175566382719206290934827112590778039128685428524130292404034529152954502899728889322097366588274299963008916991213348279604313202603594663793044007302810226949985641818976002841567240413844125213037029106695162690150581148663145346754775632325476460600645357316570680350546349428281983747332032395477066206894731050577536542393669137875888959184770986476636853245485944413033179290822162897841540511872298263851617376604457468606890997957575653832215619226244466350676946515893140253979364520304447195732146121799175386290172331749187885264335174469073413720619127958585179435157173637639189611255275002009441409705206642023088054019440138017876781520993956144304762155089115242627853667665611531455889793478581850205153893033050594268383103157410905598924049677739781138079519156641902181223995643814658524805728216264024805749354926559410508576281784096461477130548389359897331197242158691413056606308437512040981292660540551730727087542665250002302680685739595093981348983935757337116631860190216510478661773731779816402929541046800742877437682869012895263218959596281518045893523579370272008802513793929267346972096057394173817889634188955723394255093334275257917945260636216887009670567624989202624370507612724534896805499974837468883368107792828041299710838879399905079127566169100261027098310375040918205252127976717660422205517074338155523517077231438513825397871957596903942865761986173157353311461205579359370687287012852323205215510378319321291009701852783593878287597401009925519099950662233273128610747678580244040566248713401812962765977973630942593172291187205176969039760662323996326724558503289076900567271768348943798097318968104626121189684846022271373241387293744228458267151131374062726660803400419927415206690728585632317074719840131914473049694617375907000380488631021570563947315147736694727480736230416342211516160868365604469304626053608344070123094117174474273106553128839720249996641998745411467274508570715492944363259080032869736460464908931736868152751906082323466499404957984862825735798396308493124009252907751596164416405305282740688876943963941044745353125328277464037406579308616353071978547940950211205040806211745825856959725970708841083927903435123777839412810628198930263657535715433967242264515291756979704899786594116731653540926483179692194573227986572483686299162522730200946432084397097254351264747800235258474038873657191907574618380706410772902712944965159607917270514306610622817573581460098596485)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [93547211785430796585721052929035851050402228523683]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 164 s33 20992 (Replay.Compact.unpack 164 20992 148957700273248591259545457211629836757084369004096027255354636435717343661296975805135337362712108041401692251483486111341188844527513190379465999658665545728315426253522180171262570212103161927177062626176054132976701352771786591167080224294453503981667312990686036793844008484287010636629341553318401870127163385999056100548635616780961756571904231299143633709018335512359187599839281474978268481388095891172028016753445580086626257094913970182724757791905111793176426998086228803314993768106162899579802281455162701305871523571314378333084394889995198356318868839875607788810405072331209275864829329877783143387989051373010364362916876709510275133953094692337284438604701708747567524160243559903585070662196173759289553276168451581820496070414050745317821812639407573259944468705491814245713411488406986335645836591646546724039299474295778247968714282164538580861)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714988402621540905209627216876109406842117771639115419023567667448512512 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21155
  rw [show get s34 21155 = 116696714988402621540905209627216876109406842117771639115419023567667448512512 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714988402621540905209627216876109406842117771639115419023567667448512512 : Nat).testBit i → i=41 ∨ i=65 ∨ i=113 ∨ i=120 ∨ i=128 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=225 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714988402621540905209627216876109406842117771639115419023567667448512512 : Nat) < 2^k := lt_of_lt_of_le (show (116696714988402621540905209627216876109406842117771639115419023567667448512512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714988402621540905209627216876109406842117771639115419023567667448512512 : Nat).testBit i.val → i.val=41 ∨ i.val=65 ∨ i.val=113 ∨ i.val=120 ∨ i.val=128 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=225 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
