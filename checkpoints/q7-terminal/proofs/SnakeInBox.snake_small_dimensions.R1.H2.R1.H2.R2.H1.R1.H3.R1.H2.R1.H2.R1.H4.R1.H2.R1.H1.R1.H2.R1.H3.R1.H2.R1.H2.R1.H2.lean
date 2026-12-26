import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 13745036271621) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (.fork (leaf 7526974222789667537028) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (.fork (leaf 88520417992845) (leaf 88520417992841)) (.fork (leaf 114909770817679) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))))) (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844950634499)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301523) (leaf 118207768879251)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 122608365592719) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53330676293663)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (.fork (leaf 1335331) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 54428711542787)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338443943)) (.fork (leaf 127005338427555) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342))))) (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 26940786663461) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 8560118009301034123428)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 6936768500368374268044)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (.fork (leaf 61026184060971) (leaf 61026184060967))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221931) (leaf 131404458746027)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 62126769446959)) (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 101716973740181) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))) (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (leaf 35737953542169))) (.fork (.fork (leaf 35737953443865) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 1531963)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559963)) (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 68723839311931)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (.fork (leaf 139100905971885) (leaf 9298023808194401632412))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)))))) (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (.fork (leaf 198) (leaf 5839069255))))) (.fork (.fork (.fork (leaf 6912811079) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 48933703852103))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132727140427) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 121509793849541)))))) (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 132505178546321)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 51133264076883) (leaf 51132995624981)) (.fork (leaf 51133264076821) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 119311307530437)) (.fork (leaf 117112149942421) (leaf 121510599237829))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 48934106587207))) (.fork (.fork (leaf 52232775721031) (leaf 65426915254343)) (.fork (leaf 48934106488855) (.fork (leaf 52232641470535) (leaf 65427317907527)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 53332287348761) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584074776) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 138003542139083)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103053766869)) (.fork (leaf 123709890928845) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099679) (leaf 140202699612319)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 128108474179749) (leaf 134706081079461)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 65427854647335)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 57731273498665) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (.fork (leaf 62129453998121) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 141303419314353) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 141303956299993) (leaf 141303956299961)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 136904835801273))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 68727329366109) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224653533))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358985967) (leaf 141304358953199))) (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873)))))) (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141303956250849)) (.fork (leaf 9482770506746634698944) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3547567)) (.fork (leaf 3178765) (leaf 3326221))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3195157) (leaf 3326229)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3424537)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467)))))) (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3227943)) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3375401))))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3522857) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3391797)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567))))) (.fork (.fork (.fork (leaf 3473719) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))))) (.fork (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3424585) (leaf 3490121)) (.fork (leaf 3539273) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211601) (leaf 3227987)) (.fork (leaf 3277139) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3424599)) (.fork (leaf 3227993) (.fork (leaf 3277145) (leaf 3178845))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3473761) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3228003) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3539301) (.fork (leaf 3424615) (leaf 3457383))))) (.fork (.fork (.fork (leaf 3539303) (leaf 3359083)) (.fork (leaf 3309933) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3342703) (leaf 3375473)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3424627) (.fork (leaf 3539315) (leaf 3228023))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))) (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483354682) (leaf 14228185172)) (.fork (leaf 15033491552) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10604339230) (leaf 11678081070))) (.fork (.fork (leaf 12214951990) (leaf 14228217940)) (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 94568469331996) (.fork (leaf 95667980976156) (leaf 100066027552796))))) (.fork (.fork (.fork (leaf 102265050841116) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 131951865233436) (.fork (leaf 138548935098396) (leaf 139648446742556)))))) (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 100067101294636)) (.fork (leaf 102266124582956) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 100067235512366)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))) (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 16107044943))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 3] (by decide)),⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 5 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 35 2 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 35 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 48 2 (by decide)),(m.bitC 49 0 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 2 (by decide)),(m.bitC 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.bitC 58 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,151735020720142,46182978195471,81367350284304,151736094461969,81369497767954,151738241945619,151742536912916,327691245096981,362875617185814,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,59379802542111,332092513292320,340888606314529,464033908625442,393666775060515,464035519238180,94567933251621,94568470122534,217714846175271,367281180872744,376077273894953,499222576205866,499223113076779,499224186818604,23356280877,27651248174,27651706927,57720213553,62015180850,53959954483,62015639604,62013018165,178140481753143,230917039886392,195734815412281,178140479787066,230921334984763,195732665831484,459649822396477,477242008440894,512426380529727,442056560644160,477244156055617,512428528144450,512430675628099,512426378563652,398961164933269543421546566,58794086471,63089053768,55033827401,63089512522,63086891083,34536232497912903700557,204530908565582,204529834561615,169343313154128,239718501879889,204529832726610,459650896138323,486040249208916,521224621297749,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,521223545458779,21745864797,25503961183,29798928481,21206896739,408630210234900743977504868,32174977212080062009445,195736426352742,208931102888039,261707661021288,195736424386665,208930565886058,261709271634027,208930563919980,477245766996077,490440443531374,543217001664623,477245765030000,490439906529393,472846644777074,208932176760947,204533591281780,208931637792885,490441517404278,486042933760119,552014168559736,486042931925113,490440980271226,490440978436219,481642737930364,552013629591677,427975384820241810414702718,34536448719079703908479,244119770468480,226525971714177,244119231500418,261711417544835,512434434576516,512434432610437,525628574109830,543222907768967,525628572143752,244120844341385,239722258862218,244120305373323,525630184984716,552018464051341,521231599505550,525629647851663,525629646016656,516831405510801,31947657362,33021399187,31410196628,31409672341,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33019236508,26577834141,26576785566,22281818271,3664450022650534889795930886304,66311590049,67385331874,65774129315,65773605028,65772556453,67385397414,66311000231,66310475944,66309427369,67384742058,67384217771,67383169196,60941766829,60940718254,56645750959,302267762492004626020765872,274909317206193,274909316681906,274909315633331,257312835670196,547622564827317,547622564303030,547622563254455,556418657849528,556418657325241,556418656276666,538822176313531,538822175264956,538817880297661,279307900653758,279307900129471,279307899080896,261711418069185,261707123101890,560817778692291,547623101763780,547623101239493,560817241297094,560817240772807,279309511921864,274910928015561,274910927491274,274910926442699,279308974526668,279308974002381,279308972953806,270508584964303,270504289997008,556420268658897,556420268134610,556420267086035,560818315170004,560818314645717,560818313597142,552017925607639,552013630640344,379611858025047785011482842,25962752060549764190518612958613724,18986355933254229854498149997875423,374793864665728548109258979,295012731564574974149791973,196734912055399041382967610202922291431,2525699939344351588941450088681,25962752079892577304352679485509867,295005647204103767823323374,3367337155829698736959615799535,251482546378130106297258225,25962752021863695240977312612389106,311907879299243541086212340,23909610725211147210997,2416152823,4026765561,6174249210,10469216507,36780085501,38390698239,40538181889,44833149187,3490025733,4026896647,7248122121,11543089419,37853958413,38390829327,41612054801,45907022099,129756600832276,129757137703189,120959970414870,120959969890583,129756063437080,129756062912793,411265941475610,398071264547099,398071264022812,411265404080413,411265403556126,391706724319651455163306271,33650680691584670011680,31289353326164871090465,33650536567599693697314,33650680682787769553187,394124871286943072905269540,33945864629959086248229,191337842970918,186939257491751,472847183614248,481643276636457,468448598135082,481643813507371,472846644646188,481642737668397,226526510551342,222127925072175,508035851194672,516831944216881,503637265715506,516832481087795,508035312226612,25962752060549764190503219527389494,2525699939344351588937154498871,25962752060549764262585005237047609,2476167837747515523381427867962,110874169659,86178107708,2476177510334501902959958921534,379619974628471217820340544,257527913381994995692802370,2079954478262363281442927644995,2079965361398734984301899256132,276870726549865660946780486,3109892780192054758674024436039,111947714888,111947911498,110876397900,20203726429766389912307142815322450,114094936403,4209126706414113260082641113428,29856974723800339790458176694391125,28558900489821163078034899138744662,461828554846805744978694488,473913975381508598435877209,2476177510334555939557612818778,494455678061052546466845020,24339961177120204072243441976840542,2367220645020199975997378335071,2060145022143449308805405741408,2476152119350389026210031047010,2476177510334592010144664064355,102822875492,116243075429,301056917940763964056211815,291385511383846930658562409,36750364204313750999403,461828554846805749273661805,278084965896596592349352303,33650536567599694778736,31288614639056880046450,3268312835528038054057002471796,291386101679666085457367414,126291426936989628764777006963582243193,110874038650,1709784646780773366659653855012440492937596,102284431741,3773395991840173693419877044606,696981374102783336584288512231770890441087,113021522304,110337495425,696979375635865440794415236090395668844931,478750269027835068952154500,484784271504135513069195654,102285480328,301058098658518453699350922,696981373615926277934134157719443315626379,2198811231504886504404969623948,113022505357,27747218134252147839375,8600633083084024076584563507335572,2466236504464184582819367489942,470287788290532664729211288,67797605706495997883648211980384342429,301058836672367999631790494,3070244840157428127491185906079,83086648552810605844948581005076337060,24015492190628864552925920927945125,85080896402656397139494066357909393833,111948763562,301056475002715806500065708,25475914766627096899847914416869805,3050424501049752422387882791342,102286004656,37192671763905632932274,111950074291,25151356591633120091278263918105013,3783299521305122734857978089910,3525801946881099906468214346167,3525797111177821447951515521464,4169529558678970041954773569978,114095002043,102820712893,102820975039,116242289088,284125610047548079492993474,1881880445346907620353327534531,2466248593722380715915632447940,297430878405763610013012421,696981374102783336584288512231770889916871,37192671561568915329481,3763492480381408740881655828938,302266581756288516842918347,37192960000856571285966,37488324078818037895635,555392668548685884668290331002590109766101,25151356598886822673028004585443798,29856974740725743986936144111047128,244588337076039802588686110225809773017,3793203039553154298817187156442,696982703330798953933988280747377105998302,30830530399284500837764638853992927,308312391481982579375968736,86177976801,3080073407070967122474071757282,301058836456188620449812964,3773395991840173693417729036773,70456386216624323759461067773664432617,115170382314,461828554846790351815905772,24177890131257704209623073411109359,30992789678531565876414272769593840,479948568225676996370371058,4288379048182891887777912721907,70452816175774495827795735522111001078,479958604479581744309408248,400169500385016218778800633,70457359891139638563532955323616924156,110873776637,24015403004544226530929624579445247]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27386596003440674495039361603300798527063193082645136021854021024339930964435230978715530601014562464393516040305919675267517332638653222876207957264605922261073543181232017129649457458287388519252928865298043969940669723321577279062773634329704103913929926226207865145799436042618039820332312397505005377411381123892076085972986990916649353971920760951336512321324032545043708529255719554705365371323465427903274897023945483356200331587885418541620323634366485622515427374528734876247766437919967308262911372529910814701446746253066519331265755992055705090369503304558360461513808046749235844576991378790433144809512652969087878903541878944905471846478411872986512921776677236471989267334316714159598671782547948312893766000896263046581121934159038239122021536465726474258606466293226572873687863279260888210545134875280462450025983155010353966949814347670266528430863684089274963420310586825731915707335132799530705138185888711651625061860597116251178410420403962802715478047052426855691862228940686149316892016420310298733322959967765672440824097419531349624011433074329277083334752938607147629071321980958390599793197771574082869078806971344052484040454431972520152942677097011793639742638321287702503136477758782546805650087367832950745353503033608467908446784708740066853736559467699391969672529503307192694532285938537041672533702694630299711999932341087945892813832275057418677012597066488165964238019394914917381183448668704847829992614606777860255394459795351688503852039397940006695093324712750115225294048236192490692999278273435023662388687682179986670397859418175931799552690526006157691223097754071246049004486651524644387985355387141815042207677209171272383794183985781102221758077546763146228179180754080044618901385085394307588548777992373768019480706445809011109202875057542518774661809547020817654780386504174274923187495746959008152242140259834293918190663628849198207211799561721021968088999776667860681384759217613680049470306716661090705026876559317600257678673353687048433413256608747814989882628668278822717083754680113312468803935249822418472072794291556204524432021235332006038323598571114839692281861735024778131912851245356954736250397410869456716155429473028287283993071042151287380940256852843901309782872602684908727827805991541310223336665097539021394154608240820508780066268196933900465732258263629597858687416228273046293988790702221695635241783142682564490445504157582458492163091103384459499235846973867496867508452619847475294182901038789469156536315222626124173725867945937916993205983682103797105314057005581983771384580456425502057730823798367844805155166244936831447552349391533262636215557824566933932801484940014028547924245007505943552601784587804749735311471092791994243247906253759853332811579988434765532205782207339937495011217001056964227583992858930694685266204478489460244020077470430108782790029099587629230788659324302955512295808151037085405400996511069868405581654563314301914412526645347513174192410631734898434957808219196043871675378147161647724226366774720825885134295501839837650911047765000448933827195537684902009350713609954256845987413216591944533589604881640583432306828682620357836590988669905180598362646010814577194512059348592321376586948907365355159427003735882877413294488172731105387614945118704176077591611139846223065465211518420075458362917562271568715711065996494166215710536832934066700911331427135392523409682710794538430017309111554698210889727867112076775540263449907559916956280657697891041136181082536054640469579264905880048529676027967302716980525230110282235222832259622784946577321454499183100684447644822795352208000578179501963201243376012374741054642627442281958091296643827329274319933091459806006320929573516520408361890990966103775034906817932793904582564557634244780917941384529295063933303849501294449990856601395777536193372556417026128133980066815185443625655580058213102297536513674538711608028878149861745926974941693463774157430340319878827051801007557109170456637199058753104905929696022764247232912271755254381146736435069701298772229486262572162292438969303434016825190996956189271731394170376712729701417922244648284511132877764157864386047869199317623909405329879418876216195409931813702840978064342139513083086281068110913932277157701875091769098005367061919475263420821669124549469829716913601309056634134216973727388895541454537711181464114500644780703219714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22717170333583424789525594194350593,3783299521304960605267365433859,25151445798269497118827035401425413,2416735828444972180940004954630,114097164807,195868859424670205243167241,276870283918123871910334986,116242878989,30830530399284500837764638585557518,3763492480676610742045980365327,3783299521305122734856098255377,3783299521305122776637540635156,3783299521305122741453168022037,24015403004544226548948421135438358,25962752021863695313052498836361751,253892933046530587658666959617190629912,102821302809,696979375635865440794415236090395400507931,2080014525801965732134944946546010033033757,31289353326164871647776,3763492480381300654491941311010,111947452963,3179160593728676871368181158437,113021063718,86177518119,3763492480381408776077034000936,374776154674522877107835434,3070166259093691429063660081707,127895220370994013727906730510039206600894300590639,20852783334452464924625881526833716,257527470516024240295744053,696982703574227483259065458010140110721591,3050424501787622185336264856120,2476177510334501825987165655609,114094019130,113020539451,110873252412,305885979634672033417990717,3793203032468739777818263032382,302259497341767517918794303,25962752021863695240977312612127296,109799772737,2080014525801965717620751525415156205392451,461828554846790343225610820,2416716485041508486718147039813,29856974723799011120428926998319687,37339633152170875228745,24583548243775866126092999677252176,696967412583903376551116235834102146798162,25151356598887265412911167240442451,4288379048182891878979671691861,4209129124560900398920001327702,3793181271361012626553895588439,3080149569840360739476367479384,25962752021863695313052503131984473,3070273863969513885511768937051,163514598081719703039442565708676731486,34831632655246777520736,25475944477188039748974511996179041,3050424501049698372594478256739,111949288036,3070233959382329738058779628133,3624823851101936661010415194726,297428516934256594264887912,696981374102783355927101626065837685215850,374784271350003903954096748,3793201823100090208032274453102,30830530401702795198825277953577583,3466348180898822679940456747633,3783299521305122770042350178930,361484464525216039005655669,70456386216624325530816945786311742070,9317956058027188911068416241286539404453251273538647954042,32470161148251430589052,99063206525,696973397761173752458366480077895551160959,25962752021863695096846731642180225,224883225155995071631200898,29856974723800339718409370964759174,379620269776376397172642443,682521271592061138140435984885539501741826835275977357,37192743583977506771601,37192743713720954688148,17039707665120274029452260965649984994149536416,26043881735241000870702729293337260,85080896283817780883480220993607144120,138253991942917700901246200487795954363,414712147810855180853241985112982291653673880855689374680998712034,696981374102783361978372380764608531010280,51628990849502315620770582465175235706629824516099388176470814,116241961759,85080734054267234404707669726008054568,92815524329979949211013801630134252018605925307180,6130718568842716715837144479154074700568412177562327126835,85080896283814154106021368309990036319,8578337504408206860137950693332725396923473245916692752267996442852362692709727021000363086844927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 33042015166131298265003187495772030422748583910170313220215991416492136819317033490823166645273583094792718767632267060229538080789058469031642503389822721893031641618993930869735911282674177880202182370981300454948133552361088266118882265985102057304756523195839512631638807414179233356437628582977720300242038120035794773688830192308781175060842570747100351457286445883600794840495195223432046270332970254053070784456417582583931331272598073590411574686936188141999857787160717250950613675795353539998130066764255599787294061221926534902214304914170182215610934726049716529260102219730511181941551377136730806145104359785838746082259436151194466812285609563635523625184426767591338655493542160091565601087465172099656237857647874926189344109760181316087543229645922871437251384955771432555557061253279775868455214064809981792469382861560389218471883239592915770029703212068847749052589362980671237321008138944924074914407145759824475627448671474501920764827185344010138010540945542062948225121277914619759551808195146286062921484567972006343398898949137770202931171720569641269634862723496243577179102271534189654434590457220178120176994518374561300872775453178234752266312650649153564592564825293879567423963018096793425195527581044618893939344766093805414157922471134996361705429018832301229115954189860118748890797982882314068532088265834827117466366846116409837033599696667331958556873083499983129180812258759792973978400081803156997876761591856213504911043533424568219457893773255295275062459397103959742700949210116257105565649431088158411799927814860934467839611467210248253594795471457562849352712889806689563778601395505532219253931070589630346503087392118513409049644329956784956797876300218003687224777941544684444490292199329172730570592344707369201021845981479095260675401282328477230215794252713885741355766301018119330156091379503903345362936165140451637137557411167927119066613203649473159225199195193165899112556411914935269703605037842855517066529973907723998525715177523839760026109496025849308648114354219421797831743359559574511042441460962529162561830459714802682811081248252124152590215853978948654780351542599530894743382550340724939960095381359561358580153374129801202031606148591114396243566945627190770735261903473545990889625320040652217732635848365343486993929605639476697477898088768374112859806615499399446436362849879236953087482833081084358402875152738594685498900873428519833573767543253669077063156073722908068498312582165741694776811337508512132558545771855036533788295320716631365349017970185219924431075493402438089450467073638799331601895380833716741453596737156158419515683609080668085527598802414659260824501060639044066554499229987994939494970794148982733633424386848866102071572143217371612271137684516437284753469342690594963966336910835694312775520107694140048758222587608143338660253069018605427140368758239035201605101819066087218770576307112745011005748692208895150294992154284397745737045090743042933582215248344813440308344059153470945191601173489356151625287572277642293741663241632731154540747286301413649704601743505714834439697511293450553416444636939132519173838831568339159346412609535932529042404619391814037436572253345363265578)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [11330150730907147903181079013224101814379779084,769331914923923640365565539359500352938662195234739284,188614860271684261275112541,33649779844097590301794,35420667275173707650148,26861378024972473799782,20284846164662158320711406885868649,696982702356688631741398027796764844823658,11285538356791257764309948971861605870817875055,696981373615926245292694270235690526577776,37487062721259958670450,220050178208687569570337907,33059484033738884519029,257528946796050265823351934,3773371812585659403318149387391,3654553752791684163433583875202,23909772878986988360840,32321614270791040504970,37191986873674107360396,3763492480381300700669818606733,696970071039894946381681397786508253992081,270822406301289403860784274,25962752079892577412450068075025560,304672329250560597161809065,37191554706249824998571,270826244341085788651361452,253900722036519262069841335454448719022,3773395996563116707419159270575,3763492480676610709047746139312,37486702611429177889970,3763492480381246595901639005363,459410703171527897864082617,276870726549887653323347133,10385851581424081578169382155883714,23204007622672750039024606754149572,85080896402675740690495679971961869510,680637185043761743939122031412482794525895,2416724952245188739340851320009,3773395998924588214418801169610,51629113479081157821582205728700978418074902830933210458625365,85080896402675740690495677771059336534,5709671416650001142840272022768066078206072151,25962752094399687247816819125556585,374785156793719442012575083,2466254643221347166923028043195,468280382616925646485327670351186534471112,282920816586768156946470345,2515764992124333251796575065546,2515764992124405309390612993483,2515784337298990773598057010636,301058983453555100071368141,278084522940441686430324174,2377115705658155273126285284815,2218658173032152608243228480976,2387030109256473946003744888273,2466258271770738283597288838610,2218641246004390461198912329171,2278072040624018564600384329172,2466254643222373994235138282966,3763492480381408751883483223512,51629113479081159471891796264586582480028612290144721383069145,1399409924126149858894179022449901168432608,85080734054267233961337249629098612193,3644650234838908650420291540451,229795026691305124798512678773942049105300009924475635512025578261950794765823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13270405072994301224832515350507519478163921616711753054562026161348055218732474653059320636402903767740794129591304226808947436174878046962834946163462968524491274825077918841781102180356170601618727534040933366002562114006507827018109745283719011253794329470221847486238335384163098007840750187742661142691258137860195201881837006612333137057059724022906993693776454429507613809366951824143052882478310006292135607463564489414136863354043411770036420720377962835905014298412372492374669337493893325575293352273079196506459118992932572138955404584140021510847901541853421347657649516032562609389826678352698744321411701982590437034357127888482628038427243022739796272297089309275409675706006967399406677819271982326635070628128461832069902326791800746571799127367028060763989501030290096433876981021494034389676099322546533931572034391048399621717869497154021921186911991611530455126124338574540637513161119885424537866321652865233411689903200507530110741461381551742765537179827413912621060852257758162354487863610088123535250372257448365043103520741953660021122567250570319904178134375593063904215579947135548754779637869162701178800631952463912845453139922561052119894290115341435683230962172901644068183880814308370036534450704737562286287554772425146656045137251554960512482327721173875375675876673028412351983326107108654568630750170773290204340669656676796848828257475928576057646870129444572822936370515920091578004387470970611203167800604195664999420921885363614430041387126975772596110691743725024229678620988677487206904649278634023021192745156779674168421742743661456093344717818780430274724078238589632959064071963016206635490849911845336931893143773193204136637161220208619968362886764369482051333246690895370089744019531292886515672961877019775243589360338456890398109804244480987528371588769335447958932324964456629327503946846631254999955089009508917050903788014806214641243579839716830730307942188070464809006499132208647747413744137662459102246582301759442635783457607771029417532596541354589002560382431396420677973846494428953027126957358326179471925067777553973565651506459180194098519853663739701998212074703907011304599237983082245374284410690993427783251538713455266016651986025828522594355956431962425606699360210445499229998752843236264634737981416650590786753477984117570262024477091510088777647453412311490933839630121008890892900574387487089643921416369179998663428046022935722664573439531957310282033288497520356931525429226593055096245501364673115920622691599832536167097564858793357038585038153854507348052487870750982549545026619993684971508875873215699025679219973934815366348670071446457442881651052883428581565203266418574339207151248427309348604904325122971203278336143030295018268604871166170532840862948313723522880643010864255523293979183313744349321264664957560661715208995668403402746457577128091905982232777540763932831048009203929385130536235773428772155078841628948123595403960107420965859466875825462729475545927012463261151860169804230916471846135723501521524517143083481758577199929807651882099024148559906660884835386810108848734701882892)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302382016489399148142359097741818654549096143485552956972,32173968282603196323373,32174472685761461818926,27451601799733551109679,33945288098829449795120,26861594246142497986097,34535439789602838222386,34535655962384952006195,31584104822205959607860,29517817271173190391349,29517817253581004346934,31584104822205691008568,33945288085635041662521,31436639013189729228346,360275537912893099765470779,340930363327552033328272956,442485446296811935570007613,360275538129070279925765694,442483380261475680100226623,336094069753274360757032512,336094070185619924984600129,324003335781555780356019778,355439244482743809409619523,423142632912737698656753220,423138205676134613663028805,20203726411630140552030784188192327,253902021312832249476519498,2317670402008572980256427611723,406213243949297436000261708,2971186666981249111185874327117,3109856503562975099229216085582,67796956609947007405797159546214553167,493256788495342665231177296,4278446517043463291804777190993,493257378863210619048629842,483583611051007752809289299,4278463445251997265129083442772,4278468282136083506145896502869,4090301394983969988251246466647,4209138803052015969734732486233,115168220762,4248735956100614165207198209628,113023030877,4169507793586349827613654259295,4169524719433412293938318612065,4169524721794883800937960511075,105504216676,105504937573,475112864947218479671547495,475123491568991181428037225,106578024042,106578548331,106579531372,106580186733,479956833592163865285170799,479959195063670864927069809,3931849907134657444862888711795,107654649460,484794307758040261008234102,484794898125908214825686648,108725245561,108725638778,489619974782594029768021628,489630601404366731524511358,109799380607,109799249536,109798921857,109798987394,109799184003,109799904900,282920816586768161509873285,282920816586768159362389638,282920816586768155604293255,282920816586783554941097608,282920816586768157751776905,282920816586768158288647818,282920816586801147127142027,2317699420803900954982858233485,2515777080644479486748745668239,2377127796244516895956285658768,2495970040015913402349822809745,34536232493501968684690,30255578934535570724499,34682797512225863112340,4863988760683452055,4863953572553266842,4863988756925355677,25680714368654209062560,23319495072034088425123,25680678313468911031974,32470161148247404025512,20284796639806441709928708836300460,1267804147680352996499180033710,295012731564541987458782896,37487134778853997385395,37487135036140255418038,1723408403692193909041206793914,295012731618624756815861438,2416697142818690463010056738495,2099742175634949512620741105346,2060145022143449308805405611715,2436534410725430145565474789060,2416735833167861145145346496197,2525695107773648276458404779718,2416739461273719756116578145991,4576066273292424905,2476144861072528324441068771019,2317670402008627025684533745356,220051213280179667255105229,30831778316589461103425851427264208,270825064199759061132023506,162185370066125326029101556459362981590,2387034944959824462117971302104,37192960029468036306650,167502525477800362327216208234809530077,27451007124446385706718,302267467019820483630143200,696973397598874853089400212353379520747237,3070244848421623515705372251879,287752387290192760381085418,94230648555,63810651965122397204138449283530168047,80271873776,2476164203885642158507327035121,2525624985795799388758018594548,155536227646769579642156153874609477365,2129510768264001333967905724150,224883226236867782588110583,188613679680063543058405112,308312391481982578569746169,2337456890013122228009368131323,264782796933714012697237245,166172485977601756558102564550025910016,308303831273901288814614273,34978161647371867461378,295012731564508993519982339,85080896313483610685307660606423373572,2198811229143595156785464645382,270826835087190140470204168,290175256011325970941253386,166173297343346817027320409715485775627,1747775317402223755251394926816252230506256,696981374102783355927101626065837685741329,308312391481967185406957330,166172485670591416561234960056685762325,10081102089497421340724027127547248812059662106,2545509405499051036976123713308,34388838702500582397725,2971262836539134610507591456542,28883389355890008650011861386041120,2416730997464582686614689027874,3763492480381300674281539540774,29856974723800044570495395517994791,32616654085183168976680,305890702469599640033040169,3109858921414632362678089488171,365107256982870868519884589,4040787420632753455921579235120,117291216067217618419757989511375169434893341103940,4107742508908418885,17039685887048791119097532441885587752400951112,37045314008291889780554,295012731672674566862411596,1328615238961551985236105982890215088199501,2297893588806168727225953851214,15172846946064592977805315045988180,36455018197933184128854,1285060426603059688524797302272658282256216,34831632655242214119258,25962752096817538851017280992876380,20447154954256206821151155791468383,2218613433034261641730739705696,25962752060549764262578405214033767,3109856503562993133419739551592,3783299521305176813237878626153,28042438110221288937323,3549179592655148909,3080149569840360730678126450543,227305653569584767202826097,2476166622032429292946103637875,25680714168521618855797,1361289658887129437629985866436475190384505,2347411190672011249859039205242,290167581445112009000785787,17363723536375647930634081269585788,1285060426603059688532028570113119282403197,295009779833293012843763582,33208084954392925542272,2476146074573644942872926820225,67797605706495997293460516603259197315,37192905966481298560901,3783299521305176784648696469382,19230042004891512724025267222091655,2416720116099134423836301367176,2436561009897618968197820127114,30992789678531565876414268742539147,304684728399169200084916111,2287990063768852693607158781841,301058541308287839143499667,28883300220580402643788181124978580,25962752021863400093087530717976470,34093618750726335109016,305895130084535885419648922,188614860848215382859585435,4143813095423580060,461828407020607583086942109,25962752060549764298589608973473694,273244834714925284021344159,2218658173032098565047700035488,168167626293139806569753700024512583585,168167626213903181131345639724951934883,2080011867345974132072969990744461946951589,388084079850297963568535462,3773395991840137655824617052071,696981372966780223431342817348940668377002,37634727000958949562284,1792746344074731647347022763954,11107099728096437515151767071385572404055906230,165508926764074110221590550971465734076,555407955725550533873889756378362844354494,25962742176372263129399068762052544,85080571794990405781694210867874371525,191033303612084485035530182,2466267943767591010989392140232,261155133526676654541412298,222466703393909317098969036,304676020545159103629891534,2515784337298990635059591911375,74445774203715787254945616538280204240,3783433726238289540885537298386,23909772878988867475411,5709671416650001251754816520731342320740636629,5709671416650001301324402345093825744422082520,32617663014660034664409,374785156793719442013099995,3070240004454149668973682399196,3763492480676610709049088317405,26861305925593503569886,1383073708244919693518825412260563230988257,34535439789602838321122,275658110444597381373499363,85080895838114635599865756829499791333,270822407868612443466766310,2386991415807583766335438624744,25962752096817538851015077942564842,295010812923025336249751531,2337456890013122232409830594541,19797493857452180447155474391046129,3763491271455481086042254514164,85080896402679367025142574303210149880,305895129976429699126925305,1604558906218305766707298179067,2060145022143431281212756727804,305885979526585640750290941,23909790886787887798270,4090302596825303015490560759807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1290857353448328612247167508758113306991649787177863172384802154475202423005436742246234050542995972342670867411011367184603986133707608216669455772841600341927014944237975742959946523638646060985869587059035292555203089586206080836480715392084934203916237081104816068910746990472931009439969055388268113209646484946388418503415683369623991867279108414218622180921674468486814832233632209109216192600472180884370698008685803059249508368941167116034380513906050546585199326956738835205525505156105570138204641649900769047570014066710985006526203372705802619179845553055292843098674152815358578428725531315968960058089034334472218219822413927390755180211397444570928241116403324740140332566495551329680556039253712623404821930425745917578317105177025108629904221755055772037909046676297174332568390556444915433458784185821155813012175776966338834402300689308936435652429810012698694178789797184400211372584083141482800883773704649819800701255753182650408849396046269301669848337353457632186690002828661300564644560441902255970730082445532890177431590702935891223648342919067288354080440182924744309034000723668418202222776375149928628555816597537031072842139230347758258381897433223134312253981391381388974133937099096550430828289076308282828221155989297233225192750135233523952216699457558829621975620889195111916085927587957722523285168424245812340327489290084008503951117724345569386113977643786891515760288091472486186491092419038855613525069634829381800360640118822395935069700950322658862113397941889824375953045616096528554066677582610439032374408333534331511477459826347644064628161593200811918128181923390061625799513560798875313399467959768290185002828899007442013905697020559779418494880863455545544740376353085853941655113886855602609308715541965918296919605984537727743475910686230186516219104080881833226326970210734563049452782552067819885454770111760764959741435764169870197215057638911976017516483181494235525478628425398640734391474587294116691523271310765909358182432882216150467808879324545136432041712200823175460764990530686315412779886571168499715243258556993113464899899934066558158628547910012297657276021381317854717809973603160206474421527570813638821521793946004841024871314230356076502230798500870231546539722718581144687621302896449771706603035711392998593726323848974306959993003196430662545739783920186679409476799623359647229083354100984864342287486208146414656319880201480988983056652236715202935974517175747910625155354430557225420271623196048916571128700500587730762788291460361512022218595646208902250804264493359565973037278622234097583884861808118417301408243722708922409197508472439551527570240978471592100004607471092881617327371286317007915288751163066900991661734568852184368673495745596770102990905481828666030435666462287259833327113544552109172083400838298201302748417759490526572196680657955419367280123425551167446841568203508596496150179986257170605713130961483601070404463582281925070408206432670000443535823030505341825508316350171250223946577245121146499855725022497494385717215516354886573968995164534225192656806042027153189608166135865216775868662736408949003306217374446997200606499040525729326062156941961140763237849815221682976545329286383441272961271471256860404677619842985604812767384401324328085293401737553929891879126367501456804365895323083311988186613011056765755812081314153583316223143420244216398963723907330287874579133432787599222498284039610513144516947547513532430461700027979456799271303068896309450733578799827451281887049859238199811464921443633239310941049493248256122339388966107111318884868175237651224144097320282243596932052409583660307668722970272047186295609918230995706562122759108415821894962254169462102672423924506173294888545314536236182139304160074202617157520460436684824320223723429995839656183914600101977289600133856100802435610068247553837813144510573308248401118923734270949037696355932)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3179178727911263133164805330944,295005647150023188899534850,2416735833167915194939288623108,2218658172441802754688994383877,1355848464654430051047490533063173717497862,1355848464654430051045276923774328571303943,24015403015424706445376282373134351,9991866436278837767995297776654282891295856657,2476167837747515523384649160722,19554233678300153756698561294374931,297428369414349415783274517,3070244839271966386558696986646,2436557382677474330519436204055,155537363828188413600327572470822213657,302264220284781517201020956,25962128096456822802563102191654941,25962742176372263129407868882032671,37487819466748268156966,1742394604828461926028754881976698865063975,37488107906035924113450,2248773312146818621128288048869790425094198,302267762492004611255801911,5040545601560716992998840440027482803316922424,3783451845220452324605416937533,285334093019179959473772606,17363565088512509717354553282828354,85080490189924980418096507144166086723,13827159004460654736820486876101890863656540229,213351479155266679680882796648219744332,20203666995343958978912835674708045,3070166259093691409269766527054,374785747035484401603123279,295005647204103770776639568,270826097397764715659139157,74445774203715786664649797383481399383,36749301299813494134873,284125314881608709078587482,24014927624686742370886763183380572,257528356446190115056556125,357850307612056555664676959,37488323902894565234785,272040779520321841877620835,188614860271737040517601380,20609275568500769161980270103894118,3070196483124643542324197759081,24015373314535170207209913720805483,25962128094038823589387852846209134,20609404264692992936751776686381168,5709606068474520408701089974772320432886519921,478752777568851908727478388,34388009943404070901877,281709381649664939238496375,2387025270895963620950886193274,13381808374877890243751935268309838320681523324,270822407382285270320552061,270830672082147016885278846,252571494337873805696005995373471340671,2069065681615862216261681204171474283141248,228514579497248394639710338,27894846130026611873924,3644650234838800546445638768774,2268149173217337386396398393481,3109856503120181183866148919434,253907698650631610280138872415893887118,33797822254624552360082,276871759909884328860096659,2931567749578026543114636859541,22717170333583424771511195684870295,32616690140372225661081,37192960029470452226203,35422018535405181606045,26861720371111921391774,37635645810052944599199,35421856282648058960032,37340443892473248225441,31436639006588096059556,37340461887071689808037,2387032527107626828289685723304,35569556421802632583337,1604558904890050121407663052970,19960278086147424687326398017050795,442483380261466868974721196,459410703171512495842433197,308303831273890294772242606,276876482798848542256011439,264782501767774642820323504,459410555597559907776633009,301055737187024657055357106,264782796915679820830972083,2951402603913293970901254084788,3525804362961725590651708676277,2486073775323033812326495164598,3525793483957514632296224037047,162181069680248262223097648416061003960,1109328479248702872074074790073,1049896472307865294177635113146,1267792054142494204109090363582,24015492193048044501874462109604031,8600633083084024112648552952436928,10142324032618538864017868066003137,20528274684314353165447461222389954,20284578701906152033814639065143491,7789386226204146541703005213366468,1355841817540865744056441575282915534575813,9087618921352024811390322480584902,162181069650517147179861609111366801608,84416120145510086074261989878813661385,253907698650631607918955630976775788746,83085512698250258351621328679371315403,57163132643667681455728475384666265804,85080733846238899944036504130804291797,169496854308714830139764693340192053462,2080039781052617337283866620197561972005079,696981374102783355927101626057038639700185,555392668548685893131951695983097139042523,15612209517943605191394862202922440310777485532,1137445807864647083870656279453923267145172274601892067,305890702577699229794441444,305892915610443749014706405,37045548195469024041191,37339633152170874706154,226095842306254599969642735,2505877188731220968510434711796,10884048715314325628350915348443376911242893557,2268132247813176961412035647734,2505820363018980637599341615353,220047522994438063445121274,1383067065512405376094352912951174004349183,1355839158516491257757739176835194941217025,2060180080992452322434877004038,696982703574187846202461666431055875578121,691534862065506381993547226121776928299275,279289906552890390252820752,1743228743095197694121862142226,37488324114002409986327,3109858921414614328486222698776,307094018911444295491033370,69429669204826428422314266599288952295630836734237,165504139639996363151761309276721518879,461847149182795861154797857,24340129601038615233457584094714147,696982703574088819461061451322750323267877,1355827192138164516632391992363336887834918,295005056854228226041059638,16552139934422512410727821809162551,2139382856949714265776266058041,696981374102704099959293510582974077507898,696982698705854903083654755735878830332219,3070244840157428127491186432316,35420847241015636302141,83086161893841705527436692252888701246,150907894869622587603185731867889738111368883312961,2169066818277832860359635900740,304676758108457352205048135,10385851542738602978499239236573539,430393531643407235837729125,19797890041790804217986280237177192,34536502762275232356714,3070233967941727076852239112555,374785747035486605189781869,295010370147117765495495022,461828554846755158048348528,1328615239042711351136616988286623524198771,691528875508913310793031386910261880494455,1822466577016127052733388953976,2525695107773648283055474547065,2525695110135119790055116446074,10385851611655196043942966307625339,3783299521305050719057461844349,960849276335010646989219394831348487276977704111643011,37340209683300512242053,3783298310312817347042902776199,285340734711847580704872840,10142324031407546594694035724638603,2377115707429132776194949650828,229721881895328943919569293,3763492480381246611295070230926,3763488851832612105955277445519,379621450331966117467986320,276871169560024181851691409,305885389230764286928853395,165508034357877941549259241934612732308,295005647258153567937763733,37272306354354142867972021413906551431710042626455,25962752096817538851017276697385368,270826097595949486737201562,2505877187107096842091067480476,33059411971728812841377,25680461966938727553443,22433835080338885351845,290169058301530614695238055,4169507788863406813614909299112,2515714207646557479394593348010,307100807313368986607196587,23319422911065019685293,35420883269812655266223,307094019776269566512961969,1230603282409353191006350967718170017536434,1802636564730466371827248961971,20203696714369596246749858442811830,696967412583903371714232239643079863736762,116070898748993955215153596,150905753736704127701821282953430936052896224909763,2832519253416520878227651762629,5709671387402847277358333035455413774404753864,25513133222168874695677458120313057114057592465028437794134483,85080734143406172115689785660422920662,85080896432393562271902303833058974169,494463942418609938515958234,11106936357995843779677305045549503365270870494,10304424798714567805537474441615839,66505283028040727906855855776673368771733427722721,25151445730569651220407800007072226,305885831898583260891945443,275666523384999464892766693,3080149578991026780494838077926,33507808469383043726390169877912040,276871759909884336914471401,25962752021863695240961919449340394,2416716485631804297076852038123,388083340809480362934868461,3842681952546502449131768650222,11107056169294772185209046764598586060370221551,3070273854377098878590574172656,2683990629285135320800701913587,47377253663079668140015343127908390429125779504743385717656127135237216767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2329814526395300014173471952161782120772083961797081293356746950034368500588448575792489880569969041985519192462613829927228565633807454243312491860090332306199202954472406455641677868058572012523436181941543298427055272869873147575912952047884910153006518911736262677392290175399209259394108080327264351750973465253539274416939091481946362540241161564097982518344899773772073165694875940129770936930418949590368713097249562148071386000161857983988455178493164240939278644079482072406447247541913224083497844504940413734326732738448908686853692378000745275644355926758705169193093011693611223271726938007882375114197979853776019645979980501002155966225395249248503192108626243536116703033141035872746159950854201453543493308911772035463303415424744817734740459705226484462407850913427322786675465601187626335962789893333581477750864609104349703330419251333276405552833507961879025022618290425733464614645400327459386333799144863461487589559202320386722149263883023887329294099856952055968249998986023304587901925573143279595315499570157398388381964357662322929734251612079353998700511599173809997137160730433325442386504568569534146379186100360750204646750302860408990883443528560511995589161490633757345054814533752161836593854540652243957025563454072260054698139736820519882417715884460109739884413523046374749240395051640797311199911832299092411357934007416366978381609809569117086957218207460731224578285907949678736169130302988744923530760968974140812422318435359402622551080557391318327766948912743353418267910383413152066264433106407587924457328527773477144797586555882678252747056902906257432253744313053094097198945908242894383232402667374743527115836615181502997421894175727399893788018493348824889434012966451064603820687452128574539655870372374110312276838599764266824823784310549963624535070401091374616806617536141138688249517970104455132659734567108906175262155953131707451680565680574598726778867517265427348289602110617585307990217381778580922265258567260729272625053994869781367975047579828197402947304791597667787529781479792610963662924952681581365134484305559982287640770227998475898871223666979881422585513979796928287496282966424704211422856302661160580340897202833590055934800412363928731934790434522996338358929376982875832280961065656251344738113948032327403383729988015743272056790413080386373528300368284651326556819549714285795810231108431517231335842539990878299900893234821335521525578535718522586741930908357126034092058023066394181044271263524158185600092194734185969138033821577607725319358236099869398749255053203584538826127963829343410986999588691926027254353260687848138061495399267125058246180080632074166556066592442889409291552739425430508876076714864899724587617176852139559773511636201400024065170947384783438426620773300860286989128331244485687302007560124876266227769230581720904025535933353074008686114290793374097305784977879217944440919188061633635401519290119190129117420686369578362199048131992851558728600448521238559397832701818745293551227043856295544618221610324176070547876972758332980004241679327378261622377139165549668741726034027869168411092134474230759392564049585901026350292836554758564661750804509880275403278365174570479534903469598155025018088525402255316556449156548185576591454885933463942783054107123689869638514682843206845453827573893083999027886974804573729247807620313385123993680882603140998438388184509341600242768147165901117664273010447801095069845851948998833606251764135919491340642489947780554028588267572086239646297496659079073387788087921331954746881651063048497186961791045259174021976176772247731721069036620821712953042847102759606583448491388062840616346031798876803774329439973397276488654393189883792228210898253571332766876057029933904709318263116273449459588213975258986984699131243480080364966912460589)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [388114462587605596301481000588895559619829172503748227781275290824556505405952,29856974723797830474765014058441217,85075865770817532749033080858889460227,2347411190672011249870581930500,461828554846766162560096774,10304583293725960377582953639680521,17039707665120274088873382851348301961787218442,1747775317402283200554601264791981019765262,168167626213910435128985185269029411346,23285474029140240649479316111661590,14686178061553964918808936002230810,2466271563903627561574280108765,2416697142818690463012472658698,220051213172135061398166284,232516856279795312718378368984431935757245687119726302130104725507198023506772,253902021709162212166835029,3070244840157428127488770415446,1377607923699807780424134752058422789544793,307093872184388361979370331,516719769405069993941230612841532339605111584609154451391260629857,383170292933779820497694561782765244086701916571966325,29856974723800339592247008747101047,29856974723799454220641849069542265,3476289180570295207458482756474,1916655063575693999298098441904903649041276,3644650234838854613822638234494,849415240650838179300410996046792847661951,1328619227943643237373080599403359978265474,3109815400085126236027799542661,5665004554150949560382062998884515370742193031,374793864827864733374978953,45749042318667342388107,165508034338052766885824985508929739661,24015403058946036005546125238115215,1499435546297498079622768132491608708030672090324554994240283075045677275581557632616525601694,24015403058946036131662312263228319,3783299521305122741461758974883,85080896402679366139698865363563617188,605605137627333441331759074113301608635609162546789520916630870949,605577015524956008267683127116318517067275131454998381512012012456,1355847134290500465535451398909850114988969,295010370147117773816503211,473917517606792294112369580,191033303629931729860303790,2218579583702166693220635777967,1109328481019049873395005070260,28042221911050895465398,10705348713202665995517692882325473695231777722,117291216078102665422525656852680589960493959257019,78429725772089539681106878219762539453,310731276336893188291566526,849412585440368900802466848523251121003455,849412584791272351811988817320238276287424,3971500243473378634818937560001,4011114324730510803615709535170,4040824896299801541337764731843,3921982652528405034947448806340,3971500254099820245943413775301,4011114335356952414740185750470,3852658010328423739553097849799,3892272091585555908349869824968,4050728405987642972412481510345,3931886162216246466022165584842,33102437573460959558703639044168651,6958387909897279970693017990822667154052848588,849415244220879029128342661379044401093581,849401950967306072486038748647070502099918,103688871290144790111308341024348052431,12657332921157891047415158877854672,849415245194553544443146553105021904559057,3921982655036946051787224128466,6958387894610103106052276052816319484069551059,6958513139126598181903083223097701277492255700,466969507413929865673926831856273736115427863613807573,849401950967137695715439116254715748588503,5885453399266913943344266103499429444792056096482762464219,2505875979804860972505930308573,35420342837857370807265,59460533057778070988953911949205910619796632890236150229998562,1742405238652180541185111606708210565520374,48213732416314066664965012408180003987941774110636963334593533,225278304374181648649087603491737255410820648887204940191781254193910016515071]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3383034888106558779957702090650651577256578425345972575956945532792655952047310977674957259724946295595492254287618265635020704731543380693206234695306930286083244978150137811009159589714989342593858357670166926986434614328565427118989626214054449097794503375355074334346522854736114485448578909857671924499170824357365758324525742984132869256546082617334211868347572756000974136127103266474260314987943390350210277181465799234584911802681659018951850239769057439625826289902411992201236629295450574636861852046175843079147750583720248386861794215197126191597417156382191991009024544159201416894712698865776907913013900812525965278882966818033532597610738316344938197747569638723596493396709332754960418203512715619929038206853723180202083489606883993559317030603092869940438855902939941530283213578367071335648161831766382744486173985245547223246392780392473673047134783902571506701131856822456772945495041488824742607764189985754592070530046627025210650801600662669031772699247353436222875716630077200761131574625785948521889233518549041716792816357829894674281669459090264824281161184220121402219387050333227550009634717673489004837103904148744011478328052870337850767844644526898182717587076011934345342769706583739021479320704942219902885293207505731693017976087760453190884836547118096082406914913362580427636439038588315101027210851149169202176376466272888909677335982291393982620789760653076161302517856493464377007722549180388315638410594243861834734839041700628462865361753493847650060103072459951949270329733472052219591157992811644145793351591939716622333820920274896599064091956469017139564923654368383556372197752235516125426641298022876508113282220658490055234130544657963277399452015680803625401352135441220266653069230370106272916683065762315077241077012423005286787755939117768292112140711803968210042155351512527860415566576828729026088499600166619030304748496300408262575437284312903966368656443721276980687119279241546570909128387508666573240300719938625282243920316623078045815879839988838209017721522883086303481112908867527073616470858857879943071976655101247285009326671894643338826689840097632616387495165150774281750304799118359366724095105725228580937764506179979232894921997635338562266298576757609173709418841946168677038089869341577120839202016273063798830708842445020335719427461436077124021432492432454334192828877740097839919968698460136762762343962788796486439441651838865106867229054248510799006963041836137354466731475579051005649108229759488960821541304918707450114669849773529900872374027733596754936201404552120316139366414380763890730288452875199260357267873414036546234290518276184916946561316996668286949847518488381309767858681442825469766791406720908906980639013491956624775235129367840137272859453909776454736215978624029810987973669317456280927996891703861176918721581531372069962575517409337499975892269476897417951529907535236729841491991303031331808540027393898572351665471547991269385624540598259933872221207457881776758361115968653384107430552465553389502493478926493074358779646077493652074312050880817501158762212406714796447367516)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [295009779797226828402891792,1263039895523878129441260299866224791369485469610015962404772836530463103651865932798456175656,6958524029490594052434101684971610074817699079,56377825827973983313160,290168910709783553533025546,5709682299703242670097402973287401824896294156,295005647258153567938288909,6958387899927501728364678680454292187407129875,93912765731422783285111061229343083031845078441237,308312981921908126154988822,18093989320935847619412965905243416,1383065732876925170937444827495326632320281,25962752096824622490822376517246235,302259202175828141595270428,10750255137812723085256547275288498711611448605,32765309057824266591519,2139417916241204947792704412960,19797493857452180194920909369122082,270822407724497255390911780,6958524030821525810249477257100132283347836198,1257883702847407272653900193063,191033302783254999914650920,2466273990020326920764349259049,1236242590072362033366382571112953186400325769807600945,2416724952245188803124070227250,162184315222353895374032518914072780083,3070215825937757376390993780021,26861594019615182003511,274490611761449387114373338842778410299,2921727090159376161704480218428,11374719538242273586275147667808047875784318274,257528946742000473761553732,31436566948994058132808,696981374102753636903678039636835883294026,10142324021732450346710682190519628,11374398296402021657743469043825362634095336781,165508034338052759654557145047929593167,29856974723800044570495393638948176,90989450219105611668418170602738304879617486232916,2525698738978325704633291054421,374784271350003903954623833,696981374102545643634264981916586035649882,647965423574076781441080627798486764690779,310731571484798367644392796,487100687029997315426555373994731619822317924205768915472999456107,696981374102753636903678039636835883818349,218841991898328693008637311,85080733578840224238141605506566135216,422945898487891386480503156763012144640013788812248326733413883353,3437807917231983634647180348672517239881599808991158251533991746084351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 37610206429918851125513729481410489795066282629868765874269925323397260388304560732352483125566572310680656388203706557778671093879886667131490247441752959967020386175510937643463561492922840855812507556813215239109143404022135729818042781096591216749181755243777710930413683961861318807722430354414225035092097454567040727143854672798742148817303490018159341010664871595369180781507747720859983999326764374669803878268823163940779788398541495134075329858854573644056902673732628668139769520780618458990276555095137090639098333165605633250751278451552735379445518097952047430649140119144208160801175428008874118984100827538470358228768821692893955048294263209877822665849230626316421739092749513215154609697721141236084874846395226044785830148576525769379211048142795066824210624708235346685726438260130341824214558323563134641211028226296132853408375348285930639998516338452218773263944712975097974325087080491847615677461059495091430028017461176526418652152593559410887874477597360974995685753527219289260248648203380487416268466629879093600685194029640725796658559683095756761890590862610830268852232594243187157537813015584199409182990663109559094835334112969978721237288671866655521634193400395506920208566309328451182815350862508055137481396847632179436083199123913799753090603530859765054790813905232190909999831047891065805561192817743225090790450726898886125725212274639785406111810685252224868297721870961623426300393176377902050845776145970656908577283556568815520912011414228184748434222672525094237718571114738322815188344898201627909427243955514863083862640473398337249525466061294497871814547017274453745699491188185051140410527882371636133531978821464103901347661520184845406157221648956502126740760390919861638400444207547770592714453928129617089007894863900605812426862038754282846477255669657287672358752608292268487010085644473227908343786033808623618628176603519367461903548648289686627500082731169177467862146317574896611753965257421509187438961343958782963180615730623710859003433288603308600900712570441975806105615003252504708954495687164104498956635601376680892470791427017785749745906582578005456751526863648654872822952311468617371272920181034329020951851662251749794190728163965010984365788012753553949482116644146994462980567462760137309887509521450276399082263789343508515439402752955696948612627259558306951725169873233109554970937979324983612865260883520290775103864044885876915728609825736533442849769549291581794822218854016323773998780772852516344216857790424407785333427675029349120032738342760525524748579421075404671809205912284747793673459590200742207813676601326624150514510539798311343042375922681578975390180605607878263311432048628722351035226948661204557331029641706262505477838382655847439912761453844293603554846102604420339813440233718942950070300332735643745768127575083015964269934541838775562549143165476895082867504154520398735385064467956509854002051694929179161258930019173380685832763765419378446496337210805882224913277746363297177149)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [308312833789489383155113477,4960886911180758387780826252750279321341454078734091549087745460870665,2727365992437775764586435475364630521401264459017099567651779359250797328283344409,229721881895335532666101278,849427873185061764154382066808130265226785,696967412583883564674636817351792330415663,25962752060549764262578406019604175,33059303885337755950802,3763492480381408787072150281939,257527913670236370182446804,3931886165906009633920026549974,29856974723799454256633254908501719,16949807849846022768095921605087410016044850907,3773530191904228770297868197596,17282643431280419404746526927560416,124297503803767901444785423395356286714,18421450109367996951436727599666511014476193532,20203142049525213603399820840279806,57003113632634665070931797894431308158564154154751,18499667235662476670417514005667585,2466234086612545353561018048258,499305255254808662464241412,20852832871399801869550632661982981,46773717399143044494347480686372710446607534792501,162180745131963487867132470525824999277,304676167236186240122658726,6302367047424120391230753942391220923330650869673067683813,10385851615274890025139938101010406,769331914968764696195160393358303335367405532930252775,3138931044100125487893367404670953082552917337849596256240,259945322245334287285592049,30992789678531565876379096182628338,4107749086650343414,1634276720863646549063301472247,16949949407313177134980525199586973067267416056,16949949409972606939739132303647208207826165753,1742394607262568984937386479623791860785148,24015472387221949565587707439226877,22716853391916786698027702912458750,210376115320593132181921791]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 93491081753767471517224909224969356048962782140529275290419251818959105043528007513401920248982123466018186486424855670080803710218064713107840071985918478141129543723331912246985947503879600779753691844813866658933356107060782969800978235135289609932098847288909404655524209128229440437690821389560871595605518725705418873912654669653466442036366362715816509768220617129429821087849040423657055582439107097619577277841516801318466942439947733244671871940699582920598238727689824827186967347582304389150675183900142250465208095663923089568172311348001075787706155867884517096636864147074550630937208024694125015668817286817667844727118824024187378758112630777463351185772936464754776593625115847685223403634026863623738132840752549080056796876326472296835018255939186883679880470590920876671030341298784603793421995390273622567289342154407969957148417937539745870128090832876263649089976362507353922024886031355242679454402847331036872162001468546724821678671509897786711362672351744007385653043351639608242767817739466190928726168926173433041002238900570475779903565513490440212808290321723523318496381517717732172045204347418682535338796555135515655174201732455442218955439019322963036144170942711845374521981783512274739774952809757092421085420260079324837171119942317133260944537799652619276285115291935667714156951834683606817596359283835629752180799584067565395563471382359936618618962447815719245411147439798082942652114664048644125256782382146006196319504196533268180254595992814906778022536114752579285777684507856137698803918780263741693854640340248680906924473389354962918220357274150186461564717277950309361766024637771799447705556188328595943679529853096949295456807493130032221880230355456681486146216387480975166413447140983257561463219031004557726546559313775258040548207994487667489400726559594430264509818976442293938266767577721221432035892467116369978839350894404326031561833479134075466454486599506579382363744477270149379635476244658222973115981234580710301442202460208012949753517089762792447775023587953803462410219963694353473325544311619497934236470050086631547294620710131029728430370808487380421091284765693874580487452288021801329838238881487039778004733651770308628857736394108208691123706673475664432036451560189734948470458706981922447501193860150958116207016079951175634636373423285467815806685917237680656492301735309396817165592241580564315602264536824030087710892327649148356999807666870470026322383983665170864977337034278373143656893381788661360428093223526179846489009563582273690570207965063091827922487273905602014735854331598658479687126114889669212615669284630924679131125151968389609016749182182062274200998711068288177172270379600103077367449656700608949249677746455757370004931159146405244410541298712152648669152921817521323076825440142419548507470861415941590386738898369721595255931473718578391967913302059566481615967646966148510349852746249415156213122397679948829148908613262814790328849515872406098622250217416005382814963123029624047869738818732612)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [257528356446190115055902721,72450228210301701258760147431847206918,2763270775757289097641868533768,206047540553361057245848460719685935117,2248670961509706490331322045985120718823443,31436512846421143691284,2515714210007740720829415956501,93912765731402180251176395033313074022410733101083,93912765731426106355100523519025342549495779303452,93912765731418130987125814023787919707134097235997,93912765731422118671113168771406631128314938269726,36749967916137334841377,37340155633507915407394,37339525052583531094051,34831578539479455080484,308310325320560923475386405,20203617472906831012519182473240614,2169098254481609867387779129383,162184477422205975480544065952685105192,165507709779845124238005270609761542185,1238076662809137005213437435946,1257898205234768078945442570283,3109856503267827205044978917420,15416433952269241792575318232866861,10385802025136883935279261779664942,10142353746806848819267174078390319,10385831768339709429784969992773680,849396633568376725564307410851741938360369,10304702158946406058651975116922930,10142413171556249846133802480869427,9573941134288273868821874663759924,8276074915343749669611879468179509,849412585440368863325766440485143089291318,10385831735697826784416854743261239,84416120105873029470470410794578518072,85080895838114635157125884663571357753,85080896432375420562882314983457562682,8118320681469101571987377024493221618966732859,6958529483312086994286053343655523115944058941,83086648671663730686843616574586757182,83086648671663730686843616574586232895,2248712171553710565360928662068665895329856,33797804233626825138243,2466261898843615266239899639877,51629088959144831083797155851115803775615450012340667806523463,4090226434055945436083524837449,10304583244158525925768669290602571,1018241163151822080064018769269469918142541,10385623761771669292130675460710479,849412584791103975041684476948250951458897,10385623761771374396451268792033363,7258365855067928365268638342530524085729875195979268038747,380175310703648249740319280444387830959365997758029917,2466237717670549623838492696699,297428516934256595875504258,295005499630151183516180612,26947437600780409290134791759129987108336239019340283760055355715661635761,3763488853160777663870545043786,90989360999756699705573059000629271403855879217483,20203072711582468278980293652521339,769331914790119169174381879739657483242609060841660826,3138931044100571780500984018766552178211934074235711267237,2268149173217337386396398952870,3783299521305032704646066971048,37192960029470453768618,57003604401506774526936707316375065249389517939115,85080896402679373814427116549086618029,1023686345798863789622151651039031749124530,290165219415158657712529843,11463966107086838174090522031710536336195494324,297428074212398826846364086,1399409925181498793290914674719799481508280,82961315465910088550997001943995430036201525187610367925035452,15603942082168942729729018070098022416103957196912031537074618127757919161772718039493,28383405301008574915120367350205965369430409185790926230173660096968401371,682505924576021995999739875097123380537307283223224806,66505283028040727906826112573847874250630172123635,422945697620492162918999767560438632391748739750327129146506748409,127827189935824403913199317826892376014968746265693296881107392974845801875353172636869119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 206337910769183421326710349825204817749828534254956146359401141911786976583578485043521935828542383002014635257646072066439338577328696383404655959207865192746814647613279452590238300542016761687218226054829729943545724904210992101712316515892305449678440923963480006525790516630225275587316156693783600032085384416051875080251001360318975656741260141683193513914376439840111850338603129412647982102904904179965308556690538613096921698572712735884612581148280644363981878823359881242370759125279249319404768589279089385841570440374528207624648170541630400103741278318389385461224075718418197803806780011524274017413514493842864586501160041548920748411242899185694673861106006867712317287221908460365143988294804284369443842850487762196560614877158327438105207651752333537505672518735090225728727589079456867555537843103223064015368154424115369299408971156471412823626368248698453661659510091901374055157678471406266386584238415632053573980463017670286056445680382122816538125717865318256365912497880028588247959125715802385022749100552703616893316884657612977913811085794106616825673854071777751406030082217150881722539233935018862002433172280891673174890831262060849995296648440629411164464682157026456376186624069065458259559667027355920453272038120219206970354484582269387101613613919444832775439503761457302547854466455967581236736192703827887885623765460938513583002315789184021102353118405569847270584376796702550703634010479255018384823380558147969734769554654061400364212074532772522844276935487358160338143234163222721812676074682354694597219749308357132460467899332999536296535496407218683771648337880529202772402566269735695150540617609553271486720251986082720788842389516450505350330826140654630585736306077645317576455560363430006888812956513041365522323715460034142392223025094624874530016289221720299024722276812464083469332868057682138322201896589038656334614664849981241623098682384758220607346385623451259992166344599562424962449880361076938724270222356274901888556753379923578399995613375324630118683347716752089274018512593057460924473048105735905191153277869211102162238745740820553819645420393034208641181599211709122656223487076617074685961374754627700834483882185075379698527402394275317298958683488373493474164181455358248065727335958642963007191015099429820404657455991916377208816285914815404085739091995891779416562291645593584204058087052186136986243441139199434131798597391579402493846577424803372989819511050859986096954581661240590759145289530275755918150691770907469569770010131654787653061037770190126786984116073816490708023713185753430911203401721128229924440935846408219889369907147477223663765754535023504190523668373083356700287058435788001965656516678783015540618980929819411073268737492134192616727206776403443832116884812845247911746332581746540777228495280963381698459749813850359523362201164907898027032847528212919014645098404803658007195907082093454665985064472685881550743960659900881284940267497485653991760447432380332682280913097822605758652041994498423206583630787995149683090840514860547686222891071217204564473910610367983596741013645125903422667082893073084851279189588905067114750121353034)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [26861197702846362198570,290173484403285975538377272,2476177510334555939558418129548,188614860127617454395237050,83313711746563531161849071841597778873006963958576,6958447802918307437370203529830940570388996919,155536227834967902260212982032114787130,4961117287443115551391232327433449520647569329234879036000882154218451,93912587015087786359828676694051463880860922422246,3109852884902137712962876285927,93912721129903142396651212668848961726417787036648,93912765731410820233148996986486948768302555341802,3424288438328866559668739688155130691630217270020227701106781012763647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37837061699423123794125465348117149035497101092075823473087882513661297021398500931861990110644253162326002653087696157611927089765278679267384356231889978061312820199685020748262087986053827824341353590915106221947075986026874829619245999733791614545974196299504358896828052352264766959954834607664319902258992461806229416701776222192041108914181826153754000726879845228765831515297867263537937253303242197521130983169214129482510649065150865360739279608061353312658376832345344429776452655494619376785708707964344844210160555609438848328846873203516892410696029208795202632952229657634739255022601359297940584234936621713177386473226601015471380211848223457923512259808813721251689646776431779058582993820832855316674046760883883628694889178282416493715058095127706276567375989060181403360424886020627481076672612504267427118610656494434110983918453752832779321975847200069655836388811648783897785657126499614836941876621725700903954478507612670695517901121990800302507437451336629228650217826361703194045632376061041924637090245675118049198666666082911724467559005482898956036004929550152677128319097462473665392954947535601352449277495585684651472576876423259069484870805174561342835740038417018753416819916266784820697183145932789876756678280248339155935248815241737101884690896492046360203665621312360187183239271621025863719923577999449843593516986940456845164013264324023918699355452851068487109665423995755509664853823663614722597009913105829439897170688467204079742195315094069071040080125076025288049292395515650218430343286116803965557652717738371516104593454837772719982074792346496370165529547370560546065528040380957049792161906539396112420012105792838024854953338424970639799074534166125651197138179689783347399220089224076356150429960488525275871104477590657484241926318210114739966292558933776802020236275519444719129551771585444160243468993506243817631681428982021692307324335362241683003416349318211776884084238573005143213057475326098715259616869024081777005961139352859381412983148815538200447841429758097222525517349400443012737640917432579867033001699189391242902514050997630925089917818438611364626803253714843025170244003766586334687166337565615877435878218849916542491823096650125685432225322521400582766796865004935221487590086888676842963297999804584884458183349393366996721207908292941534015503630767807120634472044757432991350535838796002510753011094927504637270896725555524597773650480245925429918946497502616233542425660700023767808343298817775966268677479435728948467521744826242422200162896123699292998058822988158133211054603467691071948255720419195339474163678816655882685492894482219093735498878406771831997461273073712892011348978865216835337299837009476819463922078820987466232096777017995586397173886056210002024577549445293060764828124466648200855113017063068461319009397917350181928562896721833889437131862127786908828443488113894949177652318487375464452434354154427600640019856)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [691528876239129585007576049655324997461010,36749859820935689577502,85080895838114635157125884663303545888,10385851600766451952113692179735590,11463938844615208295877524010504197139180954771,307100955878227854523049109,276871759909884330202277014,1941308821377711254501098431639,304684285605361614123312280,2074519502297913808192951903103863506019488,276875449258699078823486627,166173459780896683451999504693614683300,220047523444780428090549413,287752387290192793134277798,10214906550054618854015876314643568905031656616,1361294975150035880075801749568467485205675,151546921076557315087465407751392011436,264781025523790604961162415,252573927672395255930773308916311663792,20203132142376645977870483814491314,275661947133089575702144179,220047521877527757765616820,11107028934738715258731196637523852561698661562,270826244305052601908143291,257528946796050266359768252,6958322560395978844039867062324898015043790014,10883765568480735634637458069083190346751288512,2416730996874286876269943760065,305894243776030252389770435,2080014525801965721247528984259043729515716,20527650699663326245305792701801669,73922975527953846867534681365124017366483896752391221005198537,29856974723800339592255804840256714,3783299521305122776650426033356,33507798548936882687172607150040275,5709682303027043301730011855023843929941484758,20852783340490156893750692578370775,20447154954256502023191889649476832,46773717306586240691852218624334817233959721510116,18421635229617928817938947511187146009670984933,37339579102378276300007,849428538204836615002948292415653699003636,301058836564314606005331189,605577015524956008267683116223959137660689351607017848805701919991,25476925075622780022012931720258809,2416744297419774144186211935482,2386991415808124235677608486139,299513771151581187398658446670446005615991314737235255935753790736,14006555826428095419675884380261923514299491601,2139382854588404916955612620050,679629943913300622410417076907478877280578800422419187191490815257,11374741344233143026665970424520516869722547485,15254194488522481881948910810703137,84416119897888222538150001747999335718,51628990807584986982125995605381028345325946641159399949608300,24340010744287881575528233358894466,20528274684314352480884928457844152,422945496753332415170541194153746737419866817536938210798081025465,28383337855057936692803743300386677244889529745177604145288110889187026390,3763492480381246631096749008343,301049243176385011509765594,748378000440514493265217763875086035021233255854515684,301050128674143745096197606,159159039578392505574943710880319459898649081019567411709661859530920075783577103777015289,9318327254602271471868693823467283721509622603772280579583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16392458500530621904599896846164059265123344294156703008086402651369331908369404195492427367315500836651630157258839873076077071198895746578417081027728427466049543216684870943793646674500121572019781250205347660245177791464222075473562919968828866254601987194239548579484100455802356336680578137981678066212914576120904753923148932742894327563464643250686675299175921670106582471691030420485275457781216096645335722451293633193655522454416890437709301880896287816424256754863850773041743111003817461457593066938977202916370266166617881964809124922797096902978749431367763804127370060552357591760973286865707731504276494853863183807012719630856915507680773061010506327567166801013977675418685311304585669888425464579636981359554275277187546786864888155111945574505640376437500886275576552211320331060499832229866156158384323223301029384560448843183911279688482726970959484509808619653456250505159581257267155084807291828778861380087111187861398478237304771532210574140562181269335814502431534768899110072450191753892768294455081396949320418838392122302717827775497722062946215962399359661733599623434455462477021439961661293717304489405529649411105775932560811159257896464561569937989078500737301979722485074035034706906953891208219468638768202414181405737633152466999846893502338866266204439460808058823123246188524520136259402222291165830786244466491955764662317988782123539790221718825511227180558213677338705202643334385241006366046041746282653719871473817485393715901865244459449108682046536139936712232072397554420020115762440422051061458163653735727894791171556399133858245521473602053084228838587662105764603050290955147190461327237093068964769074837335455087350671158836489461101827795517873147633594351028180897968879083615748621114721862300208718013196850160649950795167339545613429222694457659874400227148365761772123146519745454373735904862963752809260961312327347477587844712512530060881121535533851420780791053223166634899179311430996650991160451630535683380746212447250581515724298857824145478606718263627074900216916515768571424163883984505548698372078810768702522430133501023319801353409741302928668986128314924995447697334858375752693507420253564434890855636862489300119307126302836784951188474260320212982714300880385984899667209533780935530517150612696344511937224902088469912869760273773318541080582286563718589916717937497440250276053538581123731244193590038886142607586033058027727239545311090297270168880668900690788157621550803481745344792971087778824497190278200408085054787363234607283014004934921434406869956107754838691615646791415998195377526852076518577126020280106131947563913979183773624086333302159598851435218640826616316563608942094951872359078297983540971646840080437143716577237084099811627744810486358300654775282288312960858998474031090700594329894276927011353763923818178162184521290823760323773899005569381287660378990390608714777408331140569210566855984635804622340836351199173882227670232378991948290634402113631332378941480067572352528479200776186803745082247216667259314074690128164529537807615208984833914880776493872227198564960061)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [301050128674143745096689176,167502525319324692124102191981284435501,92815524330035781249422473053043758935558740387417,769332646120757213110788381590869320182930479478875786,25475944480814817207829395441788557,1230602618687999198556002241396701179815566,20284846164660682256897749648844431,191033303774046917936162450,379619974628471217819821715,1328622551013761495000039131085797730428565,85080734143383199721626390246577940119,2476164204180808097878546818712,19797969280834093634738913020618393,1017791214227927064858658581561290757905919002899261086,168167626293144642125332160143993218719,3525789855851890149130914539169,29856974723799454148540266781779625,1361291648915733000280632564531540670686891,2476148492572930182322506540716,31140950614475461437101,34535710009978527065774,2476177509301538271429877999280,2069065681615862216261681366424210197325489,849427873590868437943871793492894130513589,19472975300166533287449279930705595,1822467786679834455706182002369,308303831273901293109585603,696982703574227463913890872693261050291908,3109856503562993133414639052486,23204007592447390921342438517286602,31584104822205691111115,1355837161104743995511616365411849447810767,208698694095027766174269825507474253520,1137490023062118449377402095204272522067778135871334099,24015403004543193405104728184104660,11106952691549455984723550106884958793809929942,11151728410507038413372391818304173303078463191,3070159005391055660314035693274,1388518230497209830032462206716756895016667,696982703574049205384822085774369082189538,2505877188731220968504529135332,93912765731418130987125814021277523156665746990821,212686865038518680231740483573186864870,11463938844615208295860598604668378117854602983,2525623775984481977979913512680,25962722369331634563323470496048873,93912765731422783285111061226832686481376728196842,769333376871575875239096116688956007692378508593342188,276870726549887625942935277,228514579497248373164877550,218840516320954349440083695,218839925862963826614216432,19148456740462296726808675782371057,304677644146914148392281842,37192960029470448068339,290170534095339431124182772,19148456740461411283093137723893493,275659882268902548737271542,34535439787401395218167,34535655960183509001976,290170534095326230542198521,19148337890964084968898972359730938,218839925989115193715468027,291386101679529702525380348,291377246269596802428577533,291386101247184138297812734,291386101787616093582272255,305886127100489819698898688,93912765731402180251176395030802677471942382855937,228512217863613990256387842,228512218025776562190558979,226094956790444053603690244,211587256515142956725708549,247852817170000828301190918,93912765731422118671113168768896234577846588024583,167502525477800362327216208232658151177,484802275814621415383115533,494473682371538448780764942,2169098254481609845396737533712,166172485670591416561054809473175430929,2486073775323033812324343785234,35421856179289668888339,37192905966481294403348,92816505388583994403276536028924425113750935054102,19067327115347054652525311435876120,2387032524451079467081889883929,35422018535405177448219,2268132247812780589637029472028,18580549281233080221685624165246749,103688383868510519934132201665868211998,479966572986573441640572704,19797483953931865911878680916666145,20203072701909733502237846671337250,151546921036939606610116493107076179747,2495990595001978371716375029542,35418919665189675902759,528238301085660034823961825028714235021494631663686537581691709239,117296970356465528874892171915011720209451858143039,3464769509402391877783134714362400283668793741356592140127926016157522,2466273990020272877568820815699,696969406425897053925368457537443566364501,19797454239743702809986264134231895,12657233855728945638843095019824984,12657273474646496525424750948919129,103688059607461686534560660108513257306,103688384304304099831715761307719182171,9318039867473340079527088642111205419902713225840721504092,493264757777030476095956829,473921944663196409300658014,479966573761269555174188895,484802277039728071873013601,493264757849096867300648802,478757648013721317204174691,484802277111794463077705572,470295167276418912981231461,475130870554877429680056166,4040824899104121039880813684583,849412586657382798040088757530960495093608,12657273474646496345280767196276585,12657273489155673152846862868162410,478757648319935300976387947,103685625549932478767639177399416006508,103689925955632301895366345899813775213,103690169502959135913227271579154294639,103689925995254845632515177385802213232,73926408401774101725068246351558930415994308334861121489872753,103688059746131522083106837242858514290,73922975527953481492114458274100412746391210523892116483876723,103688059746094045972994596294829057908,103689925925910859881262021612893972341,103688059439084916230220288121188427638,103690088234701664036984491982849976184,103688871290144790111236274634217105273,1101538174270895821862439533548414965964613798438250364,103687086091419629838320589221134477181,103688952370260766705426626351935137662,9023800723626554135496662798880921865413383892024091879295,939907785061294118530882135448739313429051478240995200,8337242716933818750070821480132316896531652556224672704386,103690007243752432072129867644293490563,103686761364870283261182918444146009988,20528175650320136010454527684519814,310731128763125325428205448,2416734624242149630103517407114,34156746505225290970786595963873163,212696925836676558186980704946484160397,304676167236186241732945806,1693697842749344786864759777167,59463010004612523887255470909510792072577428290635399833724819,92085487200564193312805713759265012501198303799192,14273696602754760098027559993153110508974253977,165508683375167337294772764128053962653,92085710229792255854226375356314899761403695867815,92816594765805308609923039399380154422053514913710,30831778367368477597800620605974448,85080895838114635157125880259350734770,6302382017585971587053796466584988476282219228149343725499,1904778086533655261884405064653989384081580423454082887630817132916606623858698238,252573766086659362432513118796182857727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2781368738148925763599302651286777451050393031789815592514238553650911357212380308696652935894122266300966640493944744758148449010726476699451491617639420369635504738039685742052410752637348298953182433103257119199581784379271303337461348075939437352651000119376435803815269189511329338419576545787031000409104573631683714521712357747809788335590193480023558934831824847409949006934998239010038406289876737441928241469504213029646411829145479613047079194923368312856613164488903597714279718246181050212744260110634209390967426574793310495471267567778132392232060973611158505995562116837512630676049574449491453170945201789135239309894673392694340009244258653920640374917718936091100907884864415298016690085533971232593333749451371281599449412007703334486709885300381095450607369983158341638862090464392054457116788887658231737949631478579066423134177127864626640505600734531361474430020157205431064041728611486846023772723430604548609242722689013663028594021739700211390088730059197119065478769442306339291971646221761546543229027931879486733322631423729622970091691308228103424208550343350377616912145762509695776702929876518088964866109602316566353819859099566266309101630970619508130034100547675193045112958491607933331220044016935481525102063020639236978110912948606794822382132752461034936160053116122157374594243333927840048789836910261960604124366790011139188239347184356981366388146984551822694906165460254477529580596080682008707037858687215352894887094012643055872861925028142619722573939473431557899114880384268460711874395665529920469598577456597099905017105411027559297816336381532829938484826418945869686035205620598058312660336864729536528749387816265252584295509435770817022781301274469115246709409931476502877162585296442992725782223969500853202747290677671641390997384978395313387265932666985455266755935406543030227847319189244778885216527233526216748287970444493364718922194830348789205843417259559017888119009699218473488491500451907738176242118930390087103646510974235040627538309576477688184623246385239698125475418408236024364394802029126381302257917189132057882773474155065209333965153443870999707000365318236646510260782897864387559961572252523069335370890684703561627273130196243309410482370795133368490775144691881749328114401307653260357044693207363131417345598120605098878962761463012841095322802224685884695120375496769561773482707554673907863340253948321490384470102986502613414018825845147588045789490547620806642658997917763075609261317629034052996533105305619282611509625840683760536163649786441747393903209788580808878397401944648234988480239304302266445439538038316022773019550255557103820532846959804039223795597253775413294778388981138642117052092736649415599565334885463478789713169922978516010044508045658303678242969631687603851578509821112652880455747520735948857080067396123386182986618561147047338409017151850579856288890082536918053252562219688207615101831626331591233627887209687174243697738550264760229593187156696600018136390683862838128341829131385863135694392067991579031932573496809885171481702494302633663901243202217475365743894003091220395834977221561243647440882046959423519221066861901366702606980772700978047324526160756942779086061433770881169663053974261553760386856938667161911399702264970129522438762192520990325502429354945492406831786613917393689102275976538905402347820425722243128855066856436645397376795078569457434241051977755480650076396973382310901252749607395586606368839006013360045017895911998006334774774432494427529955020)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [422945697694222574081955777652085370447464920338453593111424542817,89893234766345910418460086647940982112835218090084,544811278565709643013450186089467967974448348200314981,24015492190628864552934718363150438,12657273481902561029092044146878567,162184314865784846490311425783475120235,166170051781438978803559980753209927790,276876334648336228391528560,424355986058996613137705073,103688059845194539375270491754937067634,208713946784002256839533280177427556468,696970071039894946382862043457019874257013,3109834742898240070094595467383,10385851581423638838244436716857468,2080042439589877204486615960854452852009086,274490611761449387114373332245171972226,3070233960267827496788071065732,849429202413087271722670598059998720174213,1377629194755591236724185251129220162791559,1383075704683368841935362918344489821939848,15421787226218954561363255697618167511311947603174109729012359910923651494853011613852,103688384165634261921698070579078375582,310730685608737273411414175,544811278565709643013450186081005487237145943977371808,4576211425201858723,76740609653234259086427531348588406072218643867406396640077993,81853548219260145256763629855799664819027022162091,443698799244897071137695916,270822703088575216857524397,270826244899466171747707055,270826244899602522196093104,18174841636598119316138098999732401,1328584664121114217253144840079351120537835,82962639637854079884084115833432480136789404276371249542473994,769331915281002351563942792419297870016405429262625156,2466202654098441444616005626248,229802758278451575494574168288761346191355469650381474252956356902489852619180,256724424697380573168774157449494460013424895104803626242259429807,3783299521305050683868794792368,92085710262467338446660733631676649698118066907574,93912587281872485177042780258953979895625510955458,19797771156020980372297468034066884,229800107670835328323141617061718659275344892598083750377142695162925021604304,229802757995372140511271921462603953610042969516024689884571244063128054868433,92816327156866918794835008225433828203449165949400,414716165891719351024856765470501242637259135769123674357914577371,38182532469825194703880450303999338879866035456397948817515843587350954890623046629597833714789239935334628600306,125340270189509980392418499961601076698128042439601447852168986642212559111517857832118780,19489279869332842831235919788371059198769569553500410054715832104823988881497049016831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1997782246366539253949997692145872121977135512919339770192852707528366041385756514294397289398371225285958330984805151710056172772943278389577030175179030530921624423154222741625317146338985331901305781738598412705140568014106936121620426645636843929567610450295956043435271555349846261645086484291683559661130488056258680241579210635764089234081671424255469743972429948837872866915071851445747226334642006944752273690489131821711539017401240397116060024885115735873974613935062805678263785318281330962816418240150701086779985797745225883059530030933707655885149154158239832360384142953072469463586904879252592895331878207544712379348443875060907228789081623079600487055387012716235192163892631998043060122499450384273896457627187462481017896298392184411131961100505520323923915169348010437828173915887282264248803877404676376330209678481490533023771145424673133495777959920506303182354558408865491484216484939535868237310363801408375395426288282881141251195242031673794345845751732209032900519958280517466608438108804412212185575983420411609557067545883620611873634111254850752578030309025165400746525033722526358327776546122683007644288043549049690349056344490381459270497258594124674324560294241048864273725791454629471061818456203874265729519401013887682736455340151328175264153804699207374172218371265606747010887035348824428891502174147647491009295290835654098507854087855975954247811934240853498710486859511164254374902632128310974071475916211554334677560590034341201556251469697540073588060898410978853196406287899585419194733172163648546521381819078682685714932208194844598752784486847866758374517418506232434687406263909481127715586508593110626821341418705263791756768535867343917573289874821491298907800471239895070865063757704786398616598437585385751237022254207572358561170305161946002907216966928281804681275428993532182532725671392163077433195585280075793487543644443159078719798692979395061816982834876722365596147140310966163496392434948486177393173491109632970872653986739007495640488255678266027305987026748550103665963722298445553423098919218416912981927289547668243591800722402796034184053671858877549626134652919847102810060750755177511845220222612483842468155250888459868283300418385463309952981905157851295744989388825423886489795489963389418916648340456367261492079099553885744698759064084215152540832794629962363592585885412659279466347886043729699031849935363914129702834077213557099090851506123212319196434534895631826319652612992136895427828642149248704265654067029397872648160647274308306937405719995789072082404390490852829008644125875333106560464994439443554179300237733905023456471678816587306891307386932417064031367229194482800062326865750243450785966390965411146810238190798979110635540295683768422189885039523570540481552933806805243932663780312124764641993594268221865010386828821704919914673979155420536351208277402783811127654321128209647037031574200498807118245807820)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33426678756007510029065091068242574,304672329250560600919911073,769331915013268185270548409366314728889090200489044668,769331915013126621159688130962055295039580232552950494,6302367047787533280540165168940192180108314733342813465329,6179692565038410176300582754994489573657979200028172757854,422944693088174801687172665915752892163182452186057513386042600370,36749175161640532421557,19797493857452180176906481600179134,165506654728115482722670639768333593537,37881863957343214833807975253155612228140999048304559397554977106817736362657094958806174975451867842648378059755,2436561008569273250905637694445,229802095643425463438388139034358429910163132563099531147086179507485497797623,322080984250494236559094190710880785151093335632770426762210740853505027615743]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 260704567954326301111485123800136828442680601066349305048807988892333673166663739592186603770244642299639348264275392558297586898113196564046252615489384157508407445802462984850851710832107627660736091650292352893273578104273347484984604124736244555904744342660537670610157840559961184945128757723757346908372504839074309663903564861796181942086432719454327279274019190684675728163357304650286755072080809899277644922465948244933170422895979581525616530132624590009362323185717724689211088471366217399617242117631160211582740889351538513171255916904691661202602243099416753020396931767079065991220309132952099227495957629388244464083250841786925371861226004497833899604594630381222572287415262613640656011501015901997676100655603469502331477931408947978857943996246507588421081494935381471408974428622729801017621725926250154669945882889316722614211470034993654030367832025060230191263860737125142333255556927146995134155706042405941522988917324712616891391714916232414971069127038876591955994286012074406200211310750901357274659119904756192189669851747903028510666563841913428463027872069370943693888761198269305193294157130982253651126380121317552416145631464972106172799799975682545647957667630509226614375993305948673705355803746764404727157069722399113002577507655462288184568730090679235850090757780679384286938199974442216116884709108773216432550223854645901376215876265971081189298513255974099404493989105651575681939998854265136313619870528686800306188719215421542133960211652927032973702627263759506826908327073841615135445424825593006370989649117029346944316579620459142294557589279739923963080111167214931931358597339111961780210966728483700616465166303960428623333113178577397935996417234919792149433983002437055026881220768465011806142297741008681497139801365080807922862846640527807440628303774152935069529303578372861387001102763853234595189718809691018671554990256054863269372467191181644630609066310500723608991385493549917700468114761370512827851257291780393475736314734333965833093531990898912888811403100002355735251025270848111531189793919216457840598270721650119672195579173581752961078833837862170073854261428068107223975229109075517485628387501938841342302591463487840998487072831576643292316073500062707248183034215138153177723377117404455821965948784570480597497722314614176677918517984320210667708622236140147891939885855773000111088053412493359653072267376159847273601222555192422534956535282202563823430053751367452979496098630842298221200243696926982492256615080364132689058868008001131859669573551724415624203481588183379720780229987224298739101555472570544460817154919460390748833799342631872324741514657155586693613363249517936753288720703039364045779830837910348380720238801391323953991775860956692141763474495790565935354932855107417698497123908907662239328413919913688)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93912587281875808247032242548636239413276211817600,3070215825937757376390993587330,24339961177118580614623372737948803,85080734083975371739830841334800854148,34093528557769791253640,36750202129710532734089,37339579102378276826250,31879811257309774589067,51628990789626055130245485324236477104015342731332429164719244,302267762221753456221334669,6302367041941526731216552197922488811685296220843579157646,93912721129903142396651195743443125944779856030863,276876482852898336198143121,301058836402119036642307218,284125610047548080298372243,12657461681432186083790612580936852,280504588657459513487666325,4090307440055771812398194142358,3109856504005696967994166815895,3070233959382329738054484143256,2505892905800091855576773012633,2337507670063300966395765468314,51629088959147023336247704364471037282698586125114526611156123,3464764572889872380745851138239526788615790347037129304746059220528284,10385851542738602906428448911436957,20528215268028023045654385540902047,10385237513598046985390305850469536,20203548137384151657264068176784545,33507134947786305012396238086384802,991005942562146169848868406333272872594595,422945697645182705082055829575806675152210968056639368045540551844,253908023169185268706937721962045549733,85079273245348761317871070309357366438,134465109158473889757299006264426506995063128468647,66505283022594880564736159544379467910683758046376,46407717476387955861424800254378032711136975826089,6302367029883692202873492887894636006798950725583889116335,696982702356718342301898281168583326477489,9367750259541386158687954702338563943871333206248930553024,57004228925825483682079160803478141655143475457236,5709682288401640689646366534165284651285753050,10304583255039596334212659381972192,10142323978210235342823097411906785,10142323978210678118726260724509923,2773053392567967126222205529316,1361294971985722462569872048099847496936677,23204037341696174039784774274165991,466979008825023655235902995092895318474935109488880887,696981372966463275720961035451447728975099,691536851607124102752367858209905695304959,849415245194622873922673306490200583351552,3070244839714706269717056498945,2080014540567569833150925644613477519568130,4169581540422097160881078217987,25962603507745050016952017342147844,3070159005391055660314035793157,1377615236238884231800008175715598564470031,3783299521305122719464814521619,212686865157380271538707378892490714388,34535655960184314309909,18499657307960841639601579058703639,156867484329234935945228256629308140827,33945864616753132088606,37192960009647294950691,422944691886548635860497643420683190085003479398374184892440128807,206050785818193509776291195886045441321,276870726549887653323353387,5149975167430228963159700169519462774716622916769064741070494403276079,1306842482686674560739539740471879649373490,422944691886548635860497643420018576186171616326663309649368722746,93912721129903142396651195743443125944779856031061,36750364191107796839860,769331915280915239278011032153308432282492889425915317,28383337807336295833347659324639133886184232426750690828755552218607660491,3763488851832612072969928617420,1143442349216447476315107234098454586197524804849774030,6302367049979785758315256129862468827368224686652791860704,36750364094342720531937,20040902584573217888609676104183268,1047160340318427566183316539856303319615724477045261056305476680279159547607791102344804838911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 337243398785739597573302747151653370300880671867755831386893554323877622234863987575604896469414357706712546720427307418436172924694326124298905055397649827353396980627006581319442807459581836319261179945085839422822490133405091323837855369594186588853191698888885865951435283822188738133954044637021355175273045893802830551636072344992277680897701034081406593142514238013576935050206979214628535025000148396128163607944345426822590986456981606212783695985452570929217792812096923936132954249659330142249688899783235792031670145878996616496712949836424512672839703022203091795337669843464014428645699220470348927711827271426908252940087926190625234308061718774219231343609303770936686301710071327721426698200750748107331384388926294110192821994539262029278020186190603007334608594392606214067453613002217370956331682473608027141816724453773602903689630104358497900264643433076338959162041977065062925155006567904799306253031870608666675976016522873695137535055572938786548685451379448271714180017164649291001097205731804874701708211276215395025317372614789932319035834165953336535254126262902752319492857478923339896906297964993539378695124946302926148917433681748495556137413727759749743964864461531412703119882699096451487965103370518143023312517481196315797799058259172811353510971006765441815758940480617088233051098364851607936683829977473650215511812283624399943407653053050027121930324435366729488590702687499669560951355068275322926648506069618817631716252342281447444618686483100114338152079556031160953645237031614769801827121673372852485704716434884294940324424431187451758524604765207539315883950813241314262956700880255689154269946979248078125553276225134841988443810149761994650884067040045750927746468804198414476680415846930843623327481960172370976525520268576662904446222482904792119145867934629911008646558368842443834894482746002800018236076180613431618828217524476252333408858806225207296364134903105312883720821349807317350756736559799101570360496391137963844129684701623347841427214901321229706622728771389030796103932968247423745386658923208525832511740176377954007029951066027628879822702375505622806028985387500747843215639297817472604167679263218195965998089727624881516444588881001942955418400034435849211099731549805402120007274786187659721476218305425026669204714849600021581699395966121873800555579541154738797211559072541947975417925731404694241776644987813260115006895996095696048557703362129512643103412973256834825188948666277662210399183179140920650934763454784128907392443025290379672220458335502911005726328074687766011043156092595775146598618007624920654505603280877953096732514516005300410407242371026012730199957761209994465040711525453290187524053047535901327668380383313060950416776654224576572145155049896176131509777637184336597812492546987025619140373089191653712524647964991281030242481762401863393269004256675837069047334637527979325520806702036243911945982777666881484509501728959234974993079964936261235065428793348779675832916272238332719993429520862828326684004366488983470866001905349161833395049386842814402911292775547540546488580724376928)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302379023331949597181931384285476276833815040375498092063,12657114950614833408278631129689633,232516303317698935466784025187443784795620564829765623355504451695625160666681,2931576218994883743416842464827,2387028900330870629520073469502,11463938881169789486260048303015808419532517034,301056327482821820817911467,34536232493501968690860,304682366927719370751422126,2466254643222392008638748044975,218839925862992413916540593,15603904977130206653185185663676739461494612882254321512055319558861229268382967017138,166173459780896683451999504693614784180,3464762915934606424969196694902238022810041997821959248325044131999413,28383337807336295833347659324594450714058321630220404808017049021057904310,45610204622507980113793835934621486427819737813183459186098185673945001655,3169280050826692269940902637241,769331914790320642257492243118558044229220859407904445,51629088959135331100114381899822945478421332574457441433825163,291386101481371318921080717,120972405097918233624129419942149631886,29856974723799011426673701659520911,1143442349216447476315512951626051184981498934533697424,2317700629729882789373604147089,2971186667128732985179490135954,3109849254287756101743765598100,93912765731410820233148996983976552217834205097878,2103086490134220240530683953102835638056303816635119018701379093802908,3109815400085126236027799711645,276870726639981640939581342,103687086022094987638339293826783817632,470416768083388182285911805653409808763308938095952139225029613628819161747903272815988003630452554177365477354450893,301056475002731200464695247,165507466272091264752242154837440868309,152214456147492749851645303506152075225,295013469470373315278417883,1260175406208927800784594387137193172873069654845239264,1377628529654716470109295270045850425765872,168167544915885572908376010684994826237,162183666145628870042743572221140021247]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29084388795895860952706382271354444850021414072527607304703758557637264059389769998396081140067354691604862204137069149418290656674827744702807533509556932436232925613860755015637499919579254639911358735806008196238431999859705083939585335772583508573349678901035460530639922704906263495549633611094526032671576805742600867582784773987203048743747822936511351657861563220121629448636277877281220469304439802475736426791516446647440769051684612546658133337145154283391015965266735154157722398574687126860059470252503367686494790346417237801399816235586498017227077759825213656535378299920629053681358494533931845557619677303028630955563735752985736845987068839573932079491424339493086188330742088286663975340819188858538338343032719884398497831820167957183070484335069106217783426938847961160241871705678058326112614157637203108071712091877438774188720976540359325673020976758479196698750215718700000792921016147081812354599574389146116265833291515975535647647370684674329397578239768706571066266132097133171456853274189971069485694593206941237440452724168724051616347656533563651268988019893906051640362372066805253130733758598224213381338910469774948474608490139190141928442232818982397738555836745571668882244977595493741094210867150117718387342311903978379070683490832702411637456351337502919260039241861543262803536275835075186947988480282115959982710764963750752665015344504623068810953864285539408770285164270037733417637734698824140676031468896234104696827099412544500951895584073135995677426410593756360023402606237343328008519981957002080727891443265498600147129386358361594525118431679890665534708920338877292404460181153461749164947753356224557060370981136748421185055567654214055693417115187305068888656647091076754142890803226780853806956961951245816035345043930585732385629749965137734132378455725635474878771858777697222763920683162955244187219536524959002028753565643464385763276539947804274203159007617329857954737999303381585981224144642290482102351754398949623855664251047178417973500094484689802888344102871870560814280684789935448731275586933367006247646767005757723817359394642431082974387781120716360721780046853489218121668606510301950432113438372421521162999684145246260584949390020144525857140134801226376583945748741487890919713882094662485067431143121574554661631396130040942447371105233177113305398028278335049018892430750120890490940545082743144093045082468561001255213449866497631885589566638288907696108321718685659075008913742072017628331999993199219913277737431130047671263902269072676677122162260786290776410807683882945681532384764812217758393498596193502878096501327605482909491160750935960791013675540356155920030176945119609173744223420658870974599540261107606466413383406470752837169941865150923994106074507075861873563324927721782680981970700904973471662774504702637407556485075705350358365529338003708109867166146428088365951349112551274798463278547636919489068403053846656855613006824)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11151728446399520941594979980771227220875030533,51629088959152870547178832807657938532796697997902385416908834,2466271571725911845522662109220,12657402239755461930701183324663846,6302367029883692202873492887914457561621010022616175358000,220047521877540956736991281,406213244093423620266143794,167502200899823163720375942702526017587,310731571484855542249893946,1361294976367129029654307263697709274378300,301056917940763950630973502,25476925075623961496402958776447039,152214456147497585850486015960107855936,6302382016487302823647852112877250979881806204407561203777,93181836397894754452035106801787301986892579221600,422944692793878787889210185005963296952242682595636259790177317003,422944692376977140857471273460743174910965615270265958050634281121,59462323252051464208775200623337400783011133654328705492594854,1792736673555257954053372391592,51629113479063984731323204508690717325760556369740104079388846,6302367029883692202883463071755455538609257136824582549860,6302367029883692202879474657571640865906279679545987445097,51629088959135331055512891503735571836683344171335735986499961,3464762925577607839463790867978336771540385435415635352226350844752250,1372180684819442497272825114500898470932859,11374752236591954030548794426890069816997491070,422945898487864432005538253978108859686456129452417014801355387365,422945697694222562389675042839223904785510618847288444154524086762,55317590913847611734778562122697483910081594853190111252368945527854044566084922503821231306579018159408662065663]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 44501723047342544054295411444098121786591326544974566030545502759492217559826609901671504773764418856505566952918016937517911818222650430389190868752203390896980031614040157893933954091120351480903651620108415169394037968565223652304428247838503466659999195092340972913282744607823528146043442856317727202336326706309366814116656792584259420657662327495207893805825727692929187063329345829231072311915346336376459811542620450763071105687029372151879771367232026654552812546535041533377160619174248880848687937295477599874145760410090322560337457228298317749475394084858729646847443953830644098772608864792088180252360427652029928224813129646877870694488319968729360190437894699391968168352375644694929681967948375019334631044164597646889670084656024917065546614130433270638786200526844563191155845667764015994128788047080268211781064300761489991000481456057191554737629370653161018352278152883629741012241898517481277840521973942006901164250202677985523323161743434665462228145331746644874896397766027840127418457385144470821066208310883821425274799959484419153516430185667003996716177188536298269376417931250399664301665496644264644053768549239507716879640391448829376979222493947500260986801021042608834601304291910084099932135412741379714838792326687215012842166891501529045976365773089059604063703455475943349169931304067579541635519525349530164598170542540193509724739706410756657274027359880952098480337911618151378905676323055852012804291156910382155539060523367488607317301212609640354637312745332713328961399948176517034631566446779218413981202936287507397847907529501777206002168441949946020190440176821834064916158607171810242244680164657501160592890074818732751607821362414671625124220145204483209339328347352202183116433032856407587859499201905530484849804397051732353271821740444364520461902695481822735285295152606245416057597877016634523058335437785630980912637365613114467772782276781493074301628418130728287726535747574250670962719044183670078672995473408194533992203053311844001379275814249355854530618065982457958186210545351050513046056562007523864441798111793534411140631874170504234407202126641158535142258763078032155066641793713589821738734034706296647451148738810888980514668829788358130186720923141487936114160706319136898422886883690290551620453898661044397181732115209575768363438165982202405560032829006999526215647889426428193151376093043360323159345874853833584523188815437373295922462813905320310027696195708111065911884174892238716136048589997868153042756396420567360150505664548797904488416294191004952342044281956521288887037103818434539471542340966840990733258015764405534832043905697647234285341237299048794001979689454321454473058147943689660502859937262896886267413059139891433809445993721491486402981342888940765304900862829865859930877318604719516577287851546657904177806549092236387301214991454613704459629526515991988446665269840869113660)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [301056475002605855333823036,769331912827599145859310871285600691638950150825456434,103690007105082594604852082070420075362,51628990708809033447707595134624837735457342073375336138945446,51628990804591831851885217554558417064889206440272382107988980,252573928227026243896456869043625669622,719028335979878666070501588593602801935518032185305928164273614687933549729760105073378885011984830215167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13875808609565135986166834647360205103357475367248077682235217369544145396594295821349091346550954095464244813699434957618529315714645583837566933621688940785841762027298976145835878191155552299587147315475691257899790414982953420379286143499220796311668030203959103637493429899925351125637441153435829428725195887900646418331922183024085255313690419242588924168731550527426181095869966194024490280598653667562561125385212737006173524302701091011761111596470436531077346819918395313334126947742573945476140308374612737426381302930341318650877464063555346371552299919104806423205691459303302945735492487625576720862167892535573766981742399370502053835839438752447910880590153726453755330313184611852437362168228251691750081167752295639889289533940011684633103139430609905909928905356852209974950599814735377912274552079417751126174662309227770838197999877591870597392527913189807618512325126649702194065146883583952021642991714912560783397791673018818317436669741311293848416858727852432027745270843838370430120548219478205528903911818463467831337349803901529639453851893652443012432392690182518459987869739245760273806768111636013011359736009930544392431084213446460979535148380016720414424176651744900841230506140097822487227396767716664324787843826033661829864318573525382145413970169505839358244699398204483172258435105390577738674670568571161587604043995223862097831315234882035126404088614865525742827269929713533946246316067385291962313809175921362383462768078023605948637185066340317786808920933729295753911607766623648996763979457847021237805833693718597289736238767055585528662885891096605371454736328968256060467534478457146838259838814193025930957308906727062122265589415009350058589113221565237365345828087848084013870296940366002060800176803350888486020076921062374628014129875466403054377905871667536046042975473234989705517078510467008100204047073667729603930770612074874289199190460576795503405023192133608495121229161753321482380898538645149356435126004082965500905964697020317770867863686580795035065864499029890747586229714654024283432163752317606599423551499792747236904855843485698210364391191841779611444302790716204657474404796015163411034973292544133754764796143782874044326268623426059533992073703542587208510600437071903076805622343752220478561180123131704537624720526343290400043784739411962933789522587947528195071630033570853174369287976485990214322237563443246084318931116706444124248864150564886656472742792768598216401936572067053829084455242297339425411426870735756621971266145527428455527643308926526971769768607669484241091286637426748209828020535575609179740257577859722354365767860641677971067847859750629167263321620944389767035442824023199611962920777628596387233769882616358733134730664789836530265597099369972061200458974612)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769331912827599145859310871285596559568277639885894711,3909590726132741185,165508440015973535340555447327009944648,7871364076529628760567210907769416682451666967804848583760,19797483953931865767741502608258129,304672330403596456346661970,270832296386490006026204244,31141382964436661777494,17526121473371511968435389931467866,2268163680917612713879404426334,19148892559436278196838612664726625,2466202654098441444616005629030,20203548128916948229155846506820714,1260175406208927802778517559970583160379736823639389292,5675578911185870516507050079334926528408646878052585584964105556014192,32026826679974988854504,11329998273769535584764367175291858516746712302,31288488470088193553723,166172485690398457189837073250744972604,6302367043403028368547455521774358472735443951165729813867,1355847134777397157610118451066835865318768,93912587015087786359848480107459615076422131791225,2268133457181772439619415979389,6958513141782052069806173609686569031343945143,20203548145847665718470576551376313,26861594224124881778107,25962742190879372964783418978612668,167497494786494425800171499262053758401,206044457448762978854064214886568474051,3763492480381408793662777603525,257527913382010391804917190,139580364894585873573671014601460907407212316341706,332936933034016827568366926825126477240528741231646241280896233729873209603538,3070196483124643542324197963219,332936935109978795468624487847085529836040672050803221411510375541210845427160,849419897817176200851592864895595791136217,310731571484798371939366362,1388515571878800519791148287559465268491740,696973397761173752458366480077894745863645,301056327482821818400781792,18580866228942576397764406241277409,170826001125295370292759389513389585890,1143524201604173115074213220500312833639476331220448740,1238076657496366618994812564965,1101538174270819592625854909522506370946814844176840166,1792733045892301342635363022311,310731423965038532850398696,232139881090491981160166889,281713662087026933195388394,2218641246004390461190590838251,214005698323985027191158252,301056917940636395470992877,310731276336893192586540526,310730685608737269653321199,167502525418376822147102688461461042672,37487819466748268164593,34979134528229899417074,310731276336893192586540531,25679903520584933619188,20203696699860567391509100359103989,2495990593821332564853233464822,16677027686300771464695,37488323869906533660152,286547593180824133759284729,154209028436700308670416637798101431802,51629088959145197395859561663463317865114996610830893665105403,167501714102182008230728296583543567868,286549217611292103064565245,310731128762881229551875582,7258644260904324210823554749478659849361281020412411295231]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 265237023833842583924306309889696179136616757472068866230436753304665597101194239538084243943179603350706804668201389764454054396340126005066891711934761334773184268211800063525086215446627062033195376795911212325037492475273627838814207386081956511813372249930628544026143508814625447641801886022512134777751601661719516936232270521569871702431769498464298934564801019933825603393266869224384213945267929397046618412340568957090143874018409209762161855589824447474719323939843118712947786471140114221074394039244833252221706990901168250090517481038686887952162077095467205442911654326751541449635643581894871152767887955652447199411038432989169675408668196656488612549978582896197458356116449233569687763117459190665852683814728934213364050801591790833687317276297733220321072074825960160864296677355382989633073164683552291789017835643868560434847344905542436239758310774688615192623328625160645599832924561265590597275931578141004894276878872421261169774879634692342085977358213469876878638533155962977764656379394558778717377692918454171152520803927613313554688706349010546498107503872713761147903726560300697311850573029833028044108414246984973236970688174643283206645595804838626927632386804847462921036336164032009736829755625808978440719508491384070109215966784598364642328529655269032860804960742545091733143529841158754874842836299002774049129574029002756260655166001125439439105130932844866884571004939341690292566862301438816677021110574790902191298978442994262124255995967428948228626464613760303305329173586504226335727104077659018874004602448973948259443064630535160290254304372271745268532116175490984675313934463422045866090109643340550296554760770331438834287890786844521754729064764311416374641065970437897593977802645676240951483996278813416136971013532272060343864125157305125823252137113025512185752007772148380605293229834073682640138484685857685644377235832030677665943630719251143093721466169482613326685142405727135023796827989696437694916717361417575383473012330680449934197236746075389904913173670629311088062450108359329000755097281924200426080463557454777768800701236926484091256871266439316957777574188580037506376963406490265405992792305112488285398126607165445193606831507965267952747524185676927842676386458346256071605145513241353932188778556492527617283911180451414635285278081766784663880152625199541953084644038059184067685300799930245931452125170868110805368201037214151875720059708876847677935129557373793355384340403165493799643783296003167787691701659492116030042981263303682570302088171791994961663485527233583876743313585125983555235234832926630772565378179971414016158032076742577363436195623655249624733437562958726167526731709570565955177430492158533693947225240174723110593922033113688280316210950896626005698178840556114843107888703022565738045133869428350641706072818325285882808198719687026591685459342747268790445399149311795958575115311391239038250402959178736269872952365166485970288584472746075156793558972357150442698321937129407902306174875903426368824308493343029208745180802444743889876118076929796906108152316540467017650003325033760572520)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [165507709819502735237403722964473361920,170826000540958657234448609947039970817,886030987766058300730761457712697221539180645504857602,152214131628957225607360644957978113542,379621155274132930663101959,11151712112845908795969853706026904840993388042,24340129601038615233457583826253324,11463971549606241892137456659881928929561163279,19148862833158561516751496166651409,162184964378319172034015058672116184597,345608983114605519200241015892410736355752052933024324878979602592430426043929,166173459632335415518498164853682615835,213351479175073726508293563716667061790,301058836456188619644515969,6302367029883692202871496530763315865004509041901804861222,11463938844615208295856958397943852758106781482,769331912827599145858336978852937928111078665142286125,51628990708807206525923300245600716347712668967858976636942179,3624840776063483376188650927977,197455296617073759476073068589201549470308892334692877196573836425093714538351540402993011,2773092081736095763897082099577,7725354542281870850683538789847717355609945716222996532100553694239725676061691992571551688511915948042172363,104509499186373449122052836442497898166555112781773,1524523496409674200025268583169191607515087,4169529558383587914401835104209,479959195063670864927373266,34791782760475888873641601878781555412657224314967989507152346206555574236840859049337884665985513533220990993641152564377590,19626847283188540713051489100496193853567247257539925630446908040160940196581892026881329859818012338284657971853764697944312427502352381,9735249816082150775584009997293372897904565003432521152511]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 12655849930920697234402312670154168517462623444035388900166177104255721075563894058630089916980221219073201353289090515259183756814584251573173435649106718140854558823687783015309178270255568063538833096982985459396571389740032759425900974802149718457785895124132700919109055051264499252266948362618327638125739057231125666161679461067210118771453367710240422406636670795880622696982178754113747642561500477370569496588587804337392505621968721452796050265407473184110268346749381170463878586609981926196887494499861319320734457160438887862453298036114654216678836665672072415337497761953424918589042219769201350869536534116608953013466885102303540006918184186931349748826008497535125877084376418604502795656817519790680096677378284289610390137449209017843604346594845187551868285934765795390368032298211858593029752768303452031879813708741882778575911946398370758878909608339636535177345257141183205122373920774563759042782663029648649918840730428106751067263729077965022844322089994362926214492853776002523600905569023311719984838244646783930849478043109203840575951691788685139782627470541405139864100621504247998302057428720130929298742709176635005826708461392196299390297192227888984601435732537679194545547449328361775632424858272662901152533230338003600007867528379684575926172812878213489367496676116265951319164039243827146648503969261084448698939119387412295728722210575357959913528262466126451428762772190383014098823528543808400973980495542808557007999560284908203224654268805293681274990733395386892853087752586997385426011520873119101632022337222881929014986854770009590087243075399302189044867644839554564066321193835450439428825775619091365185122148466372278774120918202922183086919378803245092903281585133033365890217926390440031342551661694752091761691733816856595016092528976910036341273005754067360552067897640844738357897352019140228492627887467948744402258245565914665764997887632884248377431493602534275291031900402370367931306076904119783089609472481161500484031464937323246098822186461801233493517815291090947268700451288633569410054417075461404483297844142167053613906310953394278283749661117005768457569166199758193919122754145008557942170469919172786181012433979205492818551171903564051839358460649761891785404625043104473093719444443447390995145947119288796900775236791479577972558510870159571788620458171974163141640248774597565396419939989725448419507299131439784915643052059484860215287948273725524554061968652200932995617983049621033208273476137213727905941336768719628574779386716986461691410460535286702994052959897899931383113708344358876799140961346839381455846266908384217212698390642236565759907644226716802289366580194163745388753396536214613680684879123213448823166860944174311357231106472320839516391129100323502842639458702889581949768424745576769605459621168881322227438861385288830424417474508147916946971969966633387838)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28383337807336295833338668897183250250739658987094270147265355576809142639,422945898487747695292784117726296575560175668616189046884271962522,2931567749578026538715784067489,8578361953312978365821744133144143998662244051920158584884753882329824713172667567471739046902196,40642065937560679984647212928266521937298940703913101209024173527527995833,232516303317698935466710372608184703342295243192046244159920080115287815240168,26043881732821378235887833511901678,28383337807336295833338668531272546796044138614439302905500281263518267898,939907784927473313786086191553278761829983795783285245,139587411930068609007145245382366261099420724214271]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5572492547348126237402453829581309766938024585051664144734197748171794220940421749625314883248382465536440099397457123931271436495183495349473354951544346981647762851641442057674042293464307178935585121401402312001455847715952113631499220204783697790011723845802592910917692620380358168678019062588544585150895657092244266966674360372677104443322716066897817640990134181522055345136063122422974617418400741618224186077285341746121624742141858339881092249661691106863418048454580570320033926159028948945877988973422490527020992544014205219962082254234416446979781590907703959076307407746270017699657807735840227434122404080446421993665994974669355370074647223158699024991198762899546217188132342879789067160913354207679738005857320533419404670939955944141433035375172782350595831726488586696250907796726550654159993192020743968701228873531703544223110612143106956357713137149017884829005688634212976785589260014722292070609557294697870783889893047774891012936608377955242500577596083823118947992991494373582839925998224656360952662584773445667261828864121326642208559828471388400176889958871360781740890851734475234556130677509684661310529070614836672377854841491344357312692901888622414821301191882865729347791777819832372329114162298216779142885681274050678989577801929559525409767182729714962448819118430493083818554025169879504111296348344594018807726151930477310004695495061009039248278805555359214417424026716986396774076257760376348003510727174110663025258075510215902809728077073098488495577943666605426743911519485840537214131535993665634682565450331116379926226791349319974239693983087016028774438506278577848734985776953373684953162347303918107559272366169556831834938248956710635092821419984427346789102755116961842016448214370910451767344101053486054287205805477712464983934597224601449442765028300829989487975885882085342782510614399053544805569964235591578086779263363931113236097214339746519143585049946103879478081739720526571302453590435651332306066616931526612476461423522469037666816131602295008010186300524203215448180466448976035466247197270103836930718729783543320179343971565830029045680865917483160871042353471390756319759020186569841535922455904302330623677613193104123921873627073096011950199433357142013738775176251176618620450006038694687667187533607574526281773213082872430236557494220361217652073263467742225941199124296505103418334060852636119157577527312527942843868509777748702794546162662139229050408534717871842888549305525186837633489046063118758520798533650926264057000379266862371341327238306722218846525072994198109513518826224184250258248252437905519136218338215844558893087692294963390358035088872795860061941758063397203714319770717228415288070824998791654735828708770894500854470554970014648006059120973)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383337807336295833338668531584795349753258454023121969600040104604088956,11463938844615208295860598605767302606421375615,11240566587333577232212345939971613939767065247,3464762915934606424968099185984472085266304852694037659948015411837816,35450834000032270218689874207974618857752821852816036781533373933344832402,11463938866548281532625973257703554641078139838,1260175407948614625928751764602546124422802787388931008,8118320698084695017158836456261390490089077698,6302379023333599879549212004043272901796736202774420536302,232516635369951174829150390912867651272416978516550840238260269337085830020082,15603905006081541949078252286775953908892345227856298124870900899429515691380251081720,934078009057454508675536498730989328699398170620866300619180694922633905236113276038093545230700651625471]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7814919828689368616390740810080827796220013169677991586280012591897412200646876466228612119388055864005504519694133635521388893842085469535963747047175644692363332173363959455729240293598754099640985488408795007686956975590226694009480564748412842873502646572014945683590379711322100813284676923333640263118352200045026223535704073400783782651078203667413859097110372615244898209186314272141362408835783089975995478916966773147566536499253980845020094106571576017807980482543945373147289085180091322000390545654095018315523501663781692846678999319462309409015728451208237452048182664708050776972464423010369269259669427917828077009471628968305858768208982638979917772415464125777180866794495417969007826318062404696754672221687424176290229885088272176337791431027806585271059196845674418833750647731715639099528107809109605150757533939460302313849972318597267505005787867700817145076648018329082535608658789996415871666807673100532411249515022969837012576705713543275362307751945031407197272008718695049317119457166800271716008721357589715863623925076650601340180303972420425449115255911519339871903337254064768927155969064522320963174115678578779632090836360344371017658773080105640222557508327756107973916592620154595486997832473189832575577969958188855597122289867903172304077698430517313506658734739307271854977669795032585728326928935092296326041073368845230995298302660465812904552262706823445800795854892659875884093518527434785396146031679227803436458651776612898075578461589536043133433622323939721856574739251751446864079258331200639393632374885775324512590972639372812532431013382091508508263185587562679800846727521304195954974810869050268025800129907480212370009431867286796504478872642803385564684838348561260437918341526244471668110070423639713873185563549244166016245015469286849188151734774692369177995948496260070355257158095223384722997388587854194510509935183368623105273605651254849387841887194522617360245503523149765681626693447384661016326441424674670137595685827131518183209153888262122064460159260481212274134469781972542475641893758695888951868493289315116292208622280125134758136985940342109763549826177820448508785817778654755198244478655037309414537983164971845413426617614138415761565648850489450620378125812666246103472276434002227141211352906200689104834897173115967803693009201384640293011563053166163734663730391328147275219650861882640706987651596283476333988274277050613519135821938546010771409378870805800531792874474466412198440971850174019152006921135877611412758429952931085686659627676360661108513920600967038144134072302639022974385469998990849989393506903677522846546208969982435896364790554211993768315569314283824277301727462070314010192467486994982579848311581891313468345682876582335099764674316486096524020357634048198935477936479319462403629)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11463938844615208295856966514547234401957068098,51629113479083715449474759393382935254997988318246484958920029,422945898487909329335926289521134531078660272824732059388938698098,3464762926782541653441745141176168393802333480282405821298169145605612,93181881091953919503731971756866930220384761495023,6302376030176596316269498906838719684658577659759239675380,218839483141150066235817461,28383378341062510366253156480983038670996812820992268761203227264954547704,1355839821994545477528757145701423757803003,11240566587333577232212345939827492153547701756,1355828523556739782623409226938469092343295]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 6873460535187220560147170382335685650771365146483477931216170046824434591639791036168752283115621136180614409220428217605770288756011377698869693927197083844313309874904516675922964617668316040778474121022547820500345475695313366669584807111553038073384628339073756002736612057156294234130825945334595913811421430839237819596279890227936663707756237032328949594119173402342565689205808304282598912753450817038230801625831881111770935911324656670338821753856253934363800350512444729026229444502398208495796466077431682377541408106318640511965166436667916281807159134014275818800459963374796459617227572725751676635979288634858985898411215689278888451804958323542442380900348666470447601291906205437738732647212490283020588092178354119588590354689500986768819597829688647719329384624914300587768966487801582289100100465088568013924658874886197978392403438780893488209337576499106020909188480480989854709075599730040457508629264230692629034300895708345991173360810010594132036638336085341547174204797196561650483144587995123955941152558332257481576882371773763110420821250292852487780400628772257884141688355875360303013867940927093957699646850583141289450483425441778264702267444377227377704381800111940550781499759724299691471986219078663978321879065491355269233283897190506506201237206087341193107231742745752046563827767425188810983172659702764595675045878828755919890383596920704635742446568871743011643641934317872391905016149180665399730646603285946365640710629158675273378734460636694018746455399318540521140713444841729966641328830545619032387736964950575159735428145521091224045282177944425933173562327238470541198126040666742390782835908348345176451930064995399395490755651584500034941570436078572313781707749836550521845508570304599576939884958557761851319026518246751829143617262026484259996784542302832294688225214529639830184392384370141430365328588647775143578009692898563833815917003999609217710120266746778955753013400270633454706783661240236218438280493077615306385652424195098244694609409130069894079132792978610402318519347285047952174277694219352735289273572653417577674999381376462853312923392367285896901312730701390736921144083192741055916142618992434496444856990747286451689536429337232923814189859057844659795169213782273403694517273392269595816049604314330756740554439246594066826929525754963688568792052462870767839294974681778556327668762103308752687192591834198663427279478538395129394220323362516765662452043127552926640072501733300602896595378021747583271803407649706484574731864433570120362345524400823846249093858150301436705788139283675378224220138775699645109440463020903257000265981115827170061469536525033460805292056847573923026119212091389392369620432562915823010960139119641266906555509846375558003190540511540679174499082313125753246454924592)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [92084594876699109753303612442379658570369451441970,1687968037422641232087377476698486577348432,206045106664254554094147956291230547875,93912587015091109511027001928764332121996183617528,212690597150457899666493994514152177657,5688539602372802619369387415366517308306825871408451961508811467504600644245203906195323345006310216742846463]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 21120541337411424834806371124428440505490184566572326379136567660257607813125056439254317134053782801600023483859715062962156897207183626434783791554024275588979534793232684624311390690349203349838678947739210730396405376835877173602709207980402439091808958398176870926106446617412988912514960970194888450909539863106655690928208713728765052435358218098099583814492131818443051039035132122749441000743123419886310106921301421515297910396304171653222807519638764105313711370926192330141896670064280948302316993037594486537935013285042742337052000783923752104327450631077355189287833961721959088398617566963120563101113454200591797456701260847372349594471317016385203858971933006603720311459387566854599646478029395699448875721991508358632271443157775273783597247380728754037255109495697468303210777464698532738437252963132620663305945946684772937724985204871459938887503754691014316613765326309333669111338995524378848066067548659655763442034159608778881187915227013088484399426508400094660685693639560847515709296940558466655932235119463011867453469311284413727354539025018680321291013100386450614274310206384878964959444234934013893426820042019197834580974136893232304352959378504255602442193317893950085491082135623941764952294288346518566470047756672699721008219687721575333200142408137710347308157225906232730912838777722418684064486237775113005132583487211292381095367372603035053172679392723104285112322002204467613942256220302431484382957477183354443974367854512297189882528546353005910934278909434050266427461191719503712631624425968081954912095455604666715245883182531065054332632076879930558300427765108989750237099660323255777938869184674094083850679440041117867720545783490766953356404700726055829351331287773884759086655826116191865604560100902183210953952628039437968041305809860087335640269691481637835618160572813534785875364147093513801297981963459819089522804306230972305121184163396978541968294797846124509737674237176766384491375225426549849436871334842060841230912807683333328237124001473563863464501454761110920543093705024602059480083503444953780775457757269734705929473973256298360661577250106465053208068691204237785009278479517251207156458764383554596765068802605642816944254214247681663291159153426699823435127284061252590336524665590858307192925818336934798123545664149600107653719022584711806406808665908724924627086967837725443844138156683372634374747536839350539618706974167456165763732237956066483179309016871337245388310066015279993299417172078228407021044052695386708305255552713663316779410308638704152409939168268167739186250222495981834366232732266972593709663795644628381808391048116615440997771928399014842981848313124772637893683143529217818635021748846212630245978732119603783591582831828771391709793829915819935799895582009971575056)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399406597243067418927852357732816699408865]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 482 s24 16384 (Replay.Compact.unpack 482 16384 263282134610081613424322556828544556152000184064666373139262261537638617500525816121416442303969174993022710202362755584176373345106341201592638521380286681352267412160941062611453149664132266501486646032219972363119095211553778071276226354402788142369307151160957537893281459506717131875819541116694030775852897118200666319549144843118377566407256125462283821231676433988890073899909700424960957531822854083471072905917943204624264550157309453249903379720636494131969985909614266580368508999074582060051634838644602643053987541330704250804113763116481715789046345103637499263023010262981424353303455895136078392888917287624556531943258481684832291973521150885714116067074930517994190539920722491320976902829495744056886210192233389580755420899738522937648394227402390702330099496807362869671026699426805184618416124104791530079461476962028759434509481694018881990446264880584954755760905927345992615704796517487874397651520599595221475268129979720133819294730984578311957691912183827696105582110206095678990209759197332583970848040876664031292715580840572047022015826723694710397190908659552192867585306050070386222272479363180722180002642992577178535160310668279297267270405423834922486975598472331636227106500123374700608863170103204302958760808928648769586282354835595816257707697414531534769618259885298062474094825741078372842707939950089694335321166042665439533704060709513467190822426335674364552523724165755601535774805701906413007756632972377922107515603609910096855696007775027848395607427622792595340036905224655924143938443577251585038707678449155956417384205047748334317183461888042394678867220576163188901478109979870428369076243864413707896859143589316040184237238633713272619434709551381092372214004652199842248222640985831673185688501306552434059048088278372761651503370832965542070302219837542068708166251380222020337229459955415753021514913738667382415311798107312684287721723161817076703751981800127244811877343124987651782592446141297447239433252457195005842845223253257426774217571437184406106756601118284340296449171333361010304182688959318565097344954352285500865189326292850099256791779430928344844511481639988692755172707891938634255473902113607605794341721036649755118753319892552992794729452697818766966720476474514817676942580761044956761827001284020489621073870332695963269655189195427448270929901839477005311145793555216119419718161711655703089008417719897952492273555258149556967285558952975042533741858657931916310436596101846631056269888925683869089804543854026046055357389285761595526006444516525025871807017898534048437873276881770543580694466418986677958189190726989402453539163968339811042853296)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630174915046479409935964091252235528474632063256220703653888 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16865
  rw [show get s25 16865 = 232488804171798923630174915046479409935964091252235528474632063256220703653888 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit6 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (232488804171798923630174915046479409935964091252235528474632063256220703653888 : Nat).testBit i → i=28 ∨ i=41 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630174915046479409935964091252235528474632063256220703653888 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630174915046479409935964091252235528474632063256220703653888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630174915046479409935964091252235528474632063256220703653888 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
