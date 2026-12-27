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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 81000833945388945089052676) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 18143082831881))) (.fork (.fork (leaf 18143082815497) (leaf 44531361882121)) (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 114908697043081) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 46730922074131) (leaf 46730922074117)))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 6715326495144419672198)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768329)))))) (.fork (.fork (.fork (.fork (leaf 48930482233367) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 101715631349909) (leaf 119309428007061)) (.fork (leaf 101715631349897) (.fork (leaf 119309428007049) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165847) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550798350) (leaf 88521357615247)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014166282391)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342700049)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 98417364983939))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (.fork (leaf 56628540137507) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)) (.fork (leaf 127005338443943) (leaf 127005338427555))) (.fork (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (.fork (leaf 8486322024707295297670) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 26940786663461) (leaf 57727112241189)) (.fork (leaf 26940786663433) (leaf 57727649128487))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 8560081976655523119240)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129204227498147))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 130304007577771) (leaf 95119232770189))) (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 103915728511141) (.fork (leaf 130304812916909) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (.fork (leaf 61026184060967) (leaf 61026049810471)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 97318524510375) (leaf 105015240155307)) (.fork (leaf 97318524510351) (.fork (leaf 131403519221931) (leaf 105015240155303))))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 105015105904807) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746027) (leaf 131404458746023)) (.fork (leaf 131404458745999) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))))) (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605737)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 35737416572945) (leaf 62126769446953)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497320592))) (.fork (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (.fork (leaf 63225878470707) (leaf 63225610002467)))))) (.fork (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 134702859460773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 66524279021593) (leaf 101716973658265)) (.fork (leaf 9150449853405433495704) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (.fork (leaf 68723839311931) (leaf 68723570860077)))) (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 103916399665325) (.fork (leaf 139100906021045) (leaf 139100906021037)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582))))) (.fork (.fork (.fork (leaf 35738221944865) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 55531042054213)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 6912811079) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 7181393995))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121510062301387)))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62127843418185)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912724066449)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855378520966094717072) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076883)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (leaf 65426915254343) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 122609976631495) (leaf 118211661586583)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 67626206978123))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 138003542139083))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 123710025212113)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025179345)) (.fork (leaf 141302345490649) (leaf 141302345490641))) (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))))) (.fork (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930430971941))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 9150666052579048063176))))) (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 68726792478821))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363537) (leaf 141303419363505)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419314353) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (leaf 68727732019293)) (.fork (leaf 70926889492573) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 141304224719069))) (.fork (.fork (leaf 141304224653533) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 69827243663455) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 141304358985967) (leaf 141304358953199)) (.fork (leaf 141304358953183) (.fork (leaf 141304358887647) (leaf 141304358887615)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358904033) (leaf 141304224686305))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3162371))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3211529)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3195149))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (.fork (leaf 3490073) (leaf 3522841)))))) (.fork (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3359007) (leaf 3178789)) (.fork (leaf 3227943) (.fork (leaf 3326247) (leaf 3375401))))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3195179) (leaf 3244331)))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3244349)) (.fork (leaf 3309885) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))))) (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3457353) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539285) (leaf 3178841)) (.fork (leaf 3178845) (leaf 3342685))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687))))) (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3195245) (.fork (leaf 3244397) (leaf 3309933)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539315) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138823) (leaf 10200743943)))))) (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10604306462))) (.fork (.fork (leaf 11543830572) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 16107044871)))) (.fork (.fork (leaf 16107233392) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10200743947)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10604339230))) (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12214951990) (.fork (leaf 12483387450) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (.fork (leaf 86871082516496) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 138548129792016) (leaf 85772107743256)) (.fork (leaf 86871619387416) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 100066027552796) (leaf 102265050841116))) (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476))))) (.fork (.fork (.fork (leaf 131951865233436) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (.fork (leaf 116558836432926) (leaf 123155906297886)))))) (.fork (.fork (.fork (.fork (leaf 125354929586206) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 11543371820) (.fork (leaf 123156845821996) (leaf 125355869110316))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 102266258800686)))) (.fork (.fork (leaf 11677589550) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 15033172047)))))) (.fork (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 17046683727))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 3, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 27] (by decide)),⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 23, 3] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 2 (by decide))⟩,⟨(m.bitC 29 4 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 35 3 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 5 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,151735020720140,81367350284301,151742536912910,327691245096975,362875617185808,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,59379802542105,332092513292314,340888606314523,464033908625436,340889143185437,464034445496350,393666775060511,464035519238176,85771840229409,94567933251618,94568470122531,367281180872740,376077273894949,393669459939366,376077810765863,499223113076776,393671070552105,499224186818602,23356280875,27651248172,57720213550,62015180847,62015639600,62013018161,178140481753139,195732667797556,195734815412277,178140479787062,230921334984759,195732665831480,459649822396473,477242008440890,512426380529723,442056560644156,512430675628093,512426378563646,24430153791,28725579840,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,178141553659978,239718501879883,239714204815436,459650896138317,486040249208910,521224621297743,459650894303312,486039175204945,521223547293778,450852653797459,521227842523220,486039173369941,521223545458774,21745864792,25503961178,29798928476,21206896734,32174977212080062009439,208931102888032,261707661021281,195736424386658,208930563919971,490439906529380,472846644777061,543218612277350,208932176760935,270504827916392,204533591281769,208931637792874,490441517404267,486042933760108,552014168559725,486042931925102,490440980271215,490440978436208,481642737930353,552013629591666,34536448719079703908467,244119770468468,230925091967093,244119231500406,525629111111799,512434432610424,525628574109817,508035312357498,543222907768955,525628572143740,543220758188157,244120844341374,239722258862207,244120305373312,525630184984705,552018464051330,521231599505539,525629647851652,552019000922245,525629646016646,516831405510791,552017925083272,31947657353,33021399178,31410196619,31409672332,31408623757,33021464718,31947067535,31946543248,31945494673,33020809362,33020285075,33019236500,26576785557,22281818262,3664450022650534889795930886295,66311590040,67385331865,65774129306,65773605019,65772556444,67385397405,66311000222,66310475935,66309427360,67384742049,67384217762,67383169187,60941766820,60940718245,56645750950,302267762492004626020765863,274910391472296,266113224183977,266113223659690,274909317206187,274909316681900,257312835670189,556418657849518,556418657325231,556418656276656,538822176313521,538822175264946,538817880297651,279308438048948,266113761120437,266113760596150,266113759547575,279307900653752,279307900129465,279307899080890,261711418069179,261707123101884,560817241297085,560817240772798,279309511921855,274910928015552,274910927491265,274910926442690,279308974526659,279308974002372,279308972953797,270508584964294,270504289996999,560818852565192,556420268658889,556420268134602,556420267086027,560818315169996,560818314645709,560818313597134,552017925607631,552013630640336,4107749085576597714,30507002302834934255472677865918675,379611858025047785011482837,25962752060549764190518612958613719,3723878398533908715133967536345,35421856170492501987547,33945864616760112255198,35421892403824187412705,374793864665728548109258981,2416744297419774144179768430822,295012731564574974149791976,2525699939344351588941450088682,25962752079892577304352679485509870,27451673835331179581681,295005647204103767823323380,251482546378130106297258230,30506011840789485172599468301488375,25962752021863695240977312612389112,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129757137703194,120959970414875,120959969890588,129756063437085,129756062912798,411265941475615,398071264547104,398071264022817,411265404080418,411265403556131,391706724319651455163306276,31289353326164871090469,33650536567599693697318,394124871286943072905269543,33945864629959086248232,186939257491753,472847183614250,481643276636459,468448598135084,481643813507373,472846644646190,481642737668399,226526510551344,235322603573553,222127925072178,508035851194675,516831944216884,503637265715509,508035312226615,516831405248824,25962752060549764190503219527389498,2525699939344351588937154498875,2357267556681259372349974155580,229719520423821942130184510,1742366691202571997660393992291733856555327,110874169664,26714110299565811962179,2476177510334501902959958921541,220047817025446136090661190,37635807919851809476936,379619974628471217820340554,305892768649057683332469068,257527913381994995692802382,2079954478262363281442927645007,2079965361398734984301899256144,276870726549865660946780498,3179184782133857213496648733013,111947911511,110876397913,29856974723800339790458176694391130,461828554846805744978694492,473913975381508598435877213,2476177510334555939557612818782,494455678061052546466845024,2297839181240535331792960917858,2367220645020199975997378335075,2060145022143449308805405741412,2476152119350389026210031047014,2476177510334592010144664064359,102822875496,305893211515041635553841514,116243075435,3733781910583041524623104545133,291385511383846930658562415,461828554846805749273661809,295010370147117758516138355,278084965896596592349352309,31288614639056880046455,3268312835528038054057002471801,102823137661,84567363967,116242747776,2416750342639168027681126224257,102286266754,113023684995,110874038660,101210362245,102284431750,3773395991840173693419877044615,696981374102783336584288512231770890441096,113021522313,110337495434,696979375635865440794415236090395668844940,478750269027835068952154509,484784271504135513069195663,3723878398533872666537954611600,3819501137640591762,3070237586602510439716137669011,696981373615926277934134157719443315626390,2198811231504886504404969623960,162185370026511246986551563982979010969,113022505370,27747218134252147839388,3783299521305122794240196153758,470287788290532664729211301,105505984934,8600633083084023788327799076557224,470277161668759962972721577,67797605706495997883648211980384342445,3070244840157428127491185906094,2416744297419774144189433156015,24015571433298488652639064568369584,24015492190628864552925920927945137,85080896402656397139494066357909393845,302266581756288517379789238,3723877189608053071708579172792,461828407236833154376339897,3763492480381354750471275680186,111948763579,37192671763905632932287,83493163457,111950074306,3793203041324257920268678074820,25151356591633120091278263918105030,3783299521305122734857978089927,241929556506479473904538696812158292424,3525801946881099906468214346185,284130628156466261864092106,25151445801896717317554086385226187,3525797111177821447951515521484,114095002061,214005108028242838743290318,102820975056,3080149578991026791500423827921,290165220424088119545827794,284125610047548079492993492,295012731672674566863458773,3723878399419406515654096589270,2357267556681259363553881133527,1881880445346907620353327534552,3179184781248341435960600039898,46773449806549502104435078530350984275945695023581,281711300074929634634568161,297430878405763610013012452,3169281252668854067275066937829,10304078169458791172989369094705638,1733320387077744297390018793959,114094805480,101209903593,3733752895034952956849879781866,696981374102783336584288512231770889916908,302266581756288516842918381,37192671561571062813167,3733781915305984538622387294704,30992779768966474831232562157818354,555392668548685884668290331002590109766132,16815420743458435572145318164672261282710884860,549962108708018707481807933682904878748159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 63549200366512529604301892032869575564216398820955091878392380288652303570278308255744564131048469180918228986678610962174930363387324837874373600128854689161086579020652028374118745540832868233138421974427907669008560878686310298580256463636372932614113462068228937142184372680937687560671740411421973414093453520931019668593696959160641045729668903307530390410348567104604552900607186742032638423268411249933605893879261476844238162279636384149302012324334624579187980420883046060851258250903597495991327495659933693849840219988101845843152031372442131826293528854323087624449079985947495030673573720909974925873327449416051151743942565000639001355005861474119527208079268826412206094020239285306752389210058434523221903844606691938879051947469918814976786356495571132384249892444948214265481363880106320257249456950058623621135535344806070086451608303985902328601270597734330458162986183920882576512966623725914679427827356488714335883588099840917442363043083352902012130871902523131837412832718746500683795391988568239568390276012961749440077167744064169564289972195498739597224721147586356057722116892979542690442616192887109247379552722669015442363673395685492261122675220765718696895804235772833320119365987975058721596259135384649853842277661791633565214932378677402312326950955292050495276754506838306017839743109940364441190864579862026656785662622420860301316113929491714005943233585795340495034503322587231127728199157782289760359309228847573057446078838067500553005741632278630058942918557580913023305958983632323428527752179274754958639954333252212227057803301586575605288131277897725823303512227219960636942447463728315819518597819505842640717629868796205942584301008595979345943167737407887706782280215912874173993780151974661139924573448494445927739253598780580140152371110612240876380764498170117256220039485931233185981200241844006621155433009208217133248213776087171904940014409264850858921281847744137146652695137253044839819028957432098806226379481716808468958382846821947334615661422416825267981300374496045330461031396958988196381125751002611758595112045953755836614863115046837111568672022932350743802495298638743206949182876620127346804643296526126576814348503438133928626762904371203294628712226398693585724770887464774611557190739682748081942865287349580662363254646940380874983814948050290819875896839416155170621529416117403400833064037715550862415049171883040128841942850192496168435198545012598793633182698251740423504374865668741328405368153067265995204419125068771953453135274176422871432070068696365006732572178931576735074578651478051136463469595107133073887709133492889109837790546963723052357135796178053610883336888276534825249222008931662493558648956200855462818945655709204986332604531881224472067124032767418949576362190863399980278097156624552258026078273642527797884973111225119804019748265096689664126730599760881922967744946555212480760012087725949132087347153344045070670840690173034371853761324738583271363676963385582563940436159732691072437552200727263590188879925697510888413790451560084838936453749866078409485058177570949746918976671233288363663131031450083034470701268603339977246290364618672093491128645868115250878355573659374196582217139305925949140973536015739456097808548056010102040751468083585009890506477569252022683171091272574438603381109776310545099645465208017582517966339592842919770546215062711117379955025621029863684871492147220067671057661214810122200115338566957087716420498472938159605050139762809966235349482850314883160340044196308872740607141374060101769633841320910016719592532038630746321821379291638520435629986109149412547867234052502309065383632587921657987010604788743207194911520466959841321963501452199959255847492472112213538355257431557883531824408391824613115168931306088341642349349338713334614385395435077589996387624119108840603447807686260039103030191823056939861127647135632089831802662763494043687382951679209199862823204902243538305556149546076649728289361141435502174958974972568754920034992718747033965016344800326370052879177424184682915177033114105031461858522299188341097517926770977193505900820443080749366782057368875245506118612502514197341751669094622289948007999808378020826101053934570075656229523605535794694659093882321827768199220219408860814420233178252918905905239221350334218510549936990402677511534465129602673793557663465729753964571960076082923448594411827496962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [75729922594317519256485578309858745209281148339661022053995016,36602664210315653419530,101212262923,29856974740725743986936144111047181,308312391481982579375968783,86177976848,70456386216624323759461067773664432660,30506011840789780536712606355067413,115170382358,461828554846790351815905816,3367340786149004507199608328729,24177890131257704209623073411109404,30992789678531565930422283925426717,30992789678531565930457468298039839,479948568225676996370371105,70452816175774495827795735522111001126,101210690087,479958604479581744309408297,400169500385016218778800682,70457359891139638563532955323616924205,110873776686,268405146651463656569279025,14006076773995675188055228005373995211708666418,3733781910583005487027845075508,24015403004544226530929624579445303,30506011840789780536677421982454328,696982703574227489305465605738508566008378,3733752895034952956850417570363,30506011848043778176258150432543292,3733752895034952956850416652861,25151445798269497118827035401425471,2416735828444972180940004954688,114097164865,4209150892753042071183292895810,37635771961429442105924,253228318989209752806616308309103350347,696978715322273227601225813210044405650006,195868859424670205243167321,227305210955793596409877082,3723877189608053071699988222555,101209379420,3723878398533908723922275439198,3723878398533908688737902826080,268405146651490075718423139,116242879076,30830530399284500837764638585557605,3763492480676610742045980365414,3783299521305122776637540635243,3783299521305122741453168022124,24015403004544226548948421135438445,30506011840789780536692826153063022,30506011840789780536677421714018928,2337458098053444064108645585522,253892933046530587658666959617190630003,102821302900,696982703330828645146361929322973008728696,696979375635865440794415236090395400508026,2080014525801965732134944946546010033033852,31289353326164871647869,30507002302834934255441881071325823,2292419178002394448254877134422637060821637,213351479155282403686396023352931914375,3109780340941191465814249509512,22717170333585490824875045145940617,22717170344465971189690463112794762,3763492480381300654491941311116,30506011840789780536712618435154573,111947453070,3179160593728676871368181158544,162184964378319173067663356096038965905,113021063826,86177518227,3763492480381408776077034001044,374776154674522877107835542,3070166259093691429063660081815,67798417171261757632956485501488140956,127895220370994013727906730510039206600894300590751,27747218134218052375201,257527470516024240295744162,642522233876553221188050605144374569472677,2476177510334501825987165655718,3723878398533818651929728488105,114094019242,110873252523,25962752060549764298607203038302892,305885979634672033417990829,3733792796670694094499694645934,3793203032468739777818263032495,3179184781248251330974113829553,302259497341767517918794418,25962752021863695240977312612127412,109799772853,251480184924657298249781942,461828554846790343225610935,2416716485041508486718147039928,37339633152170875228858,3070233959825105641224507953851,20122260008790461174800590100402876,696967412583903376551116235834102146798270,24015571418791378817272311907095232,24015403004543193405155310282773185,3723878399419406482655862362818,20852832872608580061195873502106307,3733781910583041515824864039620,4288379048182891878979671691974,116241765063,30506011840787714231125196656087752,295005647150034184015811273,3080149569840360739476367479498,25962752021863695313052503131984587,388084079850297972158829260,3070273863969513885511768937165,305895129976429694563029711,163514598081719703039442565708676731602,305893801864919384413311700,34831632655246777520854,25475944477188039748974511996179159,111949288152,3070233959382329738058779628249,454574557099129818909020892,3624823851101936661010415194845,297428516934256594264888031,285340734711801393967174369,696981374102783355927101626065837685215971,83086648750900355681845256572353123045,374784271350003903954096871,287123632921345234632269049637967237866,84416120135595684984141948115236295412,489630011036498777707057910,84415795448678549124482310457865507576,3466348180898822679940456747770,3723878399124258614864468775677,3783299521305122770042350179070,70456386216624325530816945786311742210,9317956058027188911068416241286539404453251273538647954182,32470161148251430589192,99063206665,25962752021863695096846731642180365,224883225155995071631201038,30992789678531565876407674893996816,2069153403848387370242970064074004170412818,2047375332365407684828060050179816663683861,454574999821002989960434457,29856974723800339718409370964759322,379620269776376397172642591,37192743713720954688293,3783299521304906568672933286694,253903156381349691753352912505582621480,1257893374844260006642536715049,696982703249669311892161292249144396911407,30992789678531565930450872033055562,5709682305686148389784761010693343481540088651,10304662526724178028491843487175500,3793203040733890052314860622669,85080896402689045516077917554661626706,304674690433802035743036247,3654553757219443239057912435545,32470107067659619963738,51628745617275721801073599568143214025910547579068440885728231,696978714916565614411619260651752140182513,696978714916565619247766071640161929794546,2069166696128345225446328200138583983821813,11240817044457955116154887112359167913551500287]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 388841442381174942294408020065565633918350684396916364740786278811169795131710112678181504063915155357756026714859181369016264730244381089816046209501162611816775070617536110293382651119485389834185323462922628467130737544758249123090600579582240709655795332817408017460579142360822498168739645809197036167067407842794070397103850198845845211490878647906387077163556653371126619947149659310145198124109075598942303633966876891438001468876756410020570088105765534386316795005687092056773191550655794156637581020404217281455087939987633535390474976984403776441605362458184120282472486190867073907935859760190325268065651194948309103034298779262042302062084414723112186384424742570083095460481509535906248444751321993715925577060928134379151635112428444979892722702674677269378624437558371831414850716295881870667023284038055373674178337628525718247872202756310432872717202709102209889334840972922873757051809923611591287198455797619563888885428315417255433972857840867151074157241064786504861686741865868543182704047702124575986541723372932873468604717118484941446200191480462683981705201128764821033021467347300069403074722998952210701535763512843500319149145776764011956572158653931606901973276466345720908371424670178007696980258362468433108897054940440609372665832576727053402092899298215708026558127713061585230132975519911754052891331652288745366664408972833854358170048452523051349620266984311257990827357075106066940233903788023772087255903942010777301659673816148840875556378856997051403538672503845170500204478836072462404788235240448096091657165179137611022042520901603636200519738673522179443480993992785109669586129091766817689817749512816909349547654519233697620039414857706391693424996996150169596966143092049940443944828550296478736253207313628913637959139384436612809916066204506197253177816919297708181288262130208014399782542253552150048539578454464120804912259254523090420965408505890495838903364690208047405296297642807337724906055613449006056621984153238424530845392070057298695103054633453018019213584444757426668977823582564979280053265385458253271880747483037895822296575708736722871124032835044183228284937792691163702874296419037864727272772190321872014599346781621318910128838009967920739592075974718369807328372219242847097599149761716342127667007481851538226588146985275771578529983124702056732789406564422074601954047986870403427749428092078980060926550423225666498249789546515951291885675847475868091391357602528634300300199992129160620966950583253097572103872819794996753957669431802466093207037485880226772661362876068382920884606324535926580753881431723629051062269273305612081580855260182160763813548950602101309684253003950299633128890355307052063678074765717647219080714023213730684509245460734672034692346161201173642644908312858543723866415839774825869798014004684724683093903521407497058946351903239255127121156896372066056065827289980526723010180639861071092803389641548911791666583326539696813295093651902918678645236465393545742657505853440037269770874322789642085657819403572847250973275956424249393923362588663447879143987930759895486887827137072934548333488426436132974644922064440301765938093715981368344578896519667844779131965250519755462090399733151843973323868943107545163179655603603943473202477269282164681470860284721986612732228233122249756935432834417856519062063747619449301772152897325074824977342894095330933358379735757529898394357194236224075755153825995045137334911956413927823262920)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080734054267234404707669726008054797,302267467254038449236808906,188614860271684261275112651,4576057476125529293,295011108088938300936131792,29856974733472189105270564448539857,127895220419994674564521869248765150071068923040978,35420667275173707650261,26861378024972473799895,11285538356791257764309948971861605870817875164,166172485690399667443894345174160053471,37487062721259958670561,383168100815253521239532163320635263188547134939370722,220050178208687569570338019,33059484033738884519141,257528946796050265823352046,272041074722333990310548719,16772098722737419833344466591986353492928369905,4540129834176255219,23909772878986988360948,32321614270791040505078,25962752021863695240970715810796801,37191986873674107360515,3763492480381300700669818606852,270822406301289403860784392,25962752079892577412450068075025673,304672329250560597161809167,37486702611429177890065,470287197922664710911759635,459410703171527897864082709,212686865117708156677037263273415972254,295012731564574974148908455,276870726549887653323347393,25962752089563983969364899496498627,85080896402675740690495679971961869781,680637185043761743939122031412482794526175,30506011840789780536690616122512864,51629113476088002468328516552219831880671512484820091581371880,33060384698677232178666,30507259758095331026126583596062187,3773396000105323967916474635756,85080734133505069652937873131429991919,2416724952245188739340851320305,85080734133502650030519274997690799602,85080896402675740690495677771059336691,25962752094399687247816819125556725,374785156793719442012575223,3783299521305122770040470345208,468280382616925646485327670351186534471162,282920816586768156946470395,2515763782460643874219018294780,2515764992124405309390612993533,2515784337298990773598057010686,2377097571032919136386000229887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 312921647852400538503365243009449914947681109248206193290781738601676318421708225590020106164864171791251509774543638338733934940004135924239785340487155868887555819591168453220765520729591362676260001388613638685025326952209837003800020108852481894508209857120036487478352995753151352546142998665147555457634778186653295003272116829644682424417988550045561529865349608095777876498533526517829610830734397086915372285132093337054312200246168279635117682676733971736583866257343324727682118925390643623437172189195722469495144103303024951597037438702627147069485982387679914274425995266211758687255149054740407003651243139756967505738506240381813724699098110624865524815639805749224341948701922018070187971019639898224868320761826058857697458876070210147399733255284808448972849216864775347576979511559142050449457077401976268940552167676091874509279130052278847760060495107410122994894622137158405816921357695526945028634368461177792061601220856024545411865351226688319608699075543935254911024831949984296304442570054668859327907234298550115984556381302222351710495299833787570621718883843318165726080525040249673584579058231300087591383991160226668129952001501747640444285911697790566550648335842558662392437217591300339738929588174996517691615312947712254772308774868172795766635376099445232845081026271626325304484348680251899510744283674705404394769954238311843258724617817927620246471322088687569835816890792218004704519030830219599201964914709057497021418624102931654760002035457889941238734594523794362985168901681821195607214499990802792899547975418729856150156884938443065949783117178032379593532168568295737435039121308577524734249176423127310708497923787235268998277039456189252335898372498562061738113125301810798204741817987760505167117087079763744354065246458122469179549623557320394297220515841375856906890506877451575537706263577680333782518364302645380133720033552926043928674758951920829336073298099143340336956557495903064329543128060412656492086767384950011924325879524253388001225400387711118041476253850305099234089476240104538725003584692255318461340768424963433830851487196847970462463064634443740530589395296609589793462548355038822504452356391172657906387539120129020404513118397737647783142807549096953890840322557306526916953277179299471758996785201928597581901729261125046393519384790215721397178849016501503340886086947640258443412300898599140445104745224493775803548147682871629201878627314264116447502462640347223366855280893698893479003915844047072883679137643428316417346248871903237179542610929832378143900135998946404234513990663583959783046495689188553041059421413140717230423450256628122747542567962972641498521781203421546687102019985561110746985154696517769559524577244012386331659165319509017136175171416542463527358101551582834788522130383234109523622785348114222516827611625646238578374333704966069796992729443653899154696257451731135819830964350589034977671545524575903239482972560594984866163543088888666885278730300723301043430741484693886580425012904523809878793454059348552410970062819171538659565165303866983053919229)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2515784337298918592858716771840,308312538371242875119605249,278084522940441686430324226,2218658173032152608243228481027,2387030109256473946003744888324,2278072040624018564600384329221,3763492480381408751883483223559,3644650234838908650420291540489,10385831803405642649075439992346132,30108185147923100734997,32173968282603196323350,32174472685761461818903,27451601799733551109656,34535655966782998517273,33945288098829181195802,33945288098829449795099,26861594246142497986076,34535439789602838222365,27451890065298370401822,34535655962384952006175,29517817271173190391328,30107896891158669956641,31584104822205691008546,26861305980577678693923,33945288085635041662500,31436639013189729228325,285340291935891636538873383,360275537912893099765470760,340930363327552033328272937,442485446296811935570007594,442483380261475680100226603,336094069753274360757032492,319167042135229309839873581,324003335781555780356019758,442485446314837330271344175,355439244482743809409619504,423138205676134613663028785,308303831273901293110203954,272040779628476411782600243,253902021312832249476519476,406213243949297436000261685,19554540751508868847430991642236481,3070244848864345375677988148802,1257819624170995367112986007107,2773092083064675681564833224260,3723878398533872686328894494277,3783298311641415378067088447046,3723878398533908730530352502343,3109856503562975099229216085576,30911660032861337989466484223645257,35049271596843900279592537636476490,67796956609947007405797159546214553163,493256788495342665231177292,493257378863210619048629837,4278468282136083506145896502862,113023030865,105503954514,105504413267,105504937556,105507100245,475112864947218479671547479,475123491568991181428037209,106578548314,107654649435,484794307758040261008234077,484794898125908214825686623,489619974782594029768021601,489630601404366731524511331,109799380580,109799249509,109798790758,109798987367,282920816586768161509873257,282920816586768159362389610,282920816586768155604293227,282920816586783554941097580,282920816586768157751776877,282920816586768158288647790,282920816586801147127141999,282920816586768156141164144,2317687329479273155656084756081,2317687329479129040465861416562,2317687330660261093148757726835,2515777080644479486748745668212,2317687329479345213251196425845,2377127796244516895956285658742,2317687329479093011668305581687,2317687329478804772491765749368,34536232493501968684665,30255578934535570724474,34682797512225863112315,4863988760683452030,4863953572553266817,25680714368654209062532,25680678313468911031943,32470161148247404025481,1267804147680352996499180033675,1198451700629332496592531134095,2505892906980683546669371758224,2505892906980683557664488035985,4169536812676645655879899420306,3179184781248341367782288168596,295012731564541987458782869,295012731618629172310709910,279819694398664145425769331780353824408,37487134778853997385370,37487135036140255418013,1723408403692193909041206793889,278084522940465881591715493,295012731618624756815861414,3723878398533530386369204688551,3070237586602510439716138194600,26861197825993812514474,35569448322215824234156,3070237586602564485112032073389,2099742175634949512620741105327,388084079742198385351595696,302264220284781501363099313,302264663006639271734515379,2060145022143449308805405611700,2476148492572930182314990343863,2525695107773648276458404779704,2416739461273719756116578145977,4576066273292424894,280495733139332452742371007,2476144861072528324441068771009,37488252071820866033347,2317670402008627025684533745348,26043881732822558899625518589286085,30831778316589461103425851427264200,388083340809480362934343370,2228560484715800079741590738635,85080734133505068915752721102109677262,2387034944959824462117971302097,249913038346299138246847887147439757012,167502525477800362327216208234809530071,155537688445777277235920120474265065177,34683139858365310703324,2347406355559875410397355841245,32174472685761461917406,1377629194593401295419422526826369738512098,2416739461273719753907621893861,696978715322273227600782983254887592302311,37044413121220783445736,2545499734240176183113789085418,94230648555,156867889997223168094090569998993856237,63810651965122397204138449283530168049,2476164203885642158507327035122,2525624985795799388758018594549,85080409258360599022162506002838886137,1703601363063627824642283935482,224883226236867782588110587,188613679680063543058405116,308313128739110827594749694,2476109802223759500195002423039,308312391481982578569746176,383169562539996314090547665756871221550233069853808410,10385831803404903968651367227889446,32764300128355721910056,3723878398533314149815147075369,3070273862641348312204681221930,305895276973780781826447149,2337456890013122228009368131375,3733781919438559667073521162032,162184964348604980624268238839980660530,264782796933714012697237300,166172485977601756558102564550025910071,308303831273901288814614328,2238410805652363463629657446201,295012731564508993519982394,411048357058066173695498044,162185045507957588559716681241761814334,696981374102783355927101626065837685741375,273243506459275586067208000,308312391481967185406957377,166172485670591416561234960056685762372,10081102089497421340724027127547248812059662150,2228558066273847025726294824775,3723869935315049452601081599816,25151386309447765522154606459918153,2159214076980314538672990852938,28883300214535773545715035251447627,28883389355890008650011861386041164,443691420259010822885676877,383169562540050774555539197003826170395459538651518815,229723652998950395410487136,24015403004543045831202720606361441,3723878398533656513547049146210,2387020430027524740010880538467,3525891407391679324835229603684,2416730997464582686614689027941,3842681951956134581177951197030,3763492480381300674281539540841,29856974723800044570495395517994858,286549955535098258517792620,1377619889186025468461773416197887034791791,307100218566825491315857265,3109858921414632362678089488242,304674986644565520563869555,19148892559436573398894741836928884,357857391305911442713319286,83086567542033778560863185592665511804,3733781917667456045622029195134,287759176754973586400647039,696981374021624002115848816784934402692993,4107742508908418946,18662045389796670932001409809127299,295011108088942715088803716,275661947511497510402856837,696982703249649489134464017534816590239622,37045314008291889780616,2238421686427551918456736683913,499305107644886658792232842,295012731672674566862411659,5397357526730481009848130093306693315467614092,2387020430027524740010343667597,295010370201160965587343246,1328615238961551985236105982890215088199567,297428516934256610371114896,20365995605281247586097345128961941,275662537807290264305571734,164844069486232948137899918192171685805,2159163297520647770226830481327,144902403591351316127886677234905126832,15172846946064592977805315045988275,2387033729982698209565729757108,194660524026999681231361973,36455018197933184128951,34831632655242214119353,2228552013231916634714707072954,25962752096817538851017280992876478,3179184781248089192591434487743,2159214076980386613859214825408,32764840562511371802566,297428959638095568348846025,696982703574217583366856150860193460918218,25962752021863400093072131648690124,19230042004891512724025255679367118,11240887867063642683024572968393409881541842902,19554590255807385621880844437034968,628608254103506612568437919512816461300472569293975172124856489949,158197361104602996403881832455363663843,25962752060549764262578405214033893,696981374102832883207163850541287111137256,696978715322273238481558189741706977777642,25151356650877569018342764038395883,34481294777909059709349235788093421,3109856503562993133419739551726,114741705673142131389597112736167535688108504750063,193451598171349688572155888,3783299521305176813237878626289,20122596786517113276116318117042165,28042438110221288937463,3549179592655149049,696978715159984189434856885181354175928316,227305653569584767202826238,20284756967689660767814480957872127]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7839380193111497202530441136585062814940006949450427296152160563132173796844999490275556230857092586921735847740884373793618268353457377885189471179094316245400928577719218819439454545143125195373219763618829054140061454335886149801852848630687675205067641591304958814442224831529110660589281351561375896561119040679424032051413271928082642535404990917060241731414303496961503808044839470935452059241569799511065616112446993666618778142527185271294619589456170679714943190073154065320745814184401402425362416212439556410080502063897638860946820005766621314210780527145320367549310043976185347334742323790914789590586223979918064516960057282524519460358650444396288908991059494138855335897100418521984644106103029408510675008086244631903865350172412289639805001851190573584401844135113376640860214871471440212682492067458791636610464592978665609679085824939486640778257570676987174210523894381712996168606407131504443242424618738782332710702411107691985918524667357964664402058251471348938577374182959523773332051100317096921953379012025104435051804672683779935488160502055647059544017919671285712831431679562234907703951749132479951505024416556605287094568590676104827146766151000058572861321594657214223791525849840663629408464703935794783666140340772154770836670124176634688787450245759296861033584662200937898031999649317609555393239254066044986728779672278604336845043524250954445252303408826882226942937213519931631548271376701283984385777327809767395515324677661387713083235564475884756941333272570617376651033336454004502137609105895849513353490279091866348501370738207355093305091852989184583195277432777568239075061452501520461623721979697388202973875718654983292658105332273435706740646732045030521858997051081441420073040473927667661217354658474582504722565261286644995280101619396319412613289128473315588010052952310492093217710837209287080312651565524494539469657998775093866679655060905560331792276918749865030671066448020366327739168863625887549682367988321611815106308118858636414584183672794078075904272669145497104541500002551732091243182012343425245711258684954314351778859553419679648137481393443714705538603950500580778677356049191131425098545051382442422737899731544156999642463361862772548595479827970278251701637712992922127917180178443920293356691389643822880750629759365880146405093796390252614185646066387492109829027346893905982513544622498291121149414888341371765347028189111743937321852031729038510421716374888235387999728211879562316906275061391243259100315878817206841278432477502790680514285425573005580145702080801883414942197120992757007018797860526117393721414350096029553855128042716521582109828037089327454894036581919709244276956468012394735232784647749537722611581637036442040663184899963939229251979537681917709799158247615020610884194988106044342000787814053593430173178474094062389047029046963808431529358648560805580922753638039634814264294439386764003776043750050220432105891234543040252129794322163121505335652929549026944269740887572067811854137163550906017984080240083269093461130995650627622574445663707986491575565026386566492012971992439068158718128820159869979793741278874133780894568121460325988665958254727995885010706208395008624854861390680914052522209706407777490599220471665291640182548551528623432960002092398313488817895944400444553772915368705209929816109042069571941435088959223188979360194320495665058497918620372106141717800842178526590635333220933802703010346493062826454168027148636649020091240485969260981729473552659893217952063637935728764291765031737556007687520813087922512504917672365463603746363124626103033317386741722153458913700075614803236254993971868006015016191425595860286840276508466454832195074473345841706537246047955019127713116300762745540819279952581142312685860508511185283810952735965120991208769053613213107194553171144590796066299326045566406122852373197479742376409651086998)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2476166622032429292946103638016,272040040677724198036314113,25680714168521618855939,1361289658887129437629985866436475190384647,2347411190672011249859039205384,290167581445112009000785929,25714074064434744971474952225306577451899612429104711260411919,25962752079892577412441265270200337,3733781917667420008022474758163,33208084954392925542421,67797605706495997293460516603259197463,19230042004891512724025267222091800,2416720116099134423836301367321,2436561009897618968197820127259,461828554846816746537981981,19311171596153290128352630305921059,297428516916237797708994596,20690514167402745472228194331531301,25962752021863400093087530717976616,188614860848215382859585579,10304702164990592849198520632842289,454574999820996384031807539,4143813095423580212,25962752060549764298589608973473845,273244834714925284021344310,2218658173032098565047700035639,168167626213903181131345639724951935034,37634727000958949562428,1792746344074731647347022764098,3763488853161210035830299433029,2416735832577565334785567103046,1344948793871870880749050936797056786634826,555407955725550533873889756378362844354636,25962742176372263129399068762052686,2278081712620871291992487630927,20365421138231644363140675460995153,74445774203715787254945616538280204370,3783433726238289540885537298516,23909772878988867475541,5709671416650001251754816520731342320740636759,85080896432399606900892277393736374360,374785156793719442013100122,83086648750881012868731422505289914461,3070240004454149668973682399326,303470489178635823590807648,135596509794256877749549948823650834529,1383073708244919693518825412260563230988388,3723877189608053051911195859046,10142413177601617588666006243121258,270822407868612443466766443,2337456890013122232409830594669,3466348180898894686956422928495,270830820106540948193810545,2228539924121150308230227040375,454574557099165003281635451,2387036148129485328603557599356,229723357652873638582655106,32617194543530491058307,2941491822516830891126629275780,305895129976429699126925445,1604558906218305766707298179207,305885979526585640750291080,23909790886787887798409,5709671412660369727223117164495756429138106511,295005647150023188899534993,305892768721132856131066003,2416735833167915194939288623252,305895130138592277502957717,305892768648932309475399830,2505873560773170629250093291671,2476167837747515529981718927512,24015403015424706445376282373134489,305891440483358999166458010,307104498445846681106389148,2476167837747515523384649160861,19554233678300153756698561294375070,3070244839271966386558696986783,25962128096456822802563099775244448,155537363828188413600327572470822213794,302264220284781517201021091,1361286335654841096516582153908175760136357,20609434034498828371698909956675753,25962742176372263129407868882032811,30108185147925248514220,272040631477986096472168625,1742394604828461926028754881976698865064114,25680714304861597833396,91545704629,302267762492004611255802038,2387033729982914386746694342842,35049241881443712377145271124760763,5040545601560716992998840440027482803316922556,275657520292902210743572669,285334093019179959473772734,2545511824531678258694675142849,87699421062161743602735848140947942563259446335683,85080490189924980418096507144166086852,13827159004460654736820486876101890863656540358,213351479155266679680882796648219744460,25962752094399687139728229582411981,269618647533855360819271886,3070166259093691409269766527183,1252388661319736990660199938213512211208402,295005647204103770776639699,295010370201167567222085844,74445774203715786664649797383481399512,960849642111876933478133627627552865785847847724456181,2505882017350193135371082406135,10304702164990297935546492332054779,284125314881608709078587644,24014927624686742370886763183380734,257528356446190115056556287,2238410805652417500228116125952,85080896432399606901774991719746803972,3723878398533872664338930374919,2505882025615091047742397356297,3070196483124643542324197759243,3723878398533818623342425708812,10142403270453787094221273487939853,2515783121436420671368144132366,1238086335248711590374569449743,3179184781248305345582339823889,478752777568851908727478548,307102578200817654910195989,34388009943404070902038,3723878398533602450560311925015,206050948117094091949500404585345521946,270822407382285270320552220,270830672082147016885279005,252571494337873805696005995373471340830,228514579497248373164874016,228514579497248394639710497,27894846130026611874083,80427462424200768616644316187373902121,2268149173217337386396398393642,308312391481989175639513387,196735561181581219042491285537764317522,276871759855834540557343059,3723878398533818590357076351381,253907698650631610280138872415893887386,4549776740750834836536948293493531763521231260,11240882405261345318020351229743313388028434847,8386082106241005575766353622873513864410601898,33797822254624552360364,276871759909884328860096941,1851292943533957138917554248952940975528371,34387757706632512018868,2069142769780992557964132143445694497593785,10142403264407387631154403240319421,25962752021863400093087526690986430,25962752021863400093087526422354367,32616690140372225661377,37192960029470452226499,30698553024673011177926,37488323869908681136583,307104349556640688754137546,3927605124642085323,37635645810052944599500,35421856282648058960333,1792733045892301342618720016848,37340443892473248225745,31436639006588096059860,37340461887071689808341,1604558904890050121407663053270,19960278086147424687326398017051095,442483380261466868974721496,459410703171512495842433497,305895129976440694243203546,308303831273890294772242907,454574999820961199659194844,302264220284781502705277405,264782501767774642820323806,291385954105702490733386209,272040041236183747312163298,308311652477198167364377061,291384329711228145885452776,264782796915679820830972393,454574999820965605759785450,305891440501511969968036331,2951402603913293970901254085100,1267801733813949090692437678573,1238086335987392014447333906926,4209142428500966916159241984495,3525793483957514632296224037360,162181069680248262223097648416061004273,3783298311641415384663353432562,3723874771756359772857562864115,1267792054142494204109090363894,10304672454429650234265696719575543,8600633083084024112648552952437240,10142324032618538864017868066003449,19797969280835568923860868998011386,10142403270453049909069244167625211,20284578701906152033814639065143804,7789386226204146541703005213366781,1312287004208619690570958978635682527713790,10142403264408420234480365308221951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11269987397842620059890830606495473540627914666152386962950980636361648831348279191544220280796190649706534070347535707622205616859657027425550536195791410041240970548326458038438925234221234618196233335688000209447660476378180510726759335299812793688463849896941706923982556628249460917822034414140391356855889292691257207655530460139624271178513818580762345050878252196415928175788387330456009330721407272774755418551873691812915580734690869867321229558478441766451722884301351279574657071312882430462146123747418924022849707114737436787023126824834218754978934164133142165345410293859507814818948562574133975557262565046416487636974889145646544644264189353135809829958126692250163300434447835282392033946652198255001450419810512177233320612763789205001890589004061630658940999888949952310283949686574982278064028253211873132069554590288612997198895372885464126822802098295170214637745959254928071155576527063109991058530688540210891022231716034921475510336814530405249502948465840970803951377387808325886409058858948449395781203896635047695298869069007251761370267493011047381936297913145344733991002572165260431337097994736540023339429487607691547786820278032986386052860329582247190080625697993578170905572994874422474044855115907640220116110042407666817868718460026533054766404390537056798638567669548913063465486041836051838871023905797838583837406885773692505784988144910655758674669676980352298970760213719549204517881475251463261310868954139489292085362336087408752032942727301326855104368419148756559783545918755495509882185503712259512434074886362715245710261924984999619218104184066572170277170747707077723043291421191931997237578960678574034414724696871937961506667760729233715596711894251166282504029506496316072482764879928758882796942606108055113363712405469011920424539565516485525489452565499429216999863482948870629038089464953676836454192688466749180684790513572687053436239358850480258410127168885988341185868292905722315594346567007142104799909295652633589287727023417309272651316509142173837278014421277767250379726455197242603336402099128783097499327045795428642738592599428015003442440583912851197445584574468916626552929143160661025936145609440151404681188420079658637053522791142433896054938299011440027510041917360862961521852186019240697419623125632536636715257938368165723770332599396642069873357275222516643667457785445419372725465243988320861408741259735564477220506249282564922113142921384077010861235445742384409719675048867388436768066746823391644679622503632659459997575707269901674822598537186834516919147350350460670669531087894880123349688267407207906845789534359880424660742354818259434219686299957701823908682756475344917623369323827311959050369900267442632643908115955807162109876895906993557214081725375623281472914877713816760189774619819606177235243164956551100232148899276486595803489070858957486852302707514969371811856002060802953045286047024657642747083469536026489728918601659520163347879196277551490536180423762553296010801462732804306224502752293598452948380359159057238353461385529349901379108496622013304907293182819269324793481365332593454151276796086399970074095410291366571350997073408761881904523626396129824034408624482905866390787680772646253941044912623725339029943789889958402995467184365761729206097384199334206858710481317147079846002830234611393910330875282305328541438102100325914102774631165678003091791779667221218593544337346742767637909633313212512039992138306082211223245113457865019792759393793978900360548473633244612300922049833272574650096949830431374310621599198757043074631751874365350617068327496753496443623661906260276087620848)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [9087618921352024811390322480585216,162181069650517147179861609111366801922,9817805452357987964935145191152131,10304702164991035931339861804751364,84415876746671973370733302711711668741,78432889877505310913108224986928257542,249923746626636680276808676727407647239,85080409565416877166995646704291879432,84416120135610193864954839932163856905,80427868191265308566993721445680716298,85080409565427757499354152972433267211,57163132643667681455728475384666266124,77102688553871819059429653044181703185,225987908146235002309253588375153842706,252580904514281318110729845164036495891,2052663664323876836022251746954880496638484,696981374102783355927101626057038639700501,555392668548685893131951695983097139042838,1023691663359497750948041213714282748484119,15612209523925131172426983630989572082039036440,46773628239745643809881306854939173011306607483417,1137445807864647083870656279453923267145172274601892378,9244375313765968602896380110397918853172734368122965006875,305890702577699229794441756,305892915610443749014706717,691534197289090749127813928426111381805604,37339633152170874706471,211586961295173613380835880,276871612173769171545463337,3723878398533908723924691360302,226095842306254599969643055,2505877188731220968510434712116,10884048715314325628350915348443376911242893877,2268132247813176961412035648054,2505820363018980637599341615673,220047522994438063445121594,2228535090779325331316591237692,2337514925536680037839022496319,152211778552493072009499121624424520257,2228535088418015971499210840643,2387033736476961006795447835204,1252388666431538102572930962232040731056709,249913362567718171992340805548128901702,305886274782577214113618503,15172975706336231232647801678469705,688507950439738530894606409524663760184880647545690700,10385851610443466499399507460266578,76005891344041691077805420658740860813964299082324,696982703249273116671729099142382898846297,499303630770310708948834907,14317737282552639037985865965296409314996197981,2060180080992452322434877004383,2228539926335264039821157898848,696982703574187846202461666431055875578475,691534862065506381993547226121776928299629,281713808976379604833344111,15416364608281867225941056737024624,568767850125938101635598471981375097205812240438925939,155537363610271070067945943285973785205,69429624603336031361067983527409685141138795534975,2228560484568226127152182827648,6302364048786887155824890715097808965164771841721534126761,37191987010030463195818,11330085368775503865346315405613373906677439151,718423790777537289436037446810386512863284768003103414,1743228743095197694121862142648,82218566838479671345881258259142988210561352604354,1842262738935684133750389152452,4659343235076331685799346800211446158886702006244729559750,1383031172137144089162821679480865202838220,37488107697126567353038,37488324114002409986771,3109858921414614328486222699220,10705370489942649309917622966495084144501791447,691534197289249177647105884107060301568728,37191987108970669972186,8296868230429859070570098719325586049813256925,418008781993320163227756798341443241611647453013132107057856191205,760349158121545135431000193394756200866243530281655014,10304078168249422613473980783991529,308313128414886849001102058,142243623358550576223581199858173614828,1882533338652209332963678425640128877344407278266654255091576497072063292048808697,224885587978555571204659963,149553565999368174913347941166700075778,1012801297660162302333749183912605430094596,149555107502112133697378280161702845193,6253318209919110816975468080483291625299341408993129929485,2080014525801965732132583763304575209904910,9902565434223486303343655326378840543877536529,82219369763317445609812387722598224954527704193824,3109858921414632362678088964897,76738991798911685016038167299531282260972196413661281750096682,28383405286195819974113110669429413185714730312354776898812627348804737860,8578300833283873512444561380683654899524252763189368349748058051712351108744756804196579450690545,126333762846934354870679545189346849806366940980409746313570364018172999337990711415806975]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 220250697472404814488814425510816880709376143074803503637269230802911230004733724190069182267704596122947798998331505729365930189616151778871848463668412124509787394152965230268432917740938500399838764995058916660874962186999179062575094012048769314584261990495361898569465882108571480102169703100635611869593535847865424869510404174976920290149937336954865737700574006046724708815121073127499883721026868689614491136566393511105231541592600658621886897060904333752717411967959560092074361448595677736283103499916504051808959645941765052587444745042087400257073524006343016753279266381176609296682450188144851341245634219376200528489418298409491876356922802683522951306475986088747334540012576714214855154146060409528122143606416285336451039645554879878858272291214644809784259591669084746605310838921088912072482331806574693889290216041804215455092838089029162103917528763447510172480517683911291884132812559252879905021911744481232282279945149890567381028116751685104879716126788773335950315905277056593703037735141354574636653273012318402262201436236794512901959025288798681972801607632600665104284969869063891801854738587380302367474274450576919560201144990912253896531993943155171765803760245480195721305522968033155549719834824769220879022279248313988695619036688239261357924677509989506282115148114833889391511078275840945029496922491970445672550098399794308993019916034636264860907566278270907366573730621321266707648756188231254920493903413399964856502338554856172716754838769402719111444555490350690464508494095060604105193196014464955291592130798486230633161568503947697972031408946445896942528166063266664466167566872649881113759489321462225150205421496744314113103255400299322605396299777744386458127384872143438873859112550368564291575441481439495690851647657819083945340604686486306794716276788252839080692687521419584237969348590240565183291559333498925591990307828193738350022737188516001311831367179413347962892817943986663034168504559340449967772021135041149555106591101988614041894588579499041062289967381329617026081101670511462129727965792495271585625856324594037251366370844381934951196814952731229011645516648342587383779471928496166977681268316439395302413374840163280875506267411316278506234341107226574534693871415641342088929516675392322228193458357737302595002935682685832613001184730656289199122140534674926753946625012176468613873252486051980225653873514118112790562140723481087304337891031075288761274450918612015355957433437571622435660275555838484838085001641981274882658687543528332896212798405641475053297262030190446547103928882040067679287501026203022478358146047403319124652701565913374271526312236578673401205503438654175415976861018508389659558840635933542270818515044512784048202614248966441377239132081099803844186057956334271689004499474470628761954067710173082730264537309360296184747777212771355584800929695117396800951206984957156102670250039365921439933805035491960609306061180087287678014292210581772847216616006789107848324069181132208783301909612935879413232144276642821257834683326801101099148584676903817426538975987956788561902445186995647903743424694353360932771274185416431020960230979026261918706898067786)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28383014301141933446869816394579288146206735434758899109128354864514866369,394966293548915498866041808950019561639077687248860507500448718042,1047159842570239755058190860501487036992291200247585896009939265260512854956541378844928384301,419649867103310531400002102542657732717638139066925446987449769275,1225142812747953741812305681068499315596620,1350403946864903911887541279135873610489166,3464761280072731798096999308055163600374499260522979339602988637232484,70273907763064634648974369223680747995756626419400674690148278148026881070875618883484186871637679487,284121477454383237738667393,8578357879741506200070176073842890200059706015962724420599660017478990229013976773887000207826321,760353545034959394302416986104142214833806255887949204,461847149182795861154798998,114739208615844654582854605683632911671574524108186,45609975423468798223117617324135091234722075166489818883765643526638804436,32321794436768246930901,30587072144881629869997973985041878,281713808976377404467912152,10142403264408420504685349713518045,2416730997464690779602815688158,575683852228074068622335946851648783840870366826666211120261895712641518896611669714649707310504460688895]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14572999452413596038852406931077356597618042290829252812753476641549921206181074129549993178664510582181807336095831491085789865150268399145970006576236195575618778939460866475702656118133539831550022209570559657385400431439824278975223437713103162449414314789902183062671269366793981576643796477014308608742944033081738941993422033638307629757799237363569564142190602972706575756008367351011325095789273487011148258617156193856977597882280133488468713475817987975449636047957025342292838329255092420697879327069121632414867012059102030506145917523648640799258176938440139734323309791038119793539259948797040785999730414860911899513479308318604079307721912901463497188317407950430535225401782182963117310275238245100886298124529102323365909315997722435771282334434241639433640197898242480573170978560904175377995618331748109725714139901720722952778334681259232093084159743462482457261942367998587310562913651834990535313602355513514491500176494054230052124756667387634445797499282392544334718680839730553505606997708374093140246663355201824024052650458941824905151016279233159911160818279092724665129836075542236734787885764859860753604912524486501319178123782450650709711416313840755938877085192594275366978615745882621090553212983080803625382506616610512952425721646845547799597766544045591536627277427345163115813484038120208021460624930583872612431708157519201830198501092998304990508363221165335041556531182885023762788652207215844763430982626138349941310003013879433748076419070449516252347570027701125445718659004681901821130302005575251513206672028459987228693304206839222552995587289901806177377456986690603511109448946202527321666778617213109280586536170490454678890858157902883249914009829381394491537277806454201334546812957884083165879813592445477034782636865564139567744440366352691328623974736613859258841439765034536214378402483589756767471964906204910653919262056310306471455849279888127862631669923541624269060073663822606558740168926380674810592502160609447744341507805084713926828261117837008110910204664436766431756167642187033378860014795147662317379427765129491622720212460886149271327862116090995436237525712954999195778214491272720359654404093588812264980018763872689111102438636078029920524162819564209758490462903934727018049087968285940194642437665142999276410005879744736932270360898004909464942846654186789189985618275467041226648048914183429227066049681328228660358362471640959167698515373599206418057250252648155094145639261365187064466644715120336523954045620908108726373887122955824223879417360800027147060419178797459911213576830105349028402168366876352791467325570728914128617293925003823823379462727371623554370665640077565576687555485076148871204415923391817831573007663423616662499191949163836766094440441618497227577512452863323637241314951335269533090625166791562141119037856372)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [422944491828480683906839709198244049022687020610596460088206827223,1128483882054815427291976250097356114758292156196822764,10036424359234089610926498144605149612190080759,137753666422673856860522377429902136530600011210515,19797899940475415222563374520639252,1225160094415779826884457197068861739441942,295005056854228226041061143,696982698705854903083654755735878830333720,3070244840157428127491186433817,35420847241015636303642,4316031303732320324158857435616023886352878099536690028319,150907894869622587603185731867889738111368883314466,13871934742031161713619331778801004199894818602,305893359197109194732150572,251480184924657265232092973,1383031172137599661986318966078362141105973,139584736134649415615173383126067796778044565528377,3109858921414632362679431143242,6228780303331697749473353543907095777098214466321833566069,1125519228882940501402616968082970545801237996063989627,37340497948865331535740,80427868161520897701195385231209963394,9456506946857326146313468636504943872605200259,41524316847220711495532387676102666866988159052968605898080605285934571399,11240566562739775997636326098316812793083633545,3464761277058913738619222517907207523770222977309498463865853669285885,45610137118971311078167493790747320531205169595150195632188822584175370239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 741207476783016133148941775020124235874672076904924643367058281969678764391036930619100334020393847689882567920796078841691830322910007906693041657855485251628947470262682966058377448891124527795048410402075450876393938163783697794060500290975396865364686883936644390846734122194479418132349574712699098438127195032920795372720659524266568021341787690094045586936015673509937772214605777922763842892202311521125254561183745098206009136758717965467126438168038436016801529191572770091277591545684979040222416977518922688209645648468666072045086023629542748243443203395251235746189325151791857425068848279697356501016155083795598094260881295416198392039200095228097651780605724517113269686070842876666845662918078823874179841383764917731997843551760164259405047175197680584820377519119155619677088077648523505963185786929594120395422150461563640118787622419189536693512439271528329710366867034834972091127810575867563336614456270519432679135062764079937856838305581677291024031940861265214616935495011908963668934178340191401866256658073735996995230857276463647594879081021712672217147887913987518201023284561997584768089304991889812114165510075460858642899809666161467030253201542381446418680673033163983723025040421533170098951056195284384512218376455851075560510179842475134358360217899928321823492196224398840346281231209038780298928313539112274785358731544108769850931460590860490382018426556824985786901346065394482925073926429519718857653216303336278435677071395471263279346175333647190668121631563921159304348034135466622014580978917154498677980236793688578274661740293581595593243617604907499872527747418289318129535236562412512097415253234384656473610801953919874604477776729028730675022225660426012693779384143516331084805596745878987666784022497066635000350050291133531092060319655679639280405998706418328424042792617237942526770622549626766850835168255487404543112350551198584065610510123864628865513447449438163815641141601097511943046707362560300950550781957519941835846103817325855479039843006553716103627464189714962793491277877822969254334325565917005842398715148695772347799532007607756290757060659182252772668366206683569961587259320994205124076541013440607730468379304963504273598884385417989489438019470085815404870853019429306311800560370078653452234127016040422259118799411828901776914319514446460739344235919774251483423467180630588480185286657368645110949246290346050504170541913919381389760825141054494494330934599032580486235443625141723971026460602325655997409924535251637403162180572918954881867799244882401534550074382857562016367925980966510178686212565726794083659989806718171557439574775838082552301072529288360384203583004777072292819173965652243818978148757834568713053629703230142224732027552247621271161178439164111632674300362425952373396105168882253795216178195010037764867184417755060393342182557100052837950076003289821)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1047159842448822967386596629051660806008954730617982753895942983520511249140397877563906334739,139579116047406249979484643546706714410000672137236,10259567954076958505603397218032326321330069652,3464761277058913738619222428687893176035525364920383392115682771214563,82219369643528746965374291883344828675942402367774,1904772657233157530377846902564400464565511726386004932849662683312740242236907829,478962957901670937805709749820467560016838953662619962,35356928440175168095509360116460720033882840229156278930547008,127827129205178584996487100368431809291586314971001857430164691270532542815124593174127013,272038565226472660842095014,127827129205178581683514052528915554669886611869860219305895649947272086096660715035959754,5082344906221761651302533839813656927463143292120539569521256496931280,249914336579042632531460572692985717201,127827129108833232825168678365497234840729999867066803137016930005191336727510010433380845,173989768223451354052761305439619095382798580964014367229441361963166741120195537493979928849933142552843823319620069304839315967]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 656342362325997201381299002333231623293757388494284505279915224345811304079091592842377487261668810800600147798166725531604886648662472640683450073726794474716062999553255036329156889164465025820103355700523535151204589342893886411747456670525254440738887558971495694056762947892310492676479192084961191161260930491740292699602098685079163110943159415324770108311367155900183262760507666464688392541215693969392793945092800081977812639675091056661250335581376084046286329777475018160683843558217914327454166221689671697949647783783620507436399241126552521486869304299879838889848348556915994346799068345801226869477828568740942048131805645627157021743081804657258315597180605286246420177594096876278022948881634439571627776397583583988971000057311516992997898192781360893471708781817879637664147034113647237958707634290900775471420679337045929207287450492611133937748093010811708716008985664547137075282477330623125502789526480775752515809744167759557560086987052534702401940052674650109383375534614019599848570665292884521337486320327060291556563066137312052843832201008535730029240434543937997901505870215891943590145033087854829450823199978213414024815167441704300434330384079225953618854384288017761121313938632182612596945780756454927336904759921362163182277317150778932545762975168967145754479741104874974670999228166876178592588807092575086123997652401463068966747558140775682007369908627656517990433456669723259508110889459241616072736451135083903500558977010433497147687550421222269676475423377223285003301983532299713222247630564971879452913850440283619968355699744550408569443856006379433921477020687894257890795356603730962734655316728697873517093733331396617633242663335240423581233850231484379044580768540816029461134361541938070070751080876881362354588860225797274068308695877652279138095694551362459746046344257219721296958678753334275352743020598546664301646663625099527418287265748611412744346520278052285739433452177919206903068607137927859574844791859314317224644976443610999800318146175371277996961314719139673066105152133975866694672825779212549269604932828547122118115803313350142369336532257566140287716611884879944117833336573398450383841058948430533184833783034724010701784053781999316570889681267667492037904522643077141814251051949935593033302072746574252953618530293961610494818431929581147350555835172506228187781427296695390202631528722928201548133163370560095514523081720492211785421724798649359054641074699778038927352307528650839685347693619932379478923257600428497399280599715398231161109728462613470854269061983427419953323195866090636880998820506164808716890869635698792920652851446447703140270149596042115839745876199039689353543594565364076877102192427943686168842210998600314019524742900132702434176407505874663940967173316002752176437251687999364373683263828289806696)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904772655797149385299795523593044131510396747488117511487824892410743125571281561,3222075678708642552776560762716995213522846308330040978934280139711201,15603897596292125174183632008310119592619065478473538385036620623171726978977966596845,3464761277059624846482103376689671875576742891109100904822541717873445,10304702164991035156725125017772847,3464761277059624846482103376689671875576742891109100850779346189427552,1225149457914317579458801043042620798804833,575683852228135196115174980608641441579990303316570245358813788451714737887152987463266996018536533205906,2592649583129521763044038866532396127848554550072074987047433082150137080780976653461142678478378671299953634679798375416,229802868382868828628672098085755704484088603518860398813251497676768122119167]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 261035657163008015507520243375057485679328909968231549103678188033754702032364439293006389456799614640720766824046353091463602009213347328154350464641868607506749187093507844332095682463875348418592031873559534282430132108110130737011159420408735181419392417551329651024127180285228287500198530193542694327067544120717766967453454826136672731649523046637041054624005399551885845890916073179047663732580814305690947582874106844763855887962434894805611438428099507111846661775811089508298921575023723174334481926563046368364245384694739370580768555418909748967191776903343938932278343528937519473614881710222169554509923740183852935066131299093327032023936323097847918992134913782413712352015668727003664064762913741460023849559530224243947673778145111278870035460385239083182949537382767508932193692166287019252365848696551683486719962663049601179808042204592637343142712960351680508108559648396258784713557780252294108095823069285810867244491872721602805481133270176796978455341762139538619926774405841609564905203282763689351394997829121166337644388035910210400728351204478012432002333254397264169019727238362163352476145730151389611832179613528516526443354946555241975119218023941932131554154508014512917826883889121994931660461733592816478633991607576035784804767746142912728146953272858030494242494312712910238215363532074550478472557972816444919789158758123929436572205081065333518115462402654424042297879960226133824111455093278180552103776472110395243187796103444746899196950623952964768232304295161290442488910457133580690332124495104499976726632016423681010577417492850392313462415875000105962451905698019784965343254967442072017068879357070272469005349411479361055329677322819329932437747389715763539170363506192161051130165842973073378075931313746945519757135844599566354058244552331479106499883581089178149414856989087388445274065487321782288592935398772479902143111927387922815631130546091536364152272900415815689059475344322059000850282083283618654966907890253429053304161153669958116416484980617888534272715015456772597290345291034726460416146109463692433902317992159346101996517691300133040545688443495582766216356527197187649754924734716337343097953749004968729776072597532427832429082723776090634640013620232579642799499000069813743761554977853223331979924760858148994700923581998599109884660791384869783463517970974464097675928986710077402857263717029907791458982146504784861618864760182177470516809919729129501274536978585824588378821551158559253644452662451746262934172048011615779223628850140065254252649648477939172219443088581976191291407848412251269860181518999337580507036181879611464056173255650308033158867143615839407877383885770685379226370141764787707462215767731547006199688445099820310688494134386983584302553061150161327740255123102265480218264)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2505874764828293120124231492883,51628966287656333127904272505895978942233822572374186070386102,10385851542738602978499239236576721,430393531643407235837732307,305894244640800547561448917,19797890041790804217986280237180376,156867889997223168094144632985731605978,374785747035486605189785052,10385851610443466391306522017342944,461828554846755158048351714,1328615239042711351136616988286623524201957,168165922333026845865805284415063860711,2525695107773648283055474550248,3783299521305050719057461847530,37340209683300512245228,3763488852275622205095306241517,2030464684493664487332731299311,379621450331966117467989488,295005647258153567937766897,160191284663678515975019082395018634739,2387033729982698209564119115252,2505877187107096842091067483638,275666374730057602871633399,16771401888260292465008200579203912894803912189,682521274089744609681354678340092832557003278161815038,2047307549526969186451146535272308851123711]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 643452407858483673328637562119825324675749720039721845893210013371405137805104188025505038585254646768095404049852075282303713018237669416401714005541405242786449199229831731111870557786148553836924217510128805860590031418303528285010699769812786027281869301595811075945534863323458602154220339647023787660937908634546911310651908868083304419045185391127815083426655785372316046467854614585096601965800199407168551203587468489096186205516604821376768570647037400345293400623691409614933468066963551312326676167423696435821091288078581981410162692441612768153486376325728279298811872043634627670579169428663012882049282185355640346002007490731066216827871805531836833764334332507447820973095957877063386725086636448784690900053780123832220877115323712216628701675093613073659805959231717720930539955346614472012808717255104567174214436046372444786640990443903340744489839266617508529375790422440194514223901414564466982403603319314978971246443473492946708694682816804034157080890144911282709501661781088651375223998143744166499300649633917767085449754988287875946500654316545359513755952472856022282554711035730900656379721817102398574796040614235357647285297784642656970896044405789810179635159634172783610750100559241799445738880615782955608495144302987813143367574466236692306864680457821784579605282305151998974157015704121318406204222989591496891237967747607143520604796235382880922411426344707882203641515578812474490095234983952666883648923535812993776179963316695279712416492420991384457267546033840154988318765296716866335315418787997686374618962511626528678633192052674315428860683250021934221242377470150254228893708073970542532076433860594113203846196826684167342578902159006039837655925857616573201480665063609532654496867099846038876310095101451535944623278903135651902123316996907583547169460907916479709807275948676449082402254478091486280318252178674569621297536254225803732016067326216950368096054845315104995414160604033258532353772375117179894702900354498312958786408201974743866169520976156604123576593024242618075840500896325832837776065632306578072879379708775863956728077226289307492222697082582385001622286389554142193287914559784860573864178697221175622744664162953639676758290560122929677530797802392523954627129771792818335806802523391860828975466064539174016158367870172829729457262049908294123617043166547691273941693454630828543899893684780529303356231971407111652866431209238053534085648939416303130879207195682121665572564912697165206901085382666161558473068190286174935015794822088264863555281147400086030371234362372048430772617634684815712909553884268417826280281047997972527299154051165761089506777059860913927049106092269740808013521809599651009130745181966279228886623406204044079029653781288204692387123081254233986289940219726250861490808221901446786481787583318144288930716547272741148618496872756523551202601735337843039551509572390881)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37487819466750415644176,25680461966938727556626,81853548034146537164906132677528591316206136337942,2515714207646557479394593351192,696978715321966171322933243960776800904729,22433835009961551177243,37486918810581583504926,23319422911065019688480,35420883269812655269410,290175846847588086878774819,290175847388020042164217381,307094019776269566512965160,1230603282409353191006350967718170017539625,4232920628522029533862181771214393995498980566285186048690255703516724,2941500285440398139889424541237,116070898748993955215156791,150905753736704127701821282953430936052896224912958,291385954105731089848116801,2416686261453242200228716783170,1372180684819442497272825114518492808095299,2971186667866800910915966477894,85080734143406172115689785660422923849,25962752060549764262578407898850890,696982703330798950301011905231397888140876,305885831898583260891948622,3080149578991026780494838081108,30587141486457203185341765692728919,74445774203719413442108641271005521496,276871759909884336914474585,25962752021863695240961919449343578,2416716485631804297076852041307,2030447760270347919835995940447,1377589313128593596983634842638600050189921,85080409535702689889409533987412518498,3842681952546502449131768653411,3723878398533368230394339829348,3763492480380958365525756192357,4278471909355921905637562000999,1257898213499792219662293149289,84415795191143498737903122121601787498,7133802972878186091,85075865770817532749033080858889463405,2525699946428766116524559083119,2347411190672011249870581933680,305892768649057669907097201,2545496106724847510302084966002,170826163384637491978709303207789995641,85080896392761338715454327031082395259,30507002271402862945360364774401660,25962752060549764298607201159259773,760344775311653084103273238028807423292881545007736446,168167626213910435128985185269029414527,168167626213910435128985185269029709519,14686178061553964918808936002234082,24015403058946036005546128728762107,28383405307592000392312127929149332517301071966803586102089350992377030460,253902021709162212166838098,2060155902623273661480957257556,232516856279793667414688207528330714846710189318967873368349185067046088353653,218841106616764735526152055,232516856279793667414688207527965116424475643094700332895001041364730896066455,3070244840157428127488770418584,1350402613336522240233946066489203585820580,2592649583129521805604657895888906028141023086890605428038660145715655543533351634031194955565836247874094876792800028671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3370921222106827097728159623373078299990095111323077647781663150371841208194256861443530679961349590917092740625302889660849589397083653694458662350756889338966364015542146509115566810688403639479763919155422762745406666150683859700133851262285229388769036437073219069895748937011220102142183383164555165273507942279712124878926809931857670312716816290325940532719903709128536243689247421629585877559964885623399105425020988019170572485521875422249441870267627593794360352532151630556431241841337392358805928579596689643064045091348982494223482163234038632036511122557156904841251896273830957055865026806788857811604417082609634318065365349067225732392326639095272022297033664853121832629228453395235713850669034123868949446495099677304096801233043776887714980166820728375136258814269300527594317832113322210541151759725267216165699366145544124338677892078836454034462495959035483732499607552744351317690359671735695354249046480642694647907580999382307547343804641698078539821567467176114082466631609309238285796898068941546156725309538279096977591625105781270458499213878835032607550991138907270649563753236977756093511351126164088868182161623461135982079027529404641930472382323370464687339565858610465348921972382490336824043773939373184571249719237159799302953181990629931671412242867971172783853497579960679361369492579722126355067734272683310518265727368072973358093081367014706960412502565837031261371638072307556516648448940605433300480427543091829374585954056364371350459819736861477191416016057638625142695219683112928435313698375385915941544018893557196307557607351249341870240352371150841915858257811351883251412280287890104669581849815411798975721426924107789051183703085493559249294818103248471285055967308877850052604987410354635983911817071707247564631261431447340365117048757329089390747897038582684085089845204481631726535270510308279280093171720679070985677301329312592222568480473396767591479778446178393865249514668116788593742191097229182590272554158577777809962207181179451356863637950033775327455872901261221309169841952695510113301310832621651445326712453359553780157083869438770317061722954082951561904219568993140595416324335268334396853846284358304018681237296565547967113839898704139721886117264250279077216906018335199799094499558377736238468261376987473073314669371830263419651671689397818626830832346688071020316785657395966853976216404393830337681944826659427408226501267802807944636255488940220212475818161667306041067284448868920027071573289214402361302126007279448530807310605328288671649256679553235423523107022361518032881904704216036618575993875992712021186709983416534171743101334412152754965272037998748684036933694709508706264809245613799647309569620983622226987809141801168452559357091871009581581569905707560666844883855775462611892651919072627319332286187805351521796181254121717820381096513415898763795583020836664648729143626286164217343576532925942067264152498191870603145219077850844594968787337921163525779158454034122192986488871378815818262918201653289487917684728)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1377607923699807780424134752058422789548050,83315585216033277548993429352652483041401502705683,256319134397628254940506150,516719769405069993941230612841532339605111584609154451391260633132,275668145617477685215930413,33059844266730003114030,29856974723799454220641849069545522,3723878398533872686337485449268,3070237586159788581946303752245,3476289180570295207458482759734,3644650234838854613822638237752,849415240650838179300410996046792847665209,7601540085918316944759636296580810372331460348137475090492,3109815400085126236027799545917,4558194811560863807,45749042318667342391362,24015403058946036131662312263231555,34683914569881133918276,3783299521305122741461758978118,85080896402679366139698865363563620423,4090308651047897078217332992072,605577015524956008267683127116318517067275131454998381512012015691,473917517606792294112372812,191033303629931729860307022,2218579583702166693220635781199,3723878398533530359980925167698,3525783811222792113366019254358,1109328481019049873395005073495,30505942506474107692912768907487320,28042221911050895468634,85080409565427757056632295203404032091,3783299521305104727055732287581,1257893376614985299336512186468,159522126811782509021706549908273506407,422945496728848404380703003788311599961054577535809207368036526408,849412585440368900802466848523251121006921,849412584791272351811988817320238276290890,75730780806786180920514704866599682069438712954846198943131979,3892272080959114297225393613132,3852657999701982128428621637965,3971500243473378634818937563470,4011114324730510803615709538639,466979008735815257174868741141714768556845887729641808,4040824896299801541337764735313,3921982652528405034947448809810,3971500254099820245943413778771,4011114335356952414740185753940,3852658010328423739553097853269,3892272091585555908349869828438,4050728405987642972412481513815,3931886162216246466022165588312,849415244220879029128342661379044401097049,849401950967306072486038748647070502103386,103688871290144790111308341024348055899,849415245194553544443146553105021904562524,3921982655036946051787224131933,6958387894610103106052276052816319484069554526,6958513139126598181903083223097701277492259167,2387033736918908172859996252512,268409573870058940658461026,388084079742191779422972267,10170087260329641568056445954980614076327930225,20528136033821027149039471975147906,1904777181466138481142639194521452706291152952425789880634531578221911160686258588,1904778086644069723461125796072085216024249874224622864132025443278838002692794798,28383391819389737861514765997382690351936998505243486134882840669502450152,164844069010805937528557847453176015337,957872930213285984182020000683529412613507261544671724,11463960655257158608522661871756527928848820723,2773165830933891100104580147700,1875123549787708907969960297876795562317022622888315817486524258640153963563723261,1399401283901253843427406785403492768066047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 14997799128323723201445349040208501753604761585851525476383825186665808111790981099363530984943015016635879488660458257044358291329630166154888223960946730386822501319572134559267794647281359707422057733104036359181333856137164501928354901623623326990248712793975730915535220184969047422253281522805082552518732585454064468120722211037457424713559200338181942747177164147923078944998767919446158378888659860639034725029357961486585392978586066735187017848138107252070432505592688597356049012588188388219946859236545510088230734554846730650587679388022176946611029031944637725176618703765534923268443882201468144242291280621741496524853352615886670897200926108714974919685927906561232502083075238803655593597261120076260398588914834941778365986036725730581876753122151214313254450054696507243565096959501315648975925483699110179801989050767286341332812835892025757206275225243505995823124013262407159273734741418318094471009796245616447479982336351316550050041696397200625748718565961722220339516173996822725625714868728922615278540021686956988849923786954624091318859352798172324596132425399081792279667806964210782060417749452092717981090427603224753256448108048474269647164177239194134381448063413868532996862921104505562773886735868144241912015728769695757717030870874685916946962325749692553949907235406924190359065506690876434849523235796919189666560546268760663400118792332688935980335816811323434738364173822470117642024211309195973278969759060637193481854731508585459020325775175585813416025027813509417536421443467250138874150966036566212973380905238806318076373512336243218176384825277119084395569550225443686000268610711404923073833013141389693538231578644323995683716958685456304851600865808145492485048035337118916073543433978192219077088551966695709838480724173065862802451547975514602547137149943968644141927151175610710579463608506617794878305081954247398546904366424002064222096628297109448508729189436752019433159612111831872149345567434993329576125227617977602295748949145302007618657716900618401319790028270567844426453046422153942980441017014061898846516969354107112624563056367010752395752587640235668682638652110510580204623750368972971772827498762085030987854856113735166090139343037583642656718273793720161098960613422690376162950393748563536415500469828786467455839056211471003498679193909883384290407381359484992595112450618896175402497644494379321203944011550667324742003987757573318456749982918950062516049715190918069149987321943815777807193523573482069940484925310975822181975402787083662590535894425648438267887609977878292488540868351065437308199734772371392876132260302867729232221913639168743366241770364696393493539676571624471313510954556746031597692711266673640639251415484777959036950095651894497124537554445777962785010677832332060616851953477026516257569264348894753371572469453445336347226349110816691719623597863739850239202342569346282265223911577268217656807137822268733209552384079634062658903271611898306701083455807992332174652020507038135672787223476842791284893817693495335497257213637961983241543665811425372132068954074289576248)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1350402615040284268275646059953129719442006,1350402613336522240233946066489203585362521,295009779797226828402895477,6958524029490594052434101684971610074817702524,56377825827973983316607,295005647258153567938292353,1198462580961709028253224446597,2047290268589171215959351938148564635232904,10385792183279755500077183667579529,25151386313074542980998493984041898,2208736510122649265711853349804,6958387899927501728364678680454292187407133630,227304768017763045266860997,769333376827213950274568567307707100660437256097377222,1388477019642038119039463061381837851864007,3109849250008075445639590816712,30505942512520507732433790361709513,696978715322273227601225777172449145662410,57004228849584287372452027668345548981063087434701,3179183572322215534766731340752,4232968350966505092727785172468640514655786097271330599617005074754513,2416686261453242209030447606738,188613680256594665448287187,270822407724497255390915540,191033302783254999914654677,84415876746691316183847136778507496408,26861594019615182007258,26861305789239030295515,85080734143412214383964900943617305565,1285058431381535281484831390976496324455390,276870284008211258962717665,31436620943808122170339,302264663042668083249228772,257528946742000473761557477,10142403264402074446423825830947817,215366763592846513857229830172776663365422429638791423435623248299198873992504708855704575]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 37824641722877743247271922596123751147589511607219938647950731598665301015256739635905284140518762776937857727059333850624633996968262467625629725405476742784352198903328442206017581227556645081567890101657003686024427908318135259272611851115699378895521647321731317438208624076011256796858813646459445783451045579392884426519045318853345086989778428564058025641894806167668908729775679414956269046443166646493998712380735309118364708800744016519648638872525659101322479825086579273223763250015047290719442463423372653143718983224015272222842166769217053964968624393529529257738787601681993837806495018656435419148650777196002955208207507292233097946564957992939253435946317466478244025609807568899738624964660539194749625136838212559641707584549593577844588011178034947962870369169213195436206578011588446200170816572795937632291074421020544680771975725874022708083285493425618191312418784285324043448351829454413536118668673070354531074552563406816503745170346466737642827334172100175269916391326374047211161244995039158917910787603715927717182133039744522987558614822457462992454797214371868986433984345479704640011659771900379890270587769287613230991350781926537686650270334536776247629317628148695507289016006110662839936900348568350279308187257499641992349948570765108741195473552406902815434160386024245761460196302798682177726230013225227247223370290059586839098935262099308191332378184274539733129690153382029699488685599363058606636629380650250271579612012806568201481027790706560671106768521572688318620424927403924989571965377883692705291536515728200788289903390840476324900697156539497079341301971892532006749517101519451464168096899109850729839668514862987378592995498443194168501000371785012031004790622244434993655223406344675578047470809436021428439517461299034721582857113717406368639926134055273645947239977329274845487682967530261481545735314310039461406522116379458378443393575437307658644268949021112373273201727343164873445330702207703879182176212691559974832448879214457045826394799192126471204673456366099232900422440540073178912151598653451797096208614566640789288874985126982578376955585469548136796308731587087192947666334913067921186005538287266910838638931247956399091712680135486734292401875721164612523726780136775477084982904810289533006886962663228760478161827050240279695005439566623995492328961722507917490571316557149092512091546823528838724745729942566870764094173216178349091810047116498146688048674539707095532468725208762045831849973595612305436705161318927405155780761593300917430599058440820931557716421621875373249101134385861204052638372873411369192403330362349225820319385030429059056320273253391935527286376527186088986201883244999827109129782443323104897802440309203345085385695239625104952972495315423476853876394468994777375935056544295372533145060260561359281149352892175734912859208171359372998011064921745223806585558593280488350745366704756370056692084362736305257534162140772501598091175567064374140627639392180933729531077896742502897)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6958513147100018797669975799020999585036446792,29856974723800339718382989396683858,11374398296402021657743469043825362634095340633,2297839180797813474023931685978,29856974723800044570495393638952027,4960886911180758387780826252750279321341454078734091549087745460874335,696967412583883564674636817351792330419299,3763492480381408787072150285412,3931886165906009633920026553447,682516887087279823831006481825317631370414530187111533,24096770406034376672897843399371889,17282643431280419404746526927563896,3525793483219698919139366251648,2060145021258005562479679286401,10385851600766894692003453246680196,188614861280560953529609349,307089591692989752648969350,6302364054268767137541577461244683520383170729511295528072,30506011848044368562140501685611657,10304672454430092307594128318246026,30992789678531565876379096182631566,4107749086650346642,210375525024782773476142228,307094609675629017053277334,249913362488490010363574226686024395927,3783299521305122723869572934809,210376115320593132181925026,1312278359033765847422600298639397885881515,10437935793404823669523213220000890004599352503,31338430794094410944875973737767286659651998662396132132269240,466979008825040026677786605558324281185314102087396548,80426732188102589219900705862163672279,2387033736033464457321937743064,10526986316399397589405208557067323868124687581,16530282385046878006496,256315297474860923352919265,1715106215930280768305070483389440180628715,2248670961509706490331322045985120718826738,13871760494860150426920839419245234446411771161,31436512846421143694665,51628966320581042192106263542124143017779237038808035436146045,2476109802076023415819180617087,1792746345404644821843120631168,232516856212374044848304123406439781259874212437785990315212419553587117305242,8578333428344107646743685969868547477395843440991785055790480286358534081268339129191488669232613,46773717442723113807560451152920362980660990225897,2515714210007740720829415960042,696982703249500886758034990827336755195371,422944492098199898003109920271801849388861679504024838934774033902,8578357878746373704278963069516725911629693678919675478340891933068434605594571931069727080590847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 51617644437823001709069308830928230290811439095934862803093125077472571803897450597882082521687921606982759962837926738739926753527370659939700540602493360124468120167672777437781083639312914102827504740984075994844674483624108518868828452336505187258646139995028491641930805268323727202277634130446748106207825255220987960171826729062940363613475524693300581385433825643934668203085998578087052943618478755623259893283188634293282287146034453417746285657894087859894821643943420581375658219164909822678829814512824454041122309491155294391764019319638062834726891413204385728119647342586589869569833517107821004207945135420049703691752698124846983506157441885464940300726886188429937021617240820216897621108331443373668225517439232268100568237166840617569895792251635716722329658714890755768235616358179715475540794287382770927763104649272748535600155134821843379308877639960464277993152612701095599124907091234443426102654652050752276521422770184146940526135379462920504820242805165265742792189514793397542807123639704280652875351900838272086993275259032061610349844190875653689310535427335854054322301113337163913069854130004249330614729559204203301809372566705263751306705653527172458699573306718232584110749965862039423963892818987486672797896086021593014473178222660121719300112967888242824945577603867219271738017586363194580506923935767482946363136609815406340448160315522627305734181712633464117103461980140306337259543675540759607689349233865686126163713200041571222216604683670741450670035655253103518549274186081809395191243082104656993387691338496026069517809600122957092372431548832875000452019694095999887570591261736698357114939042051593119575359865566289613215801414196285894185685455050350435148092827506415346987847867780255945853953041425458897902872921460440047820244624788698028520700074636751020062726972290184388192473006671623930845681649139936462941886688854058125719117157767622199502629022702293419286587072199361105591777295633788038496431762945466743748483318077202606700055371681049599363156780908714724454330898440604858191867121109000304149736869324247149735060494900104982000577926657753247469141724727984679281568914357614625510048728295914795729415322199476001282547562637316863226670145080393364869445239322450207612610395438680201715245184916381832045976734986444973638846645895996955924441016538055612495232751673599267773504860485342696255956439603134073800707429519287472219147115980577952840179755606343967193529197372671830467044071767120937824500658067674699183022501531546994333745025324213475569311946436243126994842520840436063694670877000969389193533930860333802680454957895386313388020575451599017119432353256930515852221941871616223894752512825831194390120671579034571514464317271531222892425279588790683011507444246298282996626508260654933452455572518952776202863428941336795322747962262679076026311318215682117719160978188602173531631071507886491009558915769448248049898958598443170580773081475111305328843064681001543345000178369346265424610079871574957814788565072184397231363352609)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302364052805302980187359877680736699776838030161546718923,769333376827045170220575781829829266855151099064495820,769333376827241172863922242384784170629031797554294477,769333376827175838649473422199799202704404898057694926,769333376827208505756697832292291686666718347805994703,27747164064665387052753,34831578539479455084242,151133585719689195734478547,308307963849053923833491156,247857392611126455057886933,153551437575069246501990102,291385805793076000358280919,2169098254481609867387779133144,160191284693422927431077164956466949849,2931588309728621241824291499739,1257893373811242338514801831644,162184477422205975480544065952685108957,3070237586602492414321707232990,3723869934872273547237672103647,3070237587045214272090736471776,1238086335986581353322952044257,3723877190198438989235613904610,10385802025136883935279261779668707,10304672454427731124352693495115492,9817855003816565987181850761932517,849396633568376725564307410851741938364134,10142413171556249846133802480873191,8276074915343749669611879468183272,849427874401857763387448199624133571718889,1388476354541212878492315104092577715859178,9817716331555491848114816317959915,85080734083956028926590880087207620333,84416120105873029470470410794578521838,85080895838114635157125884663571361519,1372160081785507831076795105509058462756592,84415795567515961472821514555293183729,85080896392761338567880387636350824178,10170359523441481011677625200416631336666672883,927922373769325798920854030200395931908882486769430260,33797804233626825142006,422945496728794527584612078998607112095436819564203783812614598392,11240882385322113926363819748690379780670664442,10385623761771374396451268792037118,1219712913545100159365578365446357834018560,92815345858684146030341479871382571650447173496579,295005499630151183516184325,290169057346855454622658316,30507259813713887847962152520691592,168831428380554894778233581111838912393,155536227834934048204796763342107455375,2268149173217337386396398956432,5567485711191672330030443218257146502422290194082317959706207318847385,1023686345798863789622151651039031749128094,290165219415158657712533407,1257825871763028268083420936312711474458533,303466651949645713753878438,3525783811222792113367361433511,82961315465910088550997001943995430036201525187610367925039019,76734430544409790058003468433990717315016251138179983305027555,51629113476070829378069524637048959923088856033142904334462970,220047521877527757765619707,2047287607698993388079977440638156289028093,14006076793934094926686023968927440007936585727]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 284306110323394369220951918241115572700513487872652326571687077081825807459239864223601547372316071914057218653786969397689019722871866775664605828791614715101772797074596030288818047356370790273063433427514925417043399369155741324288431259694247158302007495622559354092175313240445223373175666056813824428659847140221152783977069985941374153842811660221099620615681419799708194167008263773065610527584873987838644850118133331865816231424964897448179562357137567155287939282954177686839418845080436915124440757918850309827581038364315262114386922959609624152614016155006910996230343980385139843622530571424140665178605234910028729772520209121522057013946092287074490703157044131520766391691987645930100781646135084400745807851288088591654640990477683643012633129086033977918403172403080228837403603483495060042238995448648442742541860525813719029303078449860039057925677953394156768923796571814700972622461013940881789435467574217532409234580371688614364671397782286162780305150603024477767420315834026778543602119846956633072939296199502290906309088141221987284195417958828112918117979264699263029390513287920026424920305391829653762307819731081018776132446669567695242785012771598681791170005435076805868261577124798958535200536130190553756804320993811436412807695028442338128360717562548545772580319497590368071395452831779954097588345474889145887045600843147628916199932286136560640810800969398791989400364248204721726012012510100245309727527767727024342118567514874652946936665605897902144622437576978961397731691066510115617443878540833431184852791877377309706503155904409955916186689493049391851090894864289276715298620643090743090137490945263524831797950512338008048269965489483984912182272792579178942477441669855241145822703610928967297180563669178234209820721027655581986415354690186517432716045924847376676284931756554099502276836953302888387031078287706582693079442172608353553219498126555696295367933118259196707664043424305932434836916485436479966318230942397021004217168729585996763331935003997239520484952588571677720739346786932276845270298110485029046768166353763938983269724594173469683218011911799595453698409308530824347138292340480516036198144476473286296334989586815160397962497586882118069239603318403319915677676653123499004134940555863223034968638430347334939753253476641737815352165565254365939628824481425256149898280921636926717010329286395418442903991542127488793262468152165137424491536433290044622418092691217703427604449498507929347249062774071114045950251208816150016862833083846744070107799708974135264945833504290615860866324347047741841782830222842783737549388552595638034646325799125392028624579150605925719572812172149298740100704334881368051685546258084779871098227082796412003496660184731407048509322654420817386014177723606572473931598116637163946007790678984812695480548558724704813733303135881214922509250008168569589996529609175137224744070908629774023203755214692097217414640453200279522191655548429043528780334894983592711877175229620174641229663234312172713493723716343136460000284386244718119927257075872663278311706519560952)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2525669720921750189604904677493,2476177510334555939558418133110,286548627387671304760995964,29856974740725743986942751649837181,155536227834967902260212982032114790528,696982703330828668123036808334367241253068,16876708002055585573992883529363734,295011108070930515604156763,85080409535711157093089782210996253022,3179184782133839194698481938783,3109852884902137712962876289376,62271963551311838972215104402810247482402209354754741644767586,291384920349360462299771235,80427868191265308566957683848541909428,85080895838114635157125884663303549366,31338430794092949175520789490248019203425171728742203116433883,93912542413597389298582393622614846526543872537078,3723878398533872721526152507896,286547594045645034651267577,276871759909884330202280442,220045751566575029627957755,336095397918854265183121917,126291913823762467229807377525582410239]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1608146874371043932683953231738247188138101461553527139862691539211484734417987680978155733184457514575144479395470205159388295720493664758965966339878252129551084145948664616889093032507730934888152298340402472467431864387782780448859670429109769893180946470261337942065584080129386418389745815098172670983423078802584082853542892809640044025566162715537674968778726941890115379714787217165370438040527741295170762745425684636260805053083692915345892356657268764730198810304647256383753077542038379484301832819316830083931728098761382003696619986330180738455680697611881496263915037198710626588055738421196166692512008316056614700840523989589433786926559012480338014538833460617459724821526630545482577597753399556021278330032610056625960625114060653754991287562406317350055276126764739666528073170744533084448874812827573600236131894879787996148111060069912170109933250568978214704454296185500682207905034976212997619670533222931700365124446893357214223833594474798741856250578228138279339043529232966338795153781046795731055910289603818429430204916516411892448326957755676204143379664327449594683267531398160913908605245067350922727309992667023985800527430299698818077810915636870428150940923175916994114070101630993879107880629978792100245207248517846971654712401096256390983153935957506717267472894615528054610422366293974199998028450964172255655758424484298324708326593302812890111086636579889921864386244278090894820122475890329440725053641052704825751418405161759201569364925640924846492504576238104638034406289401104357288053145837928651775664742494103425405605788986469974801838535478434427290815127763094572149707821694551957280843012685844186422216227835342012934209439644707034701903607568038546945040970551661554407737630881645469256330870253624729311956790048178889693944959507875276251944314070989483886465123489628409420492944298941251557927486454792712474537592787225512524154819757184047053929772809235672457536570394645326160635777859119779910897046376825815703416406621978890587497383209750549782048017752052577484821815635762614996436177922490754043587094302601800797324979311842207606992549441303649238507867964127223088857358778230825452160467962518068564093341670936966938862469680217630067692413926298407373279978315473870752784557812800429885757264322293522029396509831892131116163029297080170999835577729356284483964021851442848962286815357865513105169429957044934645937253221129256587292557239697389932650900660109118486548161272107887592145283515659349329248711172460332696669326545283377980975205640977720853105798051385415410174159241242729186211289730210877704694635305920468266544719010868491190759824559102270236220807035026267512428471530913984245098313732754853350632146662707316790907344712651418305172210361291457461111612289983949582410983388151374799539528803630140263852057568612742824796881652236773812857953710836461759390970965895653067395845005)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15416493386689754300513593473184256,24339485793635942417332289520448001,220047521877527757765620226,85507703845819584163150212223950884781251936268805,270826244305052601908146694,2228543553112470649139099873800,305894243776030252389773834,20527650699663326245305792701805067,29856974723800339592255804840260108,3783299521305122776650426036750,33507798548936882687172607150043669,85080409535713575534448358878604603937,1154341478521897761958903074373527151718946,20690494353107233696643382552441382,36561739642527000414875327246743015048835580230291656654336552,46773717306586240691852218624334817233959721513514,305893801810840989211931179,290175256083420963406754349,20690563612460502578270565059932718,85080409535702692103018822832827576881,37339579102378276303411,45609193476405319260456035088204386662788394784801104170763538912263287371,2386991415808124235677608489551,14006555826428095419675884380261923514299494992,618741051983561578488737469633438086093327823807750568452659819090,75529913572212106749075344370489631657590973939841945779253844,679629943913300622410417076907478877280578800422419187191490818651,3723878398533872699523302994524,42187652762831105369550588616100440491771345455290925169309658225100730981,2476171464524974373866021663334,10385851610442729025953329240060520,302259497341767516307960428,275668147256834132020081261,270830672082138219718521454,30586903716127367748288533996122735,22828656963362221966722571749879865459252801943689002897731741766881967201357316436600,1556482498277391233231443897252540131989101936955892867757187186006911888606079295684037784185,51629064367367294745976597764439706220606738767827087897015085,422945496164743377075947658534445149667616406241586420668873716659,1350402616338358482909352967107745107063737,8578361955305671411881423857817876171934519342085146954383030079010997395756853277939604116091903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 386485134975349527355203819494621546590624050978613347194981636864257245255183332249185628847053410465115184199414207832732961752139509947003855734910963066262925183899605874690530166314814334020306126907115846959239737699971550545574134714929131791570917344804784626230672444980234732102729199214860141537053597959158440220297492269613233698797172482108119917514468939060976596169001060033655480657589014581097934968770249308494024623358476025250128947651187478855633881615861044336155265052109849088938319225045595460969219992364036335961412370513809976426474788783787801673296058122772105003771977342619475264595537227435854346322998210200081810664559049250111781017811577077564422734395566222060034225525484902807048927546577697170792594076264771633412075473813945094324379260168648176590986225396314552937244567081742378222467905229121340718218172202908079098672016950027201688601009826641890394839275257003153430780159310048787451171925689713295735120489275529008936872644967258598096695286957766642248568593542739997654252338349183743380739260137798899661237959146171741247820394226133203849257895392814885016427114525842420490710669067182707603974561837424449280110611369047117662791702428789216487248165850189271306940317448049616219153786497588136720278200348106405562464918710957756930942735932945137162336354618911422826398516286509665262548838377027115533569618462699738511939051521266648830250524020255402616696045206219546756695920445775739082531942743124151081660118715015124560441709000908692022142806976856035190476960529433274318371337447107682074517069318707680421125390389761641801678211606298953269614880323788707340948210358970908850983101963830623746102088553560430862228050796685613840009002563913967825543355102428775001550159660130072650387230981066953377902801360872515680736477431471393460714978624179392615363336047814611703044252304536651135430588025322802496591614146931232414622956121134747915103906494795695302856075116398348591852179152161045481033235648491829103977669423553521202178961364257015934674314001823757693199048590855455959094827861104904872012644382592062297372679981468506268831833083762572889867919843672426622331523237488617981861342786019948660418623885884106708898120783210581351836716064924013491878515077019632304986891942370905076396495811645536820760732105121745950225960020352442668263942596291381726973338285324698570023488808019471181771379035016346466772861544102534305554969487309979899911992317619221897104769541748996470087471081536295025196636861673735736615650806124781609197518375042695203124984031485078450540182497781115078709806603927692521448253137356352621450288739264671604215836423309916071620675759885426941755125237995824989244649552903571022817718489303450526612985849865038709619936596741501563721276917997409754276898825064071262026763150466992803426808273767027747612648606721387936070848845658792895888669146335572368927336496104943582954122839241068227298045302491140229193693)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20528274684314352480884928457847837,3464769509202431889544699678064748011400903711647906487041989968540813,18499102658832936652349835133727886,156867484299465131733755488860633969808,25475944480814817207829395441792146,18499736590530773621099648954545302,191033303774046917936166039,379619974628471217819825304,24014927625896258540359340074906777,2476164204180808097878546822298,355440572648317116497343644,19797969280834093634738913020621981,3723869934872039289680519541918,24096701071720770134685415650768031,3525789855851890149130914542753,29856974723799454148540266781783203,197400175209253154515704488907918062761,1238086335986581322532868076715,1361291648915733000280632564531540670690477,9318039867473340079527091482064559441914732195113734124725,742390227696934087289750478846987114725687690005460168,696982703249649497591336151901919766656201,3723878399419406447471489758416,696978713942564244240671073714558177653969,15254224195458713541794656292779218,85080896402675740247755807804422829268,10304702164989264791711600574510296,5709671415984737790900041144030294450558186721,31584104822205691114735,46408252830416905764208795625849718115499338052865,3825492040294727893071331600069589527276501608139709429023,287759176754980183470486816,17039457217298220089941770164178667458045916449,46773717442720456406283881599269435939670615864627,16772011610451488073078474793501454906436498741,10304702164988673973479291074098489,3070159005391055660314035696954,3723869934872201469844639757627,2047298245255517245697725011632884347090237,379621450331966111025313089,85080409565408413800796561580231374148,769333376827175838649473422179242297673763067393881414,25962682755250377431154673724077383,46773449806549502104435078530350984275945426695496,93912542413597389298443740706271327898732952696137,2525623775984481977979913516362,25962722369331634563323470496052555,769333376827213950274568567287150195629795425433564492,6302379022966574160625949658444239406235676975436638598478,2941491830782053207821417985359,286549217377104904187688272,276870726549887625942938961,228514579497248373164881234,218840516320954349440087379,218839925862963826614220116,19148456740462296870959048230319445,19148456740462296726808675782374742,304677644146914148392285527,30107896884559181428056,15254115247062964247501100112819545,290170534095339431124186458,275659882268902548737275227,290170534095326230542202204,290170534095339424681735517,19148337890964084968898972359734622,291377245927299041492612447,214004812880342056900113760,218839925989115193715471713,276868955662456549825983842,291386101679529702525384035,286540657367278762576459108,291386101247184138297816421,291386101787616093582275942,20689919883639188628719061265429863,305886127208576210755794280,226094956790444053603693929,226094366350518506822186346,769333376827241172863922242364227265598389966890481003,247852817170000828301194604,188613828623330326076077421,166172485690399667443894345171471873392,475130869257704381985469813,494473682371538448780768630,479966572536162898684294519,2169098254481609845396737537400,166172485670591416561054809473175434617,35421856179289668892026,156864076537753578110005566054090028412,11240882405261345159559185922134799107276813693,19067327115347054652525311435879807,160191121948836123903521067915704939904,116985045916353089963943431456661845377,849427873428539817126841213757043612988802,224883225155995071631209859,2268132247812780589637029475716,11240882385320815505482450760531303770826257797,224883225155995071631209862,1372160081785507831076795105491464125592967,18580549281233080221685624165250440,16633428052134689979121675300386185,160191284663678515975019053803954943370,422945496728794527584612078998607112095416262659173141981950784907,103688383868510519934132201665868215692,18580450235147833857084915903772045,19554570412497949287559853805286798,103689926074445527757256860305680381327,154205377038411748858817700849389548944,605577015524994920383401642181430581218439218595470159800750192017,479966572986573441640576402,19797483953931865911878680916669843,849419233608866120591247669947076937921940,19554510991376063571292260137842069,35418919665189675906454,20446927153929782092425736781870487,15416493386690197022331776322155928,64482214517932279355564803825741483380248779837905417873962393,3825492038101717102852523119567295392604433703297813984666,20122418465115489703475776383104411,1904777181465477881810330531609729630503747702947009411716036700542076758243816923,275668146175924032565720541,1399409925262618514887761053476207931864542,696969406425897053925368457537443566368224,305893801918962566251754978,3109777922941762106782305301987,20528215254728510756178784722499047,57004273527321198223216054858504713279888725784042,12657233855728945638843095019828715,103688059607461686534560660108513261036,1128476572137865139849703086395584768540730931381417453,103688384304304099831715761307719185902,473921944663196409300661743,479966573761269555174192624,470295167204352521776543217,489637980318186588571842034,484802277039728071873017332,493264757849096867300652533,478757648013721317204178422,484802277111794463077709303,489637980390252979776534008,470295167276418912981235193,475130870554877429680059898,12657273474646496345280767196280315,103686761533247053860815310798899525116,12657273489155673152846862868166141,478757648319935300976391678,103685625549932478767639177399416010239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1179283142386348813521385797546941694222270009963259542094645143127005208979373216905699929674140974264369282183988127553837689163638628740528127418118471794478801150195568788167679684570074511867309743437621871795964877984151988848988112956555209249539252484163594233825421713978073883801463467328523547187611582471297603854621028161190182460898744390437234236124496439595011842761892899616322166512253662968759950780003742243138674804286482116155138422669727417074918247674385367869515888795812971702611609455470416821014609217958751229685403387068810115014790290868742463728413109275109869920088606846229105588196394730204641249675050673412810832683553872792935718585905633943397438243022416116574871756646998560029680299402330941111109532333943347819563226746565007708671132716501016280353225567724823699789250256930185445172423403787933473650965429783096850132023434543351968251561700761593896000379616283543522819675525556591306667975082261740017707289623909015068904872923717880374599112822718124608260718646706028896193333183377977814506705519564109483462267553375499146333624320160535387590915017943951296745090387212677371745291560936483884059309922228780940580228952442807425193628903902643402154032422099730225231096841312365237171632778782949746969612497398717597891430647572819494958347665076866131572626139989586321893751461220586712711788897288714153245664353449824561435292433774081869610246472973885849554277189257024163870812106566216449622624636325610843509600251700832637610491055096794232104582019794731162802734545447040050782721582059433669523977490701099964547092976011945608908104615878181989599156342892615347556052055926416933701825511145019958618794450763196404262293267923796128048197732346212596231161656384824957431407311553364317549203400810976974925434483678719597461360343326807025471554314306053647047920374327879743237162062591283182785021769759414733312883288304043348493509259193952247605949615165738918944602724316359502950942934187431678267285300321701205702150682364105374930140461944278253784301726370803714945031385355471540342105569223087901445011108612703313571592962163779921394844517056232602895924437285578874818083599237838793811565999848111307701002928432993302913245336920743326229457914778723669510162623287948425694578701964148639788596611469133302965603630955808535631646124062984790664081453648339600584347258272959730378463302650906236884949210905274321307642265683832379185441264457784415465177018801101279228552660489396716104229511584224819035273035445467015182419986166268071190281546092282780651004115269553347748940592378210710435529136559172301397394701105313492968704005089165266178393258524433502693812109375955836341154606459598960169909354971490134721577405725646748706297639668897216701699212229128131912277299205571780670494193534540656306946557532940571580824843791338660935231731547852634306204079650575418523910934653530366414879762919537118318914968564109636528314760246797804057867761877501719003654257302815506068568150311522931891556072924734847081319780609111557891859052570761398315356885773089317323904551252919359891878197327424012418333187998523480637548141213771030270907425523247100011820186683897815854796562639761894793134014258035014854471310383388134124415565433871971629533585945371707663838928206044953017793159752445853787566591052308901825082087975700251857302304927087071131716115394582907072911709811747154119114897670192904176945897)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [103689925955632301895366345899813778944,103690088333706640049269313795533911554,927935163469748164361497812473505790420449845632906756,103688059746131522083106837242858518021,12657461679007545268076914257311238,73922975527953481492114458274100412746391210523892116483880455,103690088234701664036984491982849979913,103688871290144790111236274634217109002,1125483417096914451555540328778172010933385158191887886,57004228925830801811006876685627080265684428043793,57004273538212893799881506151097591940427826476563,304676167236186241733867032,92451130218840630637493399833571052298086536099353,30830530399284500837718460707812890,149555026223901571120381048147688306203,85080895838114635157125880259350738461,24015492190628864552934718363153950,25962445012733952538744327611397663,103688059845187285230020964823627216416,12657273481902561029092044146882081,166170051781438978803559980753209931300,544812375940779369649167378341138541146142137937442347,424355986058996613137708588,849412585034631556494866013281007712908848,696970071039894946382862043457019874260529,3921982653561765003026821428787,3109834742898240070094595470901,33945288092232380036662,10385792149422749001145461331375676,849429203630041715188702059306437890160197,466978643181869267181362149255613592270372218564556378,441280947605667812788287071,103688871270337749187594351446072374880,466979008735815263823848504987932301194816182425630330,245252951054120384636087392799660193404,295012731564574978445981315,279812878904908067903166835543838963334,3723878398533602470351252272775,4576211425201862282,443698799244897071137699467,270822703088575216857527948,291380788044465580995557005,160190148521906402795225599551141197455,218839925862992428948928144,82962639637854079884084115833432480136789404276371249542477457,3783299521305050683868794795666,2317687322395056865618732922515,2436561008569273250905637697173,849415245113423904818285129519799531091606,3070215825937757376390993589912,2495965203722267075880380413596,51629088956151675730538018833612773384927813087613423513908893,37339579102378276828830,2525689065358411596978977650335,31879811257309774591648,422944491681361111253186573030883677790768372380709895964761929377,302267762221753456221337250,769333011451565052116305349247222915407786457372178083,276876482852898336198145701,280504588657459513487668902,4090307440055771812398194144935,2258268626773776076794390754984,3109856504005696967994166818473,2505892905800091855576773015210,1862087913304042560185091045035,422945496728812486516686972420013184985461878863269834842918762157,2505867515848834523959157995182,28383351379468329985748806482303234269783204017945427399854996367705257647,28383324403067219863669534460422881703997611922894716854497727589162825393,1747793926594273654987941253083357067949750,28383324408003935432731676194936100933090575310268586149073412206533424823,24096701071719736882810317157217977,10385792179651207261888611083105979,33507134947786305012396238086387388,544812375940779372308272407018287583219258929185699518,164842852066229718428332432609404696255,85080409416816924345767013384495052480,249914336579042632531460572692985198273,6958513147102128168272382792943821551691511490,85079273245348761317871070309357369027,696981374021574437365432512788460351764164,57004273505534486515112546405549913346859303057093,466978643360411378937680118171903883548545946309506759,9367079724781137725978675049189222456799424175062115038922,117292464925289603989885644328569650588448264599244,2387036148129485328607315801807,22829086851454226744095680166778698002003761300585853750298273528184969114285352302292,244588336937356662952553453684469839573,9024180864587597854027905862816258186565806066616371132121,5709682288401640689646366534165284651285755610,5709589710994398601618888193412633170004653800,30505942512520507894598563736073961,10385237513598046967382504410756843,696981372966463275720961035451447728977647,2080014540567569833150925644613477519570672,137388112438588189887150912995674580003311439460082,84415876746694950044855696171990300403,10304662511008142319449672326231796,212686865038479993867570992698153219829,3783299521305122719464814524151,305895129976414305964144376,1792741509701258254941374265081,166173459632324530463304768363932038906,2416750341606096287780224251644,16771543448384361657431114266132441689362315009,18499657307960841639601579058706179,156867484329234935945228256629308143367,280504588423245939216594697,33945864616753132091148,28383378339417608999263643700550502715175654968946332960105155447116150562,298638475717465376837383996,164174911644202984502972279237823575873,51629064436225215020829311985016205635286436910714179617175381,64283824134396339360627668010053281919724320501826780383819608,769331549057897913272162219900962059523457812530083676,232516966694255243935435195285689664228505166471907822635282692226649156368236,51628966353509039724217006645890242192232434203964760486983645,28383405305946495834859219397429455170573034593474665705979364226697672677,2416735832134789414024431581159,6057143811623087472835917292269267275507864081583008593907,276870726549887653323356149,51628966353509039724206115616225430964534332396185946340341750,81852209858764202587903394186686567527771422898173,5709649634589292435351111133030020238883469311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2412190606963207200287017288905654917386486665740129605027816812089122173089324454295260980994415912831360490878593950779157747866099235218872335342310531759878113139520431628910415171152254368081862997734744964488508988698400401344421995803988210437056159953337759787378965670825955500557276888157203262334591917957618992484546571561439856884025681882289728711876015443082373865876295323323028177108457295809288745733624257539198306816428797776051576701087512813846024543662246770435881369202439756700713514227115643959417498682239535539799724404624409487150144702897602932748047780634564601301656858226814579435205611536937387907942993345242526522655024221210203905218985668215292642220143035964254270486074222633232191815390084300640827106818226701388381695246178437765086017922385385568957767238750112142777736742160666218316925844216968632404347025940335135494573941689873508675392649881604224502716078389722290489294916956365730068300761810755187466738115755681418755435534425366995627672509494816135088706755554752076895734226980012107546217058026027720235601118736344927755060217219946866900887684227132344106653250372592525241087479234762394178750768581933517953031132269814672002899063168677972988164855566121498513146989652947443087092304348166459449121154549670854817199541304295368070514223062921697935119890746985115184332195106587645222967486957575968922442564151822144336787432602216044804194002670919092156184129717309406835362035494491825473102245924617640706137828097352817127601726955267691633392808915081820384471616035968719377601629607812627261109594290797883786716534513160365496690795635739398164582869042682439343277927927911754978535541226755354862717443376108234698133912209107723398247685778332860323435078290723110953362636167476117848722943930752258217297875974282962860532547464765311802493909621028804512421033470660297215538210985123657168771898723383206300766869276875281762012517474521206354505944499868923645793265610326484491469379701688754302032134624506411288473084838261027206828895562135009084851994845671575204260427411430429894497037261176556954839870357673641612364948201415344243515986458924197596388464343078965326028659523411575342603793351873079263093990279391835123900262133616178511988974496329073169719543076567253625694516562963710385773890513384403297470860074242152777141810180909473173095416675312848712353951577753006515794034862286236542448857245863247897146720568696927571290937454003928263963547465608824573264007872230598768557254006945408650693805186074385909897835138112321615020434528690057927524697456436182756788020307039555117694559557473540569049703834068753158220703575726019110611672496441246525828629176613200381859154487611181771885875446590882940572791007617085915325592088874616123957215057392573168950287727747183139642606282829714596679172042982262745394128624353364443220695313231721432784384811608344117227143795494617983728372568499879603648431137258074398668368032605886692380334299840072809983838896880634838282525511167167568595817136648116179744101060787290600031485961196923686729246625411611691717361995659600344393199948051603052967102602757868378916188223108460437049519229051259295988318233196363535772172306765582628783529117349517976528940496357481360503886744121378009217493492792047367788377626675383170422282)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28383418779333792658797137781736346788570322404577268434327438326888183831,2823706820929358367209192716931990791063011796272901203802274943650464907484084288,28383418779337609357361543784388899189488227096745135683636611611592898653,251482546107898733073053817,2371654503773785989621693420026099207676014356756033750601450573654525848748701894,1306842482686674560739539740471879649376457,6302364056824833950708754347683768428287882372576728463597,3397359764685833241752023371857941949800618702165577882168395880511736,51629138010985723920639111705883271978985054437480868741003519,422944491019293103486713200670768781596490538224856535856134895873,6302385009279733804421986339248275875908450929722251950420,232516192889757386817763426231349988379550870802783743989889059121860518492526,218840516320954376820504997,6302364056824432482847341766896179310134640708361854532007,11151407182623355832900614496390346381330364871,51629064436233617763192378664087862543547511720334405655214555,3464769509201647236860172654932887242366458753933915050552270932294113,51628966353505751167127048532155957572205803430349166644967928,1904772656128433209945742193035124759061795180821107136828866451656998316174883322,1904772656128433216527961829022901382874849341798609651433083375629376551761361403,4610297393649767744850588059484817854719770954191248177663]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 471876486373915799386484855665337909421186431876179281540844065751314207886220053446696907681298287042729856242220296171988454540148896352839148218384077314583286327962850904807671048852388563038173521978069603330171333298601699171416678846275498355340405298627441972540316938812989255696272304113174612554863130955714964749490116202713255689333441699517623738975364441443736409861306767849051944417557479319596285288215579881387510160957381396859669519302392840826739632552758962022073239825594082944839713201096183418099880994566712817726837278040431716818691021053195295938263985156451673954858404330706021409038263004218228268379341763305923585675500015293104272112409592544348667499508960967825118893073417935967330555464409630412694326699451707534759178296476194835811498694106468587757454993395246402242103400751710308293435129872498542701281718069715976740522474831221432713718465378412050543106070110230500897177561409907723063692241559573315161427297927353488273922455424024579306288959731849603580370536330314653682132845796175358662660299181464703226198947828481895886172910338928072893102585332416133994020038853613294907009321279670057704114768443097414410862947508358484201491174638512779347846758127854688274424111922254041915891567374445074107826280301243836889912776525427016100745814871352966090740225230486447041339288314606389418843844250158970156497109752539932117659715186383558992256434566892007659315232800305685428952854893489107165912251132873973506155352219511698938316014701913971089360870822501787601812439942092327788449671376461574387510506784269578214062817549504329105810109512425513973940445659750432462622541578886286427668667373277880549622120671015059310141818718297556544627346052540360149631935807456137790209649285007510759463586019501053017610153146772087766995348678146044153759174438740294462203264449060514453842933286469294170149254517625281829789055602170811701856308473696743358383870178298382240677993504857758954647032362417838563756230571953591569959652085739333954952228124300952329919246714061651577822580598738287439038767700232386023816522231877183579719537469561772201847068421099364954903823988900124222681449405415799018055999205831032718345168470253891635090810004941882909197113177023597995559796289976465830916040015661874782645167799179120774842104035081711858651763318518348881888144704694697633420013082510975159961637736600649805578043769500898083837567387154319036917832208692556382919926050640804291021195021433231343848404477382864512906682755869690274605927543944092704368125655679047641967307406823293789479292798894882213900944586797192300888524089876653283812915507294299953500548654160896919987794962566948865097458198078007034602729870511278644477231430156374028867150726668817782188746078916824197227619666136239844983578388760928112687674965942959969141245)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383324327362962258027761990819330939602233647504675090763531606278584926,769331549905326230816325899279318763444170002975832725,272040927094223846230604492,76740511651353010785279944039436481779071071159542206245518044,6302364056824432482847341766896186564870150012456267561771,2990990087325772395229620812589,422944492367919111368584591396155967430190891999858335339548392358,422944492367919111368584591396155967450011230812440180658856147929,1633519535644618195369436559016635023113184,1222349412929963496732399321799473414883327518320276032250949232500668352237935900571417885695]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 751603662839161193078722421679882279916187717487105095704112704445016178630178799241048940258303165870341122550048136042776966246134053784356015529551736479228303354346207562407767903918508213490607450277677009701146323626116291817302834107829442045364749218536450187350164871918497476365590203460023868518437999403021106767185685247049520238135751255210307268552263319544537827599769748557209441156814567517473875893894096131939343437366945034591626993926362256972268557487673717783111744528645863504145958092836137848214594558959885258355814159132919111944798417104687939817763791650928640857608596019769353939133572696599368864782481685488303283468124328635167609091379811799071361724780721957610966229410150463206578693654252517691681551309613078591170779818165349068266088848145550924098384133980274734196932341899085716285183518327756814456876653760845396985816634972794862282282412316978544124655678363583217350760680227141824612862477176403887391070641909952962084696474684303244210396364748463034830307202976847726850512237978683471445630925559242586372886017556030964256491297014085666842770869632022260151536198887802434334566006575871845710273511612776130777627644548995145234950077114841133532668015773920871817926011872017326482187865077623667988203185701096164090695414605937122288996261031110565771797478938303549146055340426477104994449158364349455427234439615776954116531865060920392081058155087009421183697139450264670592816699084905065937881023853771454959331621861074485570180930882611198412383391597417460164134452907413186194552344774770622267148205882659239572860350033086519269929497427767798524715505853002629180869945155169574208649674518244870941293111093410268890882889106507988791454281058796487376632434308380118010746551652870391330001224023269929080025760557776396318791640268708199678052648233689752113458426733274000993796383094101279405458125892416233134731614275606418559820909501242498372973164569121016069494780307596382543191988780645439643587921946510285489681501904061895450701859230577352916270255541032471915576256325663062509470626559624484229947369469172318885819824116378521199634777293495496417255265645741713200323368286313636610744695499371757716076873840106001940300598457109561197088667362772103828304732520286246557326651808089954969149833289375083080010911467412321079121664366733211879441237904066285354222825427637137367283716331114206212967445285657549301290589184782090955055389361188203162079146292761536833150184237297173204176912959600148210770311942797694112853110378378838947576797306438219176149526265445806482470129273883014069013022409348805984439974751867353298015377910635103605058569638719060432844982173767639576474522252227521899143351798505767611097057535116213233486886377826962920735396755519354902701744)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [305893801954967168909982789,1904772652152892512811117987687219104805280732949194254729257511294202158672297173,2297561125886116571476978597232678844596148222174754305773512042206668700988783835,93912542713052518410196032626869966135183849438692,160191284624064434127591094443447991784,34536232493501968694761,2476164203885642158507863916010,304682366927719370751426028,422945496728716704083881217035463762518595458941591574711486004720,2416730997464690779610332052977,218839925862992413916544499,19797493853823631704524158703386103,28383324327362962258027761991131590378362737601855853367825022257223056888,3169280050826692269940902641146,92451130180709063796066624163953441265015369645567]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 55778758901042421500081481642021399349709587252839698800820333482447322133561670513917042810193976490536447287202672677256778163109343152471649147114072964031339127706664076748268171558463278989475687946251666573602851016543815234360744680706238914490299924902252622865774124374825130565501123201706414915550950531992431995029331650276945336353927333996928985843917201599436712752253720158569604125274932306239511464082358723351710769992385050576681860941364478033271172184642481831494584711514889667002622227337771181460262170434402756838357220884421993085313990552101261551228807670481031500682811035853806844616344102794639709449234214652290453411517501360550824043071344207639382022243301276311757598331768574550250207156246220391868081441828195310123995528096515253893931192165994687549342520201371849250539093708065999031706243605447280231253720039973890411354785440585897314492370875259916736612601497381579933531117016104414511911121270622810521555083937381860961444289751361394508334355499316474326061132580373143552537828578873770513265943734399242449312143367547276187797594131359860247646297407669190759509645821962976811072200400966681257661232258378878471514198123556924200923903407710981429073976395687462706322841957070903337738253492089010196049143344657712377194073243082595082761708292916615634493914941335103350520939510105419113349166003406034890779452415607876346302694722817168558139237402276200734148482174984764449416000304654596100850237872195209756758664393554971925712782332059744459971419376333235072740562006694931952832747966600492925949342048487285203544914265157208120101973047800351412641215214069320130942394870940494886007729464228616845423899181553427529013141890596391827643694217850930084609904855961897425131046742918138631918355305130788222175681638007312857470531966460258090158904404822973076008333648027048564109215436207394093978391388168123330682225259261897305742343175090828647533005114452348494845039357088334922387633350596478317284896064901838014412592926642389585004326804729569918490021913792766087785867131168224321558441378184565646683698195971366026918323597521233468130768912682952205231139226455480948683694454712286032013179378285090682777877218924479568014882887928591439104309529201247592759483725231400534597158171158853079033408540760676636832585243459529521499878994529207455827557557400177982864156540998643785261505800977893199316156904340771372083200491061098893788763718473370266252347496252803528890402499685148962817589077381892692098419889350615864451641544809211757368016069156740547100379785395777719114411379232245635149309391519030271432437546565566693272514234957465829589129607464940470189866412832619413322898041697257781096393638561516868417933186557544186883374579195802604849510251990551045078556162541943159588808731235445920969657057684753585057273109221522813807188)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [422945496728827452293587072560342527160283388642554412501748825628,422945496728716703718282794789616017132800167611986909786505363053,3464761270430049103763154539927607625167849644697555667152162293431948,305893211515041622128475789,939907784882942610096387956626444517664911505351655057,3109815400085126236027799715475,3644650234838872595242509942421,25714074064434744971415055217974515465292314787374725590204055,1125483417096914451555296939862928928992283107506667161,162184964378319172772299240749025607323,37635807906645855321756,137388112438588189887240055558836026356512779550368,51628966188878552671717920004242801949530866420213068325600954,20528155833606477321803828464336572,103690007105082594604852082070420078270,150217936529106346921109764978412240579,32174923050122514120392,270832296386490006026206921,2416686261453080042056167866059,166168753697309941793319843056325639884,143573987278221692486536657732689772241,162183097960829963087813759206366789330,3464769509202750648617565381369530398727218449746215443398377146826451,15416493386689754228425211498806999,103688384413259754006138321474584919768,319167042945894836831829721,475138102579309437428580058,1125483417096914451555540328778172010645130591710625501,275667556979220712499298014,51628966188878552671717920004323891949678615847552799222939363,103690007105082594604780015680289128164,310731275904547628358975205,276877514789555197862362854,12657461681427019770365314628468457,10385792183277394244725372342648554,2268133457181772439619415981806,26861594224124881780464,25962742190879372964783418978615025,11151712112845665367448994356736367393067908854,849429202413077345224057924268376690147063,3763492480381408793662777605882,257527913382010391804919547,332936933034016827568366926825126477240528741231646241280896233729873209605892,3070196483124643542324197965573,6302385010741280222919022274280196561551190929261739261712,85080409565416877167049689899015126803,8564509849893042432369527083070680216254627608,57004228925830800512932664470362288354046428200740,117292464925289604314483427359026775144189662215980,14317927845331143470183183605634862644076625719,19148862829530012900205578496655162,1101538174270819592625854909522506370946814844176842555,1792733045892301342635363024700,310731423892980938812473151,299847992139132936864186176,310731423965091309408534337,310731128745075759459647298,232139881090439204602036035,214002894220727439735013189,286549216494302620199829318,286545674719440467965919047,308311357329262189065682760,308311358338068505596673865,769333376826974384842034870415556419777292062178557771,310731571556855965977296716,310731571052452807711801165,305893211514905270875471694,281713514026588811704549199,252695161474493078389538640,272039155179947862596140881,299847992139194518105276242,214005698324057613212204883,19960248367123704818063108721229652,20528096412485771494564612201660245,310731275904547628358975318,310731275904547628358975319,156864157726811902872102258094409400152,37486108081297681334105,11240566586001509312811776653022425097557557082,25679903520584933621595,19148862845247819802914793068576604,156864157607956361950121990076624682846,19067327100837878781721146892894047,18580549270350091117593823185616736,20528066682573603798291937762361185,742384380263082625126768154390833898580783573110767459,249913362864823781420832196868780638052,286547593180824133759287142,305893211316746887271169895,37486108081297681334120,310731571556855965977296745,164844069446611613178221938290722389866,19797919763229569857682621669982060,28383324403058180788106773262399168195592042904226848583634855630293843821,18580796889792675960973340571484017,18824344281917985852681858799517554,281713514260775992327815028,162184396351992309980551979539750600570,379621155274132930663104383,18824344281913263342061810845892503,51629137996011175691437482655094759555184792780715942055133145,230707383126310675858900606030963246483438411976328558522683241514575890104317,51629137996011175691410259399342204787653763815006463455019006,14767139291761029294374329101729791]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 42014088281937191168696717546279400466425511916088757123714391236436170986347964462750740049192539998885264558661104482836799287470134838138646506654098643570710337128175082082531588616938927039432353206317541527507150644519015630167898650475952993101634119588386318909533353078714343341341079805199365694533859198688792621657970389875536249725120296193700761319212608810587443839138012236465478321920310788447081354270797855300356497382254703642639752961778400949341000191838682460763223609235918749839261503791201796573431428283149104164436873643599305697091571335211522291498942717792052956021140955856726821511611722773904697700420240249451703382670837701478172993650842486316142114683883464348724327980568978944712211354751805862176390740847427629667668040170901615294621049984638218190615789515175027678805539213734940164140358191772958788189880274708080164250525211407241860725169239014435549738948380666296526828805409797454051917552425049504842764255776741703699117414508412651566632818016039722925219279866241031906160040897784724098565339224862580566599030726697095562408220953397996902165999378818114760444824629984090598401376337107268423033609632678946827290589281121226062843592653284371851881673877173850562391167254852314090957228529273037440014011392064275604746915350107853152801761153080508970229882222329952440580296777647842566169699019597584257439190833746471234030935139375357309888363726664334654641205917785311609283170657833489514332161356307732095006254659918595979075952858025860121494853807454481923631807085711592119998317622709347510716019708825932004219625815488996618739880260521646085647697645127626172799187353793650156280193454636322265381956977786017695974516736060511826807727261139949502181800733945375995952768795464065160253382054329736844619243013922951747814943131791617888027837463174892533771848824116005578173183515608108581147209956901448983538178531656195638542936455969916404435545132265610646590849641702738996448941323049001297311698265153160213206857800223736499158320206519904213533813274737595380744620013703058039426022741612590864604715424145911275323516596926040569022667796560541050854188219774293801524522852952651297010393862988415793866610692953595267898214535126207080372479288931192351109128057201629210621733870467882613170679257154348534832966567569567300037456610912309051351520163530423301098293476156174776745327364424218748683645180500855433556001355534464972214086967293350567443932659606433834695907803106677062981089699940822527176921941026772562889790908019826060032835147028177230564360947967873552519383300508354074291781829757713510836219502958957816249308259917937849399212712735512582399771630583098277882875543509664935116627182742989733267457105201807185287602129138012074294897676688470796021294026098134309252367051404130599088580809018390154922072453107120902268317017885602143953271783582151265650966110581348440724499283573851836210761966780055801447875536781147929055574369423165520891451190698415395173242466496796198934620107206350225972391695047054642376082046323322828505929280041144015339110015225849218347962766413649793151253470716076205465421145050348801919099570792685001888201924938991011991676225168633255630014143262114080692632765964317855928086775405753335712482266209895645578506836588454354282366076)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [11151712112845908795969853706026904840993390690,93912854928929815709655029542339776931153224548539,6302385009277280689783040746262861572802919577547636097214,295011108070923909943050434,1328619228187190665770298213176136713519301,166173459632335415518498164853682618567,3825489046408490016249500160089527118792211530800216031442,628659079673763162633834248751207851000522055731429311174516031710,6958524038797705299195175376663428960340197601,422944491019305076474482857553588649123747712980542471987797049597,422945295861461170979122942711628826066207775833544824256979681534,232516635356418544144537259226845102972528916431469334676466770905760728498463,137388112438588189887121208479361351426794163421472,6302364036728338949182320049696016295977706041178898448679,380830376133559751063322920,29856974740725743968921741038108969,1328614574590972735514535232105943923573035,284125314881608709615468844,275658109219477544166637869,13203641914912256642042047860971860448208240944,51628966266704245878141348761713425520800757180614827081351482,10385851600773387999962795708039486,15173035132295443576883392380027200,218839483141150066235818305,345607658033327188050650848043612282675586377345048819358614664259200950878537,947449801624536673929008658380174585119051,10884010601031585976279825414739042879790793037,5709671412661667801437751461716731398862979409,3723869935610359491758892269906,18256288239655006581368133509497172,14006555826428095419675884380261888324557979989,280495733103050742009479511,155538256422581703638525419500115738975,769331547452189813132607418037886006510632215117709665,2047259027674530883566308790662310908543334,430395450176852902573916521,166168753697313570341720165637163991406,33507808469375222360948313726894449,168167139396458611053819938832328311154,310731275904547632117072243,45200453786290130808349296499819932000055196161535083975426424,152214293571276670818938093541979472251,7699724574125995256347670989676202072514725799145977561470,18580549277605859644649608217248128,18580846423115005415671783962329473,33649671702726923141506,51629088956142175746860692723585475121219004174816648029421965,6302379022966574187849205654734555063932377802591869747685,3464769509202554567016219961775577971062376242945387752018336258343421,15603934670565194807795164429657808685880116606399310012345360053661697283775255167487]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2140573698357768379080700445950220059905802410585200963808373541846721508621809856946715058375067079320427796588295588521768999164662412603431759300871891188608677365119581960894073578847897395867050268718245718632262975283149859685967764948323800518164048827860817834182274159990994961208093470334656999745903963414731487782655443123294523383025978911152534397710040061677855070120669133643928591261624736696031567294637094176894110279051602859124721451050957164798646910813732146360206024831861668686640020918437643872299779493207885634387272135756484243217953884969730560334234982307580438099786683663035546591602875648493178124161754414586012590383314580607706291009827813682103639761360636874459268671930643074212758511325208652701538318555252514342795624446494109775872479669872464054244589044799768996147019099114631875048125134963468134170116148459896942776517640603071320252633929362115360880865676429015669214349133016321407229321857862266936766517227332551924668216170536243313917842919479372323060940509364305161130545570794134097555217800096466588980654524769322184852474131626606999448734711341193430022486703015596874831795516240094518873075457026597242314037887791937736520980145597550845856395668642132550260235792538361367823672022700974407411508915082954677239784779006940468880635980272920335401289028234767369837405210456833498156073441999755545837983307589808804895742875927035459473944460052905982346581917913770075661281201206894361235548751426819217126663248698391251160074817951868748779017717577971676785252853937715589692754931892641343909548360370385750649771630457844428232531033146178109520167317471918039420890869130679726083159476868495503276126451738556485944823073801993695492234374792388741805521974102394225985936472270863855272440670205825670272381421823672513672797946567865245926512620296615785182998164744287333331081042008722103689065653018279648291038936666488922603296145620979063639334691004373775395924613268688484150717543588583123757740854111773714592308027420404530651285827082034256841240092701800329557483488521954514673125293334916522798538453697426735735756144737353129826775251254295080209269926398386683848529282511399413456517131585889638017706857751349455682051907368240713119437232208338847774693574794867415786321649059652369519208793740248438993496190964596887721490242360492470481504614656388883380978972516501105461034379082143631568533280684659670039627523210508419076974658414577982036059407285165777955587688110080552324298769657965229082152457476393626669964077254636996761522702395247841949745382579202292560734402528465159012960870077244130388891004658735913239445631126924486702465700510331717221970602521210977666466579684244816450823131217931995668207803255706588215840395132172179945645365782641997870302623459689644569509806351403044876987118077756756458373792091276277351602614398109657203039341017219295858755623053074227554014019514975001992)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [156867727846904409283745762513615995522,11463933400097337560845183191683511705582584655,162184964378319170262821382820532732755,11062498233711448862877260411290284507262403413,57004228904047409197283051843195473324072869184397,85080896412592564944214662886474859408,10385792145794495298304341807743893,30506546673200631337074880896975769,152211859682144786423509962238632805275,3723874771756359779454902059933,2047287607698686360813838308603574803547040,130081719490661365672761715054668823911636675740584,28383378339410778924010446851510224582009053475411417566716780154907837365,696978714916476435574042902411688863908795,422944491019299090163776350170582415121390368041234443251892405194,1852177140172531365579305403339,15603897595385622094170985529193855132437453804318649787989112554383955275936124683225,3833465561214348359649498369738374849031413541064708296290651302571955694373231702805399226105750996419750149802240558079]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1402614410145366176045938550629157154261428707323290577822404667664088109152365890614293089701665000507306941236884931559430645000000048901520414979041463001890180806574068256764946766972095797228036131630202215128747671238305862075412170548469582669080248614279419136830125230585594707899190268983240180376458369326968976727363829051911244398987328181123167025873028996528374388391478558961352432778499480128886511817550990144377776543098046530517585526097696177468590336748353642049552176081214741885824574708151053758805776215985830635824950841748544783420365901239234634257428337163833609638351612976778797439745138362213495716944306539626795426281332797977201698913172202144334518644018364814098852418327337835005391019457688625311522294757500633422772114249665814646498449980417004863999660670554895351853996514786379272317471387140495488000666609425772259007041169752623950402784367675617262661289427362929764733090858944256699469122517036236894108927552161272633046653988854242432663364760822852515370195398815587459123680400406270642977763623480417498850302246609521807141998069739573760372893509006914229825863297823477336309191740018053535651839912264193683797429614598685650204176733971933997606354364953361390395978135242339580987106921697977092057161704378369266457294519976040221095746666658677651777365259684946029138269551077548144915623407935524913539014578216552574140599864824476916758927656621135508478356121927548415706380588598217859498690421463239554518175210148973220936130784737649314840716285073000171872865286008151813197692854333857337389400310049159681737864961903179868134723749684719621969415009168497686948173577819558307748510068310769149630320391129436537658841052848790673749947483247607393114524192139908222073827473928096505612582228292177633720272491585374679993704804410427981285576284491427675166530736277815114355383995585646346453965422541134328793914683946678257192340657018086418883980640505313795412368253775563736885607343343458562764533467062362091460800372620272000616671268139977849823042083591857019726220711419802341016944651333700307327410003673400600572611305048131321053293278538279341669216768332930836573478565784026622669441483589673895313779580118084873134163150626879484669872939238722939424065086695646294232178287907174326739362462067948689799422982591002574052576559154584024223090845273451763744018888969323247755640070050807853549263064667296553132277506109204774375251834687498599255193074904908864440299336385639518920279822789886625552674797853698746504558577318749558814551425557522821243905901702409942903310756046196118412865143536151432044764051004937507405402242845724336141108658796679827399561470692944646958956607280467906732859651608737081976716252849414577398375549341228673671786656211511416053799805874854089683615845720100659893824105003970284626087439491014448)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51628966296635799187665335382798004748896633544801865159296047,3070237586602510439711037310028,28383324327362962258018781428633330984862456590057635797857880946938627199,10142403264407829938674408676050049,93912542413597389298592293514233209341189748049028,769331548611883009301549727358480924454753738861462661,769331547452189813132607695372729370434924288897074310,93912542413597389298414025309625200307019457643655,93912542587828607383290674440404554556671712445576,422944491019317051288416078841724799847984533423232052291005465738,93912542413597389298414015638218643389986059994251,28383351379470741667965237661394107749210757540434832908877367611675788428,11463933400097337560841551248127468083342099597,769331548879660751012608612961589926544279721412019342,422944491926659181052994430104425836106203489773694782334506517661,6302364036728561962095441091628491341058096745069499270303,305890849016480795949155612,3070218249840036750417498555677,3464761270430049103762058279862467161238092845466019994855698357699913,156864157667390782019836004192704415103,11463933400097337560841551248127507668713489882,769331547452238814460086737537221357626709880299472347,93912542517049875063735474045041159458008159110621,33208084954391314744798,51628966287659621952619509215769442412069893144562718217225695,18580866232573486287518185548563936,20528096412484591623607807911020001,1198462581552004827618424669666,3169277632975053047279622997475,155537363451806281673038019179194500580,1328614575321238522494210125842527231559141,1361292981308161048572098581406781449061862,16771009817169430767246067975765564148570539495,15879116148762373660117796634296554649902007784,137388112422251976845329306463322759508369481811433,76737593977403513996077872229502479476756827337102802226660843,628634369862889586655869929304749331529609001690242272135994033644,37044431135611504444909,36454927958787216000494,36454639728411064288751,230932431028391262469113328,288967363281467862481257969,310727142590815649567491570,272041222278157823139268083,288959099140122840602134004,310731274661488160507053557,20284846157406093961163702759474678,6302364048056582471844132333804054360017375970637588088311,769331547452238814460086767247779939292595043055846904,299850058174499982418101753,5122918125350487857004817283342897914165515961882201728759518557259259,163513299779698703887816102742605055485,526613087308974812042261839986193113195193174708722072439957112318,93912542413597389298413987824660614910484616726015]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 24614360365605402077848600657023398556577348590988122108545648564229719991258351430199350616776654307314826816014261916839250417890943375105023266678443145485382877836110440943203197448451429355511723391688019725693345802743707976972685712001376789565989734581527324596918067998745521590628087240273097704683451059109559772531065314034862836658243574308872867315532552335263941919450877484433626851285682227170303868366367931082648030932993965296302121514069844466723948671178949573726820621475607746207205389181752957507695432915795670380907802671504226273036556761386888452627768981666388510489036174125666092908719159590179684746576945059085809054823074316205094421685092732134803053752751758913403756228841329637124251220573395652875483444006513614861330587388036458708479361546855804679912526570340712264401884638462641616776726679307730540997905686880143296182039122013397658881169212609244404023241920635965839422694730767710604869806195368903701418039028287960257488725608089783089020372646005843226823352661902913643019029965529989584908746953584274693150859847364794428528402646609801458571664597573707528943862222594129443091068381986220050009975886126843595345486370816847021480348512369354188505225449319514130270435561621258310764407639699494387121016789470917233453579044086057201316385280748988251059661487157896936483135030721574177138046582614539916949698027129750229063819355067718086402070515104085017073682649893926611277192490736431205582606835215069911153085225370007643296622844807538771375654418278421563407198667699401441470410320851288450480938747868457026278755958120965657845344368555728367816369938305192354110605951672002675154984457625032709596798527882188901354946303247128958042808981060877968574923788840833346443469484377796945177184972674987139695639832282020030360589510117029087110607072062502811509955014550644360074177473232902629229333727544956281466069554565941075828206036549073710737990707412014708894203693652673506004766038455439947144707305537581521406146954521953932543298540882064778938136500106239508560124126455957048310794691139771518302576633274576730442829567161295184127062911745774431969346273984496365194604271063942088953783818431673251048648007246774370748984047148319803897097234049341222011377842709956397355688642870485154120499681599996763578552448931907097599061890416716948868448028419709795770106017644168071451165904476602232459431736874857449487815785056659781429215977972431241538117116345014190848456890709788197246623487939445055461932784601581638463651923135030732239113845434798878273730473088024218431365657261666093637373716879617752600995262146778833121960777945440579456819925294678403159394311048455778595656874248666708307678297914905444222615938480988759347283174087780740699173026498828518987608000000090789185098631964558954555458587216088620338896155435314487791691633958917612721585619895883760032744402026496108278860743780137690712100253293475556215881074026878915976380689309940519848980043191029410818031978632625965300932210066708616760510608262206342572)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769331547452189813132607388259618576502839095421814273,769331547452189813132607447748446211958416405049525762,93912542413597389298413995086479709989670749095427,93912542413597389298413987829383017391362807842308,93912542413597389298413987824660218545335406478853,93912542413597389298413987824660218545335406740998,769331547452189813132607388295887826830814863348712967,6302364036728338949182320211965206323553493883053545506313,510158041735762751620712148155962766553733301042938800114343134730,526613087308974812042261839986193112878276897874079761992038270475,526613087308974812042261839986193113195193175299035912590335034892,28383324327362962258018772294426530852891388637659899406729775419155695118,51628966188878552671701567840951283794167168824550957249250835,422944491019293103486579243753077054859433015275880424201050015252,232516192889757386817689782635942140746882929729023744999315667067365294392854,422944491019293103486579238311218045912732310093488438860371772951,64283824134396339360627666013939588974399035385004105543501336,93912542413597389298592293510985573573502289462810,62275151579072601516200213397944673651578772099968112563701277,3464761270430049103762058279862467161238092845466019994855698357700126,769331547452217036388603648880431071906505950325786143,93912542413597389298414025309625200307019457644064,35049241881443712250993904023488034,75733257699741645073864145921302138232296080315530714605569573,249913362983666025192228665878117664294,232516192889757386817689782636673070004185720939393963100616758889656877991464,28383324327362962258018772294426530839595214011496334827691531198861690423,75529913572212106793742178286920266386161918333019667269830200,15254224199086228690173912272487993,42187652886261825237262504704154911365200736191235530232345764933737006673,422944491926560395599208649194932043898490285328105514283417093726,51628966299628954540919024559278903698291575816441924147889824,51628966188878552671701567841438616294336517555475972046603965,2268163684311453280484379739887,422944491019293103486579243753075513277460894125357895973205853970,18256298154051520647834328122672978,166173297392877715749121102995073681235,11463933400097337560841551691858184948413253460,769331548924093442080978639508072925990195420258518879,3464761270430049103762056852571212994020827714973104106195857708042099,3464761277863191975268265909358285176133308861419668210328317490775934,28383324393192787356256783393632208697536498950408909351165518464089474986,742386207541597151497468120911114229706015594320381875,90623316350292621032405776478407498714804279723961,28383324327362962258018769736040304044867561702853619320401085615982921675,28383324327362962258018769736084883757193140009075029100971506705829349342,18580866232571714589342411965482975,6302364036728338949182319725098184909078056653248386713589,93912542413597389298413987831744200641595870955515,6302364049883727007664103971688132053367369852352272943103]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2403272682321793906115425820996061034857899631155785011350636682565129050427377995270050746076194803477509966576700784498212549277679008887448161317530350496314900957920425424295392247688284188874056452318923317792916109754941698745158588204853341789742470237450942257611516474679425787500582847348588686487002923166446173906443978068122338585188398193434129334433564064299916669222919388119233858875264593284981359849415668507174451770610266982402514810624743900787114772425985539268723160926888860709853962171360136205352578655349809780904124996227533224778577476491403300478850497270326806964219818637687882159681767241228984031230502793121967460150841134390456007906433230498273895038076106404708114212995559959494737306178485209838890339058591976571929198949936182447788544630126110801198409710005064030718207643602877555069951969898963232560700147614378079884301680958118275095592734186540916048718073536192868724339857974755399347466263810831835223987622158960353434137752369247916877036367814459416215540221556057258987969908610258449335961747175838029083731032425863803990747802463506212817654588214651951480492003111477624170185763335644690097208235132565841294509538034994255710391618962338428235644976041501596148900755164851455123224780723214673399001792714114440860512976363589867363251088453061468072054082829736677581418733638028442745120195268757559828966667625595823764887789012291316267712688362066842452910374397479114357810378575749997466166077171926643578167822299924469524959438648796743089901492125027155511181342733810538958885669117654788361894913365265882643693120772321233194917152966783717058161229443441434461319848547224349267436126557207695943081153692565676992594335388380553589898508672388989957163456751706798464167598692724258271404966876893281659922127705118567820047472262139353746403185433225679990857456782423696522518133980860050132535713666422960070527770466555557094584850970762196658523674506254997627044684578318876403263626312971526652682274003589051040286764555441384234155000024466914486906418625271788826543219412945012272510984857390225564436979945804377955205783965143220769341610090426266033615083892108369912278532239398678328791774784664167926955098901255508807228540836971750671074667012604794118929919928304888922045793589300662037480442706897574963848029055442709607419962368604254850802158111601465801472383907885328302865564056927349889556687339639844768379403443133629139316280109894293893468068897262861143768793608867738348784909312571530720691525897034523380945965943708613443536239196667548783667908983826840391241350166693934844247738619771713547242442149854999309829281384611832488613528004659215797778423306814190281599198161288474057712555810224852517006540440754589028081339179424334996574541694025557608485972200197072099380406045682120927289975027723503469194967967207600740844747654646746423839173251165223822445269000117860258916152147848624995518208633401274803247272780280974897862873346066503392834689151318738871402959414)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51628966245752158405365524527318955395776888445607172146874563,769331549147149901373342654046284691559133495505602823,93912542538827946546675535701678611095295330502967,769331549147100894066284682720275624736560238952335762,51628966350526114882397408540890792236037616020366416793192855,769331549771728657950451417456331809011135958123170276,4715988673515836266164840295780863469684114319559933327308937761957385141092945978794508187020249497787582956,28383324416222217050513995559385514099094278283344730553888553618134419967]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1064733157631640700240681479697368412136882096189655976156354189046636564007326811324232470820243976573839442196205808939170967990518856772985703361811522050819775232461601028535788223663673384645792808354245160117900633260011948094219550858889919656267256170028976438684189517189401007633378591402806137898196216543902417017497895436430855200757310907555006197770157148265578496380635978390803376194339174966574798255007190511943924015565846876933694863665743824081044200609462791632289051533452494795419055635186586242231843074173626275956147579588678148687813272277518526372582519882535697105210777051727881739948543354463834742745208706622488435142814075893171774224801549965648334566547472148338131457103493225487195598710367357081271588501568266396739943917243894936847654567353263100161824699210038656242534876857602900599944694910244941515528134272962483353948397748597778916824349406007407740570932370701484554924280826390722897234120109574731856201588215384988942232917399984425654049561087517002733995806380207861049491902506929030725401327780394447738865497333984439425426248435859805434185910991078544893259025756947220051930208674293148915267349489542203887064163953928329878738175243198138705559123229189456152472049438604282948146188152491628832087646638635284716424796456493756190943623566792710453762771105254065609837296267059563029929286813897746801162887325104079101047565162966011782339983373278628414203964007548110833917422301175046747318008987026822627000220926151980885628615153558442760819921824645298281212758442569945681856044186585106738398668672616684947889006141408447914366003586667389287951969882179279022740242907547190168938615147094073499815416036376546359406524227371463388665253241023822648263170566247748574770436804078971320262175192730716411622497852073051531085309857834214344513713656632697438785252007314897939595565110481618780892169945255712989085952014780098093234020912777791543648475710416577209133770114250082109021388013987889357923351774792801623020978250109652944476987505041064385646632819749339186198922399171001568216504472083271271641554530939660185912159516249775809605252883259469765257694702441487190618518114224002100355101237088900345028527080810800572206663428373137279957066312057627835469017124372217709293551038720581716496588723559067115832322515402503014732691586949943781403735371428476976228036477479152611608772145629886958223892939704319565907030640273374012183602428056255218034686935998377319942938839321349639163418305835591476683939139262021259009808656449920273424738113491322700647940521618556919267446137487903102544578250414255154943250819528584059124174119261854275991352252688711783805964281415731761488303193186238489793267752580043179838084265176418697941175835352313494141930770040900452207870530850492148551870)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1399405932629069526469915923843685068721078]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 439 s29 18944 (Replay.Compact.unpack 439 18944 7927090163247739530041617521077734350666067459636324286289799275388217344641997156702809360805231580407967050876167937848462373766205516374563871894987026232795192977719230203448133189227851943238832420747455780314421452046696584142115012547822784787774242153999098770168105426101022209933615086571348196230109906670061754347869144335989070650533860038704954680375580686242141497637156517879152977918766282420739163555649375534270029229911091243675558120990592677280236746124120984648494359626283895733772897485116193612815735352870451867072387784695777205892381923066477923665420117879911104227283959530043349371725394380280482303036662852243969823907819060212299548524157234393247157847316604939585058291323546817113155213472654600539757667126279157008037991126050920505880433571452282413641414177741567146633564225063438840209934285594660657972074878455483277337671472443272913374007665069745418741283505380594515398208205963575720933719850830740076222195756036350628719076068510747331027837417852948575675505120147599720427654415898209930170243119700098843936900212951380631842622218243889939487886651197960186830706453092143413566408433310682449444867420944536703431159884190268734228235896911417303370545502867545208454752254871824383487312458031937173247563085043850132566753713703499860496516712324276015018990841753855263884237743448762298592574051425629861895551059568156132674672520991309790968807423007733627803226547083309914259976417676011170718726636426850935338205010088291499272825725030024803972641384353892920989194865135533857237456053254432473119043077931999619844293848099691711928354999381491404434674210468202496129342797067268390819857418737869968733072598736032131180533125992006189767406142155883219255384153983119045278941917846433817403122795192935118843594747633936314091202720094982043173205910497656498141088159752738348334215713322146637229657990052571115127276574839410060450194027548112595767670612603040279723949929562176520554829856663555208310263598598011075717794610080404705644839283628841488833839344315613734324860925223158246804901208688691800255656919451633251578055808363806968703781420864151986065250826472036024994410195466363006479240233655168928183308633969134855026988544562259253981481385557624423029585425868605425716237394773183197969357498133308817759093410335701756944145532329776)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886289222795913584602631154937225835875750073335808 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19382
  rw [show get s30 19382 = 232036491323215657241801590886289222795913584602631154937225835875750073335808 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (232036491323215657241801590886289222795913584602631154937225835875750073335808 : Nat).testBit i → i=28 ∨ i=41 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886289222795913584602631154937225835875750073335808 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886289222795913584602631154937225835875750073335808 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886289222795913584602631154937225835875750073335808 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
