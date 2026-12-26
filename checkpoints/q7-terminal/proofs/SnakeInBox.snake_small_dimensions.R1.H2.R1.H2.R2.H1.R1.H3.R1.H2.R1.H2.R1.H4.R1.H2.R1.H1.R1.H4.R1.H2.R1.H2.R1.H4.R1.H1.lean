import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 7527046286980775231620))) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 18143082815497))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 97317584773257)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675)))) (.fork (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074))))) (.fork (.fork (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 47830433718291) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 48930482233353) (leaf 84628054252196339615170568))) (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (leaf 120407194820755) (.fork (leaf 8043618171440365453450) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85835946946058649289785356) (leaf 1302559))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 18144022470681))) (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 21442960056323) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417767637123))) (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 29140078370853)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 99517145063587) (leaf 125905424130211))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 97318121824393) (leaf 128104984289447)) (.fork (leaf 128105521160359) (leaf 6789194545579406164104))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (leaf 8560118009301034107016) (.fork (leaf 25841543503907) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 1433647) (leaf 91277957943850287122169894)) (.fork (leaf 97318524477583) (leaf 131403519221927)))) (.fork (.fork (leaf 131404458762415) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 62125695688745) (.fork (leaf 62126769446959) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437907))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 100617327796375)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (leaf 66524279119897) (.fork (leaf 66524279021593) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 101716973658265) (leaf 106115288604825)))) (.fork (.fork (leaf 136901614182553) (.fork (leaf 9150449853405299277976) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 139101174472885) (leaf 9298010295745849426076)) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (.fork (leaf 141300197744817) (leaf 141300197728433))) (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 1613893)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (leaf 125908377182341))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933703852103)) (.fork (leaf 57730333745223) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 7181295691))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 42336231399437)))) (.fork (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (.fork (leaf 130305886871693) (leaf 132505178546321)) (.fork (leaf 8855446076609906966672) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232775721031))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 122610245001371))) (.fork (leaf 9224371956933029675162) (.fork (leaf 51133398294557) (leaf 68725718605853)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 139103053766869) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)))) (.fork (.fork (leaf 63229100073059) (.fork (leaf 63229100089443) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579047833768) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 131407411765419))) (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104127639781))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104127590605))) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 131407411994799)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 1974385) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419363505) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419347121) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358887647) (leaf 141304358887615))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926621089857))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304359002361) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3457297))) (.fork (leaf 3358995) (.fork (leaf 3277077) (leaf 3490073)))) (.fork (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3490077))) (.fork (.fork (leaf 3490079) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3408169))))) (.fork (.fork (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3375405))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3408175) (leaf 3457327)))) (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359035))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3522881)) (.fork (leaf 3195205) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (leaf 3342663) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3277145) (leaf 3318163))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (leaf 3457381) (.fork (leaf 3457387) (leaf 3285391)))) (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3473791) (leaf 67))) (.fork (leaf 195) (.fork (leaf 1138823) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (.fork (leaf 10470088732) (leaf 11275395112))) (.fork (.fork (leaf 11678048302) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 14227767303))))) (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (leaf 15301927012) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10470121500)) (.fork (leaf 11275427880) (leaf 11678081070))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12886040640) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301959780)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 95667175669776) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 85772107743256) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 105563317338136)))) (.fork (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92369446043676) (.fork (leaf 95667980976156) (leaf 105563585773596))) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 136349911810076)))) (.fork (.fork (leaf 138548935098396) (.fork (leaf 95668115193886) (leaf 105563719991326))) (.fork (.fork (leaf 123155906297886) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 105564391079976) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (.fork (leaf 105564793733166) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 12885549120) (leaf 116561118134336))) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 16912449615) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.upC 7 1 [3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩,⟨(m.upC 31 1 [23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 19 0 (by decide)),⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 31 0 (by decide))⟩⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,43759800327,151735020720137,151736094461962,81369497767947,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,59379265671189,332092513292310,340888606314519,85771840229400,94567933251609,367281180872730,376077273894939,393671070552092,57720213534,62015180831,62015639584,62013018145,195734815412259,230921334984740,195732665831461,477242008440870,512426380529703,442056560644136,512430675628073,477242006474794,512426378563627,28725186604,398961164933269543421546542,58794086447,63089053744,55033827377,63089512498,63086891059,34536232497912903700533,169343313154102,459650894303287,521223547293752,521227842523193,521223545458746,32174977212080062009403,208931102887996,477245766996029,490440443531326,543217001664575,477245765029952,472846644777025,490439904563266,543216462696515,208931637792836,490441517404229,490440978436166,512434434576455,525629111111752,543221297156169,512434432610378,525628572143691,525630184984652,552018464051277,525629646016590,31947657295,33021399120,31410196561,31408623698,33021464659,31947067476,31946543189,31945494614,33020809303,33020285016,33019236441,26577834074,26576785499,22281818204,66311589981,67385331806,65774129247,65773604960,65772556385,67385397346,66311000163,66310475876,66309427301,67384741990,67383169127,60941766760,60940718185,56645750890,302267762492004626020765803,274910391472236,266113224183917,266113222611055,274909317206128,274909316681841,274909315633266,257312835670131,257312834621556,257308539654261,556419732115574,547622564827255,547622564302968,547622563254393,556418657849466,556418657325179,556418656276604,538822176313469,538822175264894,538817880297599,279308438048896,266113761120385,266113760596098,279307900653699,279307900129412,560817778692229,547623101763718,547623101239431,547623100190856,560817241297033,560817240772746,560817239724171,543220758712460,543216463745165,279309511921806,274910928015503,274910927491216,274910926442641,279308972953746,270508584964243,270504289996948,556420268658837,556420268134550,560818315169943,560818314645656,30507002302834934255472677865918619,379611858025047785011482781,33649887875507965694111,295012731564574974149791905,25962752021863400147132925538177186,295005647204103767823323302,311907879299243541086212264,23909610725211147210921,2416152747,10469216428,36780085422,38390698160,40538181810,44833149108,3490025654,7248122040,11543089338,37853958332,38390829246,41612054720,45907022018,129756600832195,116561923903684,116561923379397,129756062912710,402469848453319,398071264547016,398071264022729,402469311058122,402469310533835,391706724319651455163306188,31289353326164871090381,33650536567599693697230,394124871286943072905269455,33945864629959086248144,191337842970833,200133935993042,472847183614163,481643276636372,468448598134997,481642737668310,235322603573463,235323140444376,508035851194585,516831944216794,503637265715419,25962752079892577304348280902127837,101210296543,110874169573,37635807919851809476840,257527913381994995692802284,111947714797,111947911409,110876397811,139587144321126226558567657786004550357399794487541,114094936310,4209126706414113260082641113335,461828554846805744978694396,473913975381508598435877117,494455678061052546466844927,2297839181240535331792960917761,24339961177120204072243441976840451,295012731600610359648588037,2139382855178826834701491671302,113021456647,1911609144309427916660282003721,1911606725867492890238977347852,3050424500902124420003460845839,116243075347,301056917940763964056211733,24989077512599129068293972283920662,2416744296976998214624686018840,2416735832577565334771339530524,461828554846805749273661726,85080409585223917500413821525277937951,278084965896596592349352225,3268312835528038054057002471715,113023684902,102284235047,297423793991242605182685481,28042366043830084112683,229723062631056051436032300,3773395991840173693419877044528,696979375635865440794415236090395668844851,478750269027835068952154420,484784271504135513069195574,3819501137640591672,308304126367774272855937340,2525627403204806843238224007485,113022505278,27747218134252147839296,308303240906006947791933761,2466236504464184582819367489859,67797605706495997883648211980384342344,301055294375075096216506699,84567036237,3119739471842978618173023195470,664302963572076130396118206641637491347791,2139382857244862184151906390352,28485214002356463538514,24015571433298488652639064568369491,233350725533615477018628437,27009186215327559356758,105505788247,111948763480,301056475002715806500065626,2198841456864400492345567285595,3050424501049752422387882791260,102286004574,111950074207,4129922732009881355041239863648,102284038497,3773381483992414502928971338082,270822406859722560830345571,82956292454,102820712808,295012731672674566863458665,3723878399419406515654096589162,46773449806549502104435078530350984275945695023471,2218609807291405805607284117873,2218609806404935159401411449202,34536232493505190302070,297430878405763610013012343,3050428136091370625695795515768,3169281252668854067275066937721,24339961177118580650671964993720698,2436495720376259463441191571835,2466273982050450724810612576636,308303240906033336071000445,37634654943360616010111,1822452069906183584195434549632,114094805377,295011697718145550341771650,26043228021892487421968038046601609,304682365432372562665443722,3763492480381408740881655828875,3050406367162458202950262493581,304685908918637757672231311,696982703330798953933988280747377105998231,5397395638355251557166957296275062692178432409,3179170265135377921183987667354,301058836456188620449812892,24989077542822864908519858592584093,70456386216624323759461067773664432545,372358007887384040822149539,2436495720376259463445487063460,3050356800613450082208637424040,59818018515166774244110451217749119404,1938453072505124126963317885601132298506670,479948568225676996370370992,301058541254246842370396595,297423793991242607867564469,24989077512599129068293976579412406,400169500385016218778800569,70457359891139638563532955323616924092,696975387951878086046353748768250269405629,115168022974,696982703006230821012279327862065770959295,116242682304,3773381483992360453135567294913,25475914766627096899847914417197506,1938453072505124126963317885607733932200388,30830530399284500837764636974944712,84567101898,308312981777792938081489355,461828407164757958756635088,1257893376615039338133994246613,30506011848043778176258149627236822,3783299521304960605267365433816,295005647204108173386584537,114097164762,115168154075,4129908222390964493305439719901,195868859424670205243167198,227305210955793596409876959,27585315141253940271372237661835745,276871759909884336914338275,3723878398533908723922275439077,3723878398533908688737902825960,116242878953,295006385145928715806052843,30830530399284500837764638585557484,3109858930269051490465220039150,24339961175909654831057333939376623,3763492480676610742045980365296,2436495720376259463445486866929,115169989106,3119749143249625618192473395700,379621450313938518376616437,3119739471842978618173022409206,85080409535686973115830726668577968631,301050571432061101766021624,102821302777,696979375635865440794415236090395400507899,3783299521305122770042350047740,3763492480381408725488492253693,2466271570988042082564615311870,3109780340941191465814249509375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 173436950066956846969447644962651100241593452724360596051137533231934237344629156108271489852410453198073396084787239661857759337949249298611954410359661924305872118732647948931374725750060602110396567446015580760601128736382101486271685115831604816350716394381370178776478210636554439786018750254445851006124836792196535656806826968456496560187032740706787222068217923149031983821440448557515959539544146614465640348785266397450596818986491133511347808774562031021414822145583136171949612836146251368506454033067098534450435865026899256207078766445132791802802122891920745471878867360857304886966338445177834004979835327233919927483886710423194091043834602561797725280415869206713408000964185989519577740123503233494372303402515622243482470770126221924809028788678176329702858442861053318101265144280193555822896382575118410243853276841450026604382836946934330840796124297321798974588885413014066532970540334572820737120715066286282941012490486258464707891086778468649869051188300613558340162597450418524639336410819471237933625955029380678034985804707028109365044315019090254786437467310021092601874341899175593514227758039096947839386284159235609894245424175935533320787836255977534165938859235087299413817342409700616528868944593643924303240663543914709423351252165231294840056393945908083575667013776641286772085134772209255132460450560470789185085775312215246638090333576864995624350120528367998988314562753141945763959004023020373215206910721053450264935592451035592174074179616866972323544265870149670475794480094959582323377507903264467689441642039497846498695124978526718759791831532075007064441315842104531325265208064256836977810769182138930682757093265817000880053060127330402250276307706208207651764155632656436980325951285003803377899681044314565559325097656197704026319945150112579505001157918924402888771900863247851410171890219134382688693929667324237785337991206550308114009620001312205606653404882210071878469211214090639728494391875441694716356315480011685344546928064435985263799222818349905180768612373153156309110920277364187903250120777326889769356218616456044923423529370133998949154534569535025561470360560797441069804182438120764821656852973134932210747345822945114220038661447139051821154152435166105734189491406122346593581274936318614386958456172595569903192280821989935766601274490402023732696111223909580445209894550609889289862911561850151233739200567727560472026972852956652917158662440754284251116741720547326854248090037238802966473078053866108394082196496677107304549208846186020515980294670257541782522360189685571558508284318718342862212045803636144511295017640981158957914822270190592111090277198876123500571825775709737781549045776021144875281093450975698546042189082951604853775283280388647459309666582921776847271417626971639919117700839307929780198515231695663874726518142636617002442108696354331933441459143604636372487949860207952456041118750776704026364271175011090435081384698418494401719635131555242165157821148764640683585013677271687802555403417713156968963310415535520978751221886067521646976860490431943981406018828512348665836166291994661991043696984900836747549571732398421208134574111910852504640534908717912476883209731188451460651942962717436855277176070002678881669130258118781997388385359412390746322696322408865300683880847422659651464385894071052707001384227253915115178146845479179159475545617463719225274544036078260485585907404571426082565121790058989387831637884428362698275774852466849860201410006080621369221687759121140670053433028584102069549703749157810203371107792881856857496691811043343357348173402313445455247541709416232678044776067247669442840054183198572846763239141498086794612328742270432499096415443659380438559802707767598702625565014657404787800387612674377215792098057613957886609957346430448205549916105382786790216302079823758350595989792218707603725544368261406260780806678262646954112057312932054290043258051664919460260773004989467331326683237631713594845782351457947523316386961200189222208565700609042348304562390736102212471409089873322684080840328659389194513960001054915404013788707630614533367666794342537354731815782423225939756435422943904736316944613449028499098701786056667469616046500581005260368238520396981131335208893564250786714326601223896338184222934041602)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30506011840789780536712618435154432,113021063681,3050424501787622185336264856067,305885979580639835958940164,114094019077,295005647186089369313841670,253900692985116129179111944,241814238730091270764696073,461828554846790343225610762,1822468994867658184605565194763,3723878399419406482655862362636,2466199027616526871086307971599,295005647150034184015811088,356648170878889568489378323,307104349844871064906371605,34831632655246777520663,3050424501049698372594478256666,111949287963,2466271563903663596975080739356,285340734711801393967174174,301057360662648111433388575,454574999821002989960434214,29856974723800339718409370964759079,379620269776376397172642344,1747775316915505365225059051482657567085103,37192743583977506771505,696981374102783361978372380764608531010099,114096771636,2436495720376259463439580762677,33649779844097590301241,36601258895891119215163,23909718829193849737789,383168100815253521239532163320635263188547134939370046,33059484033738884518464,288967363785980987213877826,3773371812585659403318149386824,32321614270791040504397,3763492480381300700669818606159,25962752079892577412450068075024976,37191554706249824997970,3763492480676610709047746138709,37486702611429177889367,470287197922664710911758937,459410703171527897864082011,295012731564574974148907613,3723878398533872701722326569566,680637185043761743939122031412482794525279,30506011840789780536690616122511968,304684728561435151883965025,2466254644255463713359843562082,307100218765177398898987620,307100218765186194992009829,2515784337298990760408751542886,2377133843235266734448454931047,308312538803685196372644456,278085998932265919352672873,270832296512713941433979498,2466258271770918555125734707819,307100218765186210024395372,290175257038349017329701485,2278080503696078498078355624558,2387030108518604211642667373169,2466254644255463845301238895219,30108185147923100734068,32174472685761461817973,33945143970446965805686,34535655962384952005239,31583672463447323906680,29517817253581004345977,36750039967126250623610,31436639013189729227387,340930363327552033328271996,319167042135229309839872637,355439244482743809409618558,285340291935918021595533951,233350725623694065024930432,372364058473490014717514369,379621450313938522672108162,308303240906033340366492291,279289906697023172663087748,2971186666981249111185874326149,3109856503562975099229216084615,493256788495342665231176328,493257378863210619048628873,4090253029095270880087980479115,4209143638755366494641562391181,115168219790,113023029903,475123491568991181428036241,484794307758040261008233107,489619974782594029768020629,282921702282790829672108695,282921702282790825914012312,282921702282790833967075993,282921702282790828598366874,282921702282790826450883227,34536340610692238283422,30255578934535570723489,34682797512225863111330,33059700232912230159013,33059411971749752869544,33059700202125904581291,454574852247070182097588909,4169536812676645655879899419310,18662035465722109012355287631270576,2218598927401625110102433796788,24795342688717003559610,2218644866582770466011073876671,454588134028921648417870528,2525695107773648276458404778693,763345239154424281661693725914047674535341554433790663,34240472021809630515913,20447046011897116604632826269274827,308312981777792936201654988,3763492480381300689674971222733,37192960029468036305615,167502525477800362327216208234809529042,155537850744685114734466056068078244564,20852614922617408839291871359668949,302267467019816075650634457,2416739461273719753907621892828,27156778182317086839518,20852813059522141571217234651484895,170823972696181420142494447041606849252,1881891329073773311748234580710,2436525944407211570107343934183,303476393019605481078002408,2416739461273719729718365950697,2436488466673677744489534296812,28337333651061303841517,166173297343346817027320409715485774574,696981374102783355927101626065837685740271,20852813049848373813026769561686768,277154422952952319775224271699651990260,250569863037254002317148130494045098741,37191446432920582394615,91546620664,279811905220486822755186768686405522170,253227345304788505297110627480798630651,212794558696989165732795132,277153449228916991009379161167478526718,24339961177118137820708011818652417,460609592719251970575700738,460619480228118677377422083,10385851615280202687426567234556677,3763492480381300674281539539721,10385831797359241744817104956592907,680636517184281176642360187802761217315597,36601637270827585770255,37191933081186291553041,24795162489736195117842,33649887725956128477974,305890702469599640033039127,95841587992,25476925039348068935303420514898713,26043881727984345999176293940335391,3050424501049698372588841571105,2069121502376488532258625379062502541660976,2307797110301061415532424598322,2436553755900015493231129432883,2297837972314715717163786212148,158196306419290307595080213536124703545,37045314008291889779515,28337495925805704811325,2297896001934901052658784932672,295012731672674566862410561,25475914766627096899847911732515650,75529227005228871135702049142757231277619619600500240580481862,1285058432274129669936657391041424680555342,1312286338539837432074047608945178068554576,299849025210844260129280851,1350403942564537833399225782042702287704916,164178806342279935844150966221425087318,20122596786517113258000764537803611,24096770406033785638477357816877923,36455018197933184127845,1285060426603059700621434340163621928047463,298637737613475652794585961,34831632655242214118251,2436495720228595419067758449516,1339506269843228550109280225200330029142899,18662035482645004055269689734992756,295010370201167567220511606,276876482834883922386097017,27156489905753658495868,25962752021863400093072132722430845,696981373615926269470915442552304879702913,10142403264407387126731452154549122,295009779833293012843762563,37192905966481298559877,696981374102783355926363648201103472464774,85080734113695610434880810926968804232,85080734133492979066594167933251490702,2416720116099134423836301366159,2268172147088005049414071227283,259947093583189105867264917,2476177510334664067738701992854,24015403004543931401038843736167319,3050424501049752422387882267544,31288488311733822854042,380830377250577804051321757,2287990063768852693607158780831,1238086335986491268133580739488,34481304692310739782954165007094690,301058541308287839143498660,229723062631075845329589157,301050571432054504695731110,36602375944750834127784,2436487257009826217531498337194,3892234614885201898028365321132,85080734143402544010713867017989526449,3763492480676610735434146157490,3050424501049698372593137062836,3050424501049698372587767829429,388084079850297963568534458,85080734083981415483268999769270227901,3423140386208715711,24989127097901136785827552086332352,37193104124837518545858,85080571794990405781694210867874370503,2466267943767771282517838009289,17525824341162468728607610947965900,261155133526676654541411278,222466703393909317098968016,20203587756301701877242603798270929,2386999880797222384549306307539,31288920883831541240789,233349840089919731243094998,24340010752750362402902629859857368,23203690676168195185877944975692762,3763492480381408725489834431451,696975391846130435672271264922239427548125,2227012519653604516969650643044061765899230,2377133843235320777643983377375,36602447894566155883490,28336937211149866537956,295009779797257610433041382,270822407868680621777785832,24989127097901136677734560738087913,301058836456188616423281642,577178715886279451109385750502753301631980,276872497851704879334331373,36749337333015270101998,36749391391605303514095,301058097721653175725036528,307100218765177398093681649,2218584419258772070832314258419,2218584419406346019014278255604,44214974365898902536844484252674918008472383722486,308303093242002159461766135,1747775317402065271117677949745274446713855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 820561943660961361087233370201526616626431076773401786962259356233814425863763073355578855381792974283437492752574077547089881254847660898327511402758417697696021040009637756058399254518373528704944396970793746036671560746283164965317878973057474703792359513413484453997464157008474141013820656740861340962649346972639134917183663571244152764958626103872526661643330976867760450065746776547411508897803840964339399287953887646914274912616031643067788455917832960188383933104272272717697986822140813254795616137687955251283850464067615110860023880358952722504061706939088422304672117565847287901776616765140971017901758235625079306759969422553096714881856968960162607833252210083241178989433007187589209265788242535006318729745614257363288035400941045283816626104228714705354858623450989639060422870549414010755039303016384525179424453015893468464125595952423072125975525112746388856350060259334139251675072716422641662025864030995531317116669199387698119613407888243729799878562993222548619269041474962801312814209427313536478815868852097483615754604006715701749971448085164006576673957126551533723715842800001081205355192908474821194293043790501623496160458574817561847417311051756230330716262385710572528563371381107646551215376304772049655112734798511711750596208661039622972849583921526898072295660882760671839909679095515515110718205454856128809220035969885026321620096426044941170820956397283285028654486292256209016990965425937429757094918500448159630459159272453729430015393689816315137055442402359316387473449558132489318421640806819997935148633158793800246580301864366750350778963476918023550665705214164232316220139624335751497495720963996985043392169929930561080599140509062530748314805811349958701425841412519092989541246605357510210268923232102971666952099687030961580726071312188168900835639309917960534839288451625902269681039613185031728709242573500805549192242456181788502996172693792844715530282327622736290150374556712318367981411190877728141243301230043239949645694962907136484675918398529746833608268691781576367926131144112164923327383863619907293357064479801566120682641796530175590069757065152356726338525598085021216635202263915136507196831132297726089402291859033724369278169016719710162659633459598726706401262923945549750223935079827966118126607693938424124021062936060106020468964713424393087066292671536567296491777646541387185409088345960709220744641340819695357404842096576880581453462829702485004474638320576181736997086984741512561045362974001749402584410339110988380291899913705971954595703041746020374738068996051523409587622321068845444177458987917768906943871814284600059996277578898292246655867376998102270627068300323872694463997466884609224225842810342340335348752092168707073439985179903731324939956574161679150251253688225206828423655114283995856646097336890875590162913139988466013258763452377514962666195059475647579251447147228078454412737960286436994829563522676536105528856127395849772762831362721105685885896696278433164901470851272334135643323462957732767463539044961203837521278583873590162860788391033016403999434429922342819946443238738873045654071647024503547108600782246907665566592882072728714099318066038642160443671330385027290880397210112865477058053939120151219466355525312072496712293013930975570660645971499409860696190521685887915164762259976841551645178051098136423952445808355716015336958323633430378644292642791809543805937201703799153987569268076966536529081482847795222818069786927785566702621140201731871714696865133414021158913062649553252275166846834068737619326427668551932425491019103655475930060550830799975801807935688703420764696592823926144185165595266888175504360178151285429525576627235480503389697994561909727817384401379088864802072681569730356442803396489184995116282778136938472583149358488110091264533647919714388693223822192572918664271786606385447426083709907006064419353431777899996481473249756879563950678737718)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1355848464654430051053393725353941399507970,1339509593156626775791464151627581468185603,3050387024349290319090063021062,203121970107112593835693065,262368634679266714182947850,36306507388855183971340,301058097577487400984384526,302264220284781517201019923,238184952586128548187149332,165507790899619914852311614988580197399,25962742176372263129407868882031641,2099763938661282206735015777307,31288416254140858668063,1742394604828461926033329764587769622434848,25680714304861597832226,20203716511738227131250996690031652,2466258271032868549236211323942,165508034338064849650767211257847092266,301057360662648111432373291,256318840042486368486102060,85080490189924980418096507144166085677,282916093842033505268503598,296215310875440560202355761,295005647204103770776638514,3723878398533872664338930373687,232138552528373193413137466,34978125583382422361148,34387757689040325973053,3179184781248305345582339822655,1328614575402378063219024355055203444069441,33832128924828120125821589575046213,270822407382291869539669065,270830672082147017692714058,2069065681615862216261681204250643147428940,275656338476170452218156110,90989450219101623578782623780462763403619007992913,3763492480380742148762907874386,36601078573765005841498,2268149173217337386396398687324,243021246520722781740602464,2297850062753755709945628726371,253908023169185270478725872963636597863,1911609144309572031850236908648,769333011451739296626751036075685643966525132191995294,3723878398533818590357076350368,20284826335851861729320266833139105,85080734083975374691255843334925358498,15416473566350498960768513977292197,37192960029470452225447,304682366567314857699317160,304685908918776304996717993,37488324008449295553965,307104349556640688754136496,28337225582264580740530,281713662015006717988836788,29518339688731844580789,33649113238778796217782,459410703171512495842432439,20041358196079093730944665363944888,297430878387744801109087673,151133585935835589569189306,459410555597586292834473403,372357417537512892522468796,459410703171527889005483455,279289021235282238562309568,233347625940143951204357569,1267801730861713414372449490370,156867484408463094474689622925833672131,2446459694656197445091262076356,1238086335987229865071686882757,3050430545678850488933465331142,3050430545678742395942117086663,165508034338067275619874577063129126344,1267792054142494204109090362827,85080896363065285472934564519535351244,11463938880508502269060032397339012216216622541,236630168396478300087043061359214990798,70456386216586847059251190246918002127,59819560017913150879960194246011721171,83085512351595613066579389929799947732,93181791801851533230707890896156936105187095877077,15165187374844729088185377777553111263779952086,696978714916070380360382073191302124803544,28042347963452552648154,84415146312492507355898273542662559197,281713808976379604833342943,24340129601038615233457584094713313,696982703574088819461061451322748981089762,1355833840712111830275394865914060337059299,249913362864872139486688504369450325476,430393531643407235837728231,297424236695074984881853930,25962752021863695295038106232690155,28336937351888429028845,372367009952535204732900847,2416740668871193653455987447280,1328615239854017642437744540570442821277171,1822466577016127052733388953076,148891142481907081130438997451664791031,2525695107773648283055474546168,308304569071606643158717945,51629137969072777556772108004797440084386960086555905355683327]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9532657135046964503767052913326220777914587998918007324636941588613835631309042091518740336103173160293256749775150424632824691359150986930205622973236993768930572202733515671403892702177199156679829148899377744175617710499311272418103406346369890650095060963367200065206180359588439088863980706365978449629892790221462902715720540266430599356113397886751027463720938349484816291900219289988197332588765935436211731530287488275134295907987518720413809532708601468410852914883282799496434711590167575515899441676173852720039517131461098818017497535079970145559931806472006215276794625022523887933754520928917464107501315589543484339077539221549260553801259137881863345062665173862273533516916481017086323940465337952200077134248745577428706341326033095845849299606088497917246948520888884266296080243037600453153903900224304513484773844377429466954915922458064877724717606720905338346339988474787165618767785243641722333636054974528652365880113173563031484452803819522564347091143233077023707766131563516065995822010202489885201082220605475021143548953878852937309107837161256554918573971153806524963154721068676512878243775191132229639541767000607848163080781868494842747023363356742171477141222164590242186956719244045015820925510557980532968914774734011963534466728854981018800319986981443341474103596639787316162649800044771847887613569470483381503446132565302026927174463851353860462118075751270988843355931740337014151451315025327988550759810151610181686487586388413389778177000840715940716955757674537743537523509256188860838677006079528008692950114806323505719850228624368500332687138131245138343276079171632376565644583361586237999529555482579026664905556392189713815821503394076925566811078879078908413491751552246189665421869610986891569056528986542679112056375320693093815571073845864373559496671070751995990095707433145040823336266068791257595132304622416686853635797112154826769979031653970897987701358596400522445726867546884937305560161505200869692552345976738753292613382705411172210162871017711520378984485663897863267123943366951929909763768179916311386945208977138839720675151563283529753487028417865131830380105032421780333612751534065368597566277812993465875944839833030655261974435873687883592940353465465611159960926368940705658928777517283110426090182925982224197080206631395075835785044661320307037471825755357885811677121824044166916809183581388350881257897854224232003430457059227520655202631286025404661778337643926266432694068028080240528475713963271652979653775168496411087297802679897177981183319923300892745658175230201809467174393626381042636457649475121312629800904215822800773281987844887298597107608434055441529264934116532640293549076300407226565559504566241457363812773950034486560656915175580663636612513503196560044517681240358987578142068387300680532308389656026827878679512796577561938380657995934295550915634883307728577024534902200421314210918749570486583238649127473973487315119498031078477024782329404623064169870242371501183278082725742146759121243678606375925421640395189646412780638571311756674842873361332141893317667096372835812883222704056920061011734066936362878993676709328906256611211136552134716013446028361585653800224143190518396713877121325351571655929330968362065655592058872804802528361619509771757421650)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [268410017024282097609381386,37340209683300512241164,2495915633631286009389040670222,3050424501787622185336264332818,307100217071619417765320211,36601799341020408354325,37487243104964090762782,24502408684908899884795727566804511,3773394791769709966293831423526,297422760703314519340652078,165508845664166818332801149649414002224,2297839181240535336186712069681,10385851605610567035968202602878515,279289021235262444668556853,459410260377623521054332473,276871169560024183193867834,148891548189517856869650852836988163643,31073909396492041102154636983473724,461828554846766162560095806,301050571432061099081242175,301049538324314381729175104,3109815400085126236027799541315,3050387024349236269293706843717,310731276337042729928234566,295010370147117773816501832,233349692191672781339006540,2436499347153718307328715691597,1219639801461725568618362338677072339277391,4011196540835937745350584047185,4040907103255643448901519152722,3922064859484246942511203227219,4050810622093069914147356022356,18243686632785183631301331182840001929073071702,31886166436622197328287637802227287,1219642459917756752531955574270348377593432,9991414486126762988577899677854356640821876315,430406665797251917004543580,30993740473301988494159119545898589,308303093241988962637878880,3050483746679162977228255041121,9991392703402495216107856816504548772945270370,25962752079892577376419072032872035,32765309057824266589797,233349840089919732853708390,297429254335577019732661865,2466273990020326920764349257322,1822468994720084232015351912044,32210684955213952749725834528626288,162184315222353895374032518914072778354,3549170796561995381,27156904261108635735671,31879288760580645820025,304685908918637762236651131,25962752079892577376412467714365052,1208826539343171935518875293334841816454789,1219635812803667509385745964069121574442634,299849025210910246934713999,37635645818847963879056,81853726614363273411993065526755328489661706737298,20852842771290977060072776491046550,36601366995456180786850,1219698292848829198718572218187250792404647,1663987281216199845507476788906,1399410589551860113581022616954341965174447,304671740017608549830661808,270824178756111695747913400,10304662541230549940045854631139002,85080734143402544896157597950016788159,30830530399284500387288126004827853,20203498587137155515520847944095448,36749301304219057395417,20203498587137155335376862849275630,3050424501049752415786249098991,20203617472908306842134669341759222,2307781390870665064049204205303,939963325915015088207661197750950611470280885160515320,37486918606071883732734,24794856121816231614207,307101251800879732458788608,249913362488538367544040993772942071554,3783299521305122723869572929284,297423793973223808626890501,297422760919513692418053895,162183666145628870042725544627421124364,2456294297195490198988742465294,84046336040184457571495168404220382091097624549140,233350430385732287898359575,35126762546024131368730,28337225650434301663003,27747164064665387046685,37339687186570310457118,36601799376204780443423,28485069849815329576736,36750166096499361027873,19148862842829967587218190985336610,308307963849053923833485091,221258367852090647583954724,20203617472908307652782596899739429,18662035482651498065830154337261350,2198842669479695075289219241767,1881891329073755308344841180969,10385802025136883935279261779662634,10385831787685474004658636735682347,1399406600569848111370326503216258894272300,7302192384999163925776390898784045,10304583290099183026836451752187694,10142413171556249846133802480867119,10385831759877228674463770556143409,85080409535653122159773757137777596210,85080896432375420562882314982115383091,11106990807162803034558629660545059912825182005,11062422006472276095083757895662811807172532022,2466261898843615398183444682552,1257898212762012445133373871930,165507060623906447930478862236442957628,155537850705054106449283512050666968894,10385792168765562006875540051236672,1339500285152785550094321529991912241502018,85080734004689179900673186410368112453,10750178883986394263265577898340877284183906120,10884026937243897532069148304969246812118619985,2069065681615862216261681258320236619077465,307100217071628213858342746,270824178756111695747913564,31288488529444641347422,5689293993789362448819266117912007510671877800424790562657,165507060425827577097703070830127224675,204721720537269124732930629143092696936,1219635813290950449634035881437022401009515,1355833838197013810051147613414158974850925,308312391463996776758843246,210375525024800368884127599,270824177747237209496000368,1399410589551860114792014652062410944288626,1267801731894731082500184086392,2169092208967068050114128484217,301051014171944261736044411,307103759981399656179079037,1219700288800421282439294010714679290107774,85080409585223917352839868929964545920,30994037639364643941928268862429057,270821817014423907131365250,75531580927359107111470339749834530282552173145838664204556163,3109852884902137712962876282756,1274166071839849634809749730167804522403717,90989360983449733736299119435427108526075776341899,760352449087431396242640562064949811592174909124515727,3723878398533872721526152501137,2525657627235740884918936082322,10214961001215988089288565789761305269494618004,1911609144309572031849968474007,422945898193604333879428431640995435599954886994035728824927688691,10214961001215501301544885543207285374526953464,170825352048583646245404213752563341306,6302382017585926963785992860934922289542675764251150686206,30912293922237323728173482525497343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4397245900922160017369094216126500426528032333355517302653583525782820833381205854993983390569414652237911611480348796332567905839980534857760092987872978406651072949962326388755309097773309824025886165829831665093581612125113223294041309407240771725813734877402000609694533242226331094720317732145642478291700757097442180770886011708887996728888353860887270603237712971808080278518726366114385723555515986564884859055457209536559660690315573817914710942487386807553809796646369817038434792269772678161149832948074787205649228214152466083975385518467181482669655028114886966750073668091679900839822673227394758840503206280660599242613823143033742572318262632987979146030241758668756089470506959102970190763701727437123914280741312794266603416406969250357028438235852226823524642956889213728474827259008318340139174008115780874872677443568884758363770999603658226224061794424751352322662498454698927622051918421020100103099189655635456828864620708047857332762012965642889863177890172653581925386123140513681749494744717624956511349737403438990254840656036539385321903185279182720165520394879743586711654760886845119118212165810587980300994145402615600801296269026992037460128895383073662704480893314246190502327809076711343700181100615146422704054102616613622596420970339085288315171002830473974301029177029080166324911030983195040054143977600217068758603438553583749354770510588512681974987607158277556692304242667070398502517899775466129831368595379328006903182962364002753263616802075586422547194137479233070305275146194110240970497970776857041971630282979397536290579845844959598972067030202189245910137759211358569879184872428221248524481741708577448539436604193622468222596982453057310004758838561160625258703860058652465204773588129136959500742180154993167779730422527688074639871627708191272800320708538226128371126283721491417132315733945730309788473385752320969116104000127972303130502895709736937462370179611669085297154205577958347231382015329539435781768285229516291739220814299613903908135333000461939914463780930502785592494549800200640555245014362763625106280187544968766211111479439159863494914734573070965539053671369378597724594444589655250633994342304039494160614296544801228377086271997710499145223254098055777649613243922018024475312334723056540674355988854845565303912765086930655105824248091501060169412412564583386265579264166406727043952955744410858648998730158152528384659914735117644696533430634855569913544044216635980955928279242216664236531286433576531631386244908234022187110776271161818176983511334334682529569383567528792281145042253730546768259506456209775297130367895094248339965409798541099421968081157583581571245451307655996644285595430713740184416017844681906633538024130631423590223723911247177414626550916495825237452314080798582554226717833532731169624027451009871178047122664992094429973944548613452146169416494157202062001721623160575433300231158305069214348661366454204964485691157712962442045980578496672392667977458986831487476922873297379684968622366584357153118471495786896353841753272527272198777846112701835817208855572663656270430590845556591294554288451597527147910470798163687277298371288919674826396434801071595329474092573795120130559665851387464551219516368007646478822416032395148268926495843162031896761498330272630429478382502954467192824669300904658865683960241906023361074039874006517970366991471864249423285125765572299368057564928326516767499404596418326857226713419096383022125871103023134507368997678737385777866122142409633711502660051872200000155490353001072808261080301041599764677696578389445069083575709914201473832)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10214961015172395257287711134606906556708558920,9991735757215710572579885560824861949812545688,232139438260303713386567839,253233511751544623474983363289999120562,19064721201288023917016468219663607411481793796462875097560904281134841521790141241711,6302331123711644674101222446220828954306684995615227025821,10385851615281973592885236000528798,2515784337299044803604279990687,304684285605361614123309472,1990845768713845480738013845921,295005647204103772118817186,19797929666754311359293723655838115,1990830050464581201713596864932,2367221859996695764190116354470,170826244504357873848520233617451686314,299839284158931855453133229,307103759549111285078333872,10884026937243897532080031589239174628882160051,51629064415277877963598145125437501904799989782178564725447148,164843095772086630362388716330688977390,1633520199123306331118417711727943976360434,1633520203991203492749241836497716188191221,259947093583189105867463158,270821817014423907130972663,20122418451814796624212279523318264,760346967564120020009654402693899797510376704762190330,166173459780896683451999504693614680571,222469359995307095705197052,2297839181240535336194228263421,162184396411408589521477348556355541502,33798110513576194251263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 132485183108479227993130534898067952145018413858380400851044519239554474609978935460700447556000965446132284493291385747679761566373352685035199424843761103913837563447225886782529731100091019793340737083227370143559993324769618878880658960149915248770500546842702557114060452436399823821526110050567179769005409938522665774214322121964450632739770701585094231403978735708080922154391226041867671499151881570693695142500282093843778496291034249268774361839459411982113305041906587702624950772030399719865806585696574910372412221838690440428094334458830119547472249561849458073595008604017528993120279727523135425841487894865818952638018357757414011975104474217982600435989675436832981272477660467027927451524297929358913093538282124418695175824064020416938295667533883073442199439738049933255934490551829644055714853475375220264270782697253221362722655780612701511691792427814338855294580421252688985116231640396801581600545378244822162349422081671480731710571386066768277029335796469287929502988746543786342887360706540898525495148630969354024913797667517939959458842213500082601431199276676733654363924840291271878781416997496864263529395928168769314161267549616006838341937094556104113793626879046428243477416449368990930394429932430060080259352071038542695481463413851437263970636709821961557860098785893828296110129184521979843005486252464696677106857180900695063296708785331363922339320637449732726991151112667614752168410110425643541711902022654422445350749511582710414300178232420083201763495301089034568555403965927942861862564757279695619281309461262673731077365767616078360445970689324364657805492047689965033603623478739789155059072834630269891160327789935364868100137956955520570137482301680264157145058865800671040133376331743582175366664987970497894293428675341138312981045919919829870136291006966770997554168271097283571463640887674405745387579674759109760441151062761890593881671115336972065477951176238094432490417955892115596684163927590922226709251581896091207658213305257987623428663652034961334845061191451270841388586646106241182157133860950141654069966182575437695112669382837801215025647944906491664705176339970588941707233548514660089588694791291002022916933573111170655038783445431015127401869190905203689096773019756990872098987815054219800416227477942279134724903043384858716871150099321573441878631069794337619724701087781419529113759557503061463461562136851924367604277434423678890482134047523496963332080288402585655115061082294594880530879686448191513410776563453976529793674431758045250068807172849632264105225559611170324942291057572958702258636700160514201876401990054031537119272459981400731129383810504270969680029506381531725318312673797955428472143247069555104044534966963318335546996414542625765044972594974219591664530554768401166105992887319496997899212682575378899935557037139990744958775194104741284603033807829804344598397392260793924612938679750112570263489)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6253291268232508172060714952493857343538343618070367443464,6302376025793518711862518032437234941331972844967907727882,11329998275099412984201713799207994045987035670,307100218765183995163449880,10527198677188047871350914757926724000526899748,401548915213668440726278451982724019510367878471162592827788401192,20203617472908306842110474717239857,256317954436414716794018355,165508034288480754796864755197587659341,15416473547005324375427447540620040,696981373615975810048128034555024592477004,257528946796050267701943124,9991256582478898403744312281858065921019616086,270827720530973847981824857,2525695110135119783458046679898,24340010752750362510993420037790569,275659882034625199570983894,769322778174762315229093509505650218914832193215175641,270824178756166681798417370,1257898212318335824243342089179,204710523389291458094909532870942694365,25556955328969462736430255114951646,2416739461273719729719708130272,18824027328157957710566546867756001,3464772800412413787488792441572681844527246002760399518162930198027237,760352449087431389593255090577729999708765184081271795,1383059089332975749954033274774340098235385,1882541481608969668895731869238313320236677954565224954222138931978300162126650367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 29068745253968405585332422585134188457131416804683841844236223584912365549018679371709785625871717585718293919217256972104989308489777428499580616615294906131013174352960216295355280647636496583559627011865628525477134155558939887067368036683024016761672553214640819196747223661217882514454782553576582537282527741257996006065416066311662904723469305885793436032310352138961881757106614294476212121536714567749764181413072494611655929880878004242803739048961242088976569596691714006731176118684336832815219272994980041861729047327612349823335752757008181849046494148612986565865901784152881194008290277960237389851217307350994781262122049810221332375117251742146378389435317138058430260506188326299205187229031677645769827693003246373478006858663797006554556357275520086970744616791365119647455433813161390611602550101973519766070279967636205262479574904329951764713507438400236529478340887324563479263346503906062529128290486847977449760336253655048520779598951915264722602504873846679963453124891196534277883895923333194450578889488266374920665735949883207112322672697168600547947148198458018679117424083045175175462472345919655921574178581140620861153792408644138041591342090354232794363983819247593743178380949443845628335919143780259044898408153864443482707295860041269616343548803917635159041601417121422161448044857089603710134090798610606808336835203006109286341595212834907496002996048288607735199074537154263359579813066562598532397132669757453242426940980566395787324557355585354538650609524138986809259997500797630675585715694869087114405374372758957595420460615712476235340341651789811902684901232039297060650439213127519771163989756450188813315821512902932408358508653414249153412493346363678258878666720026246707637634156922830776988728484995464819986815925560450935747816280304163641196767883342369552813725119371008983412148434305359401081402897308882226397655451025346192978189503797451740335010063993301636391795554560297378860649967146413739941343968336061920040728721755208967818602351496217663566897051227554424960148283641628713741936512344846121391141314624886773113932745920652356205045633866933020688711985154532342089047207079680782931899394482674234537765074590561086192534774613192111721461958118562913086531604676964094475832665635539187122331420730349395707790156813853792919837261029007190922378548084893064349986127622289267479609478546089278697413349677751204675281195203263769194098217617397599725141755245469301224951973379975288064282631898046850373499951748008948740892501103992006728875794134999438537774982800948432494654814638792403383313126620779591289483998033775361731731799768125939178720542395270705545369784241557581822494787639594459589520266791220372796822703743634009226346421734148111135092190082424266523258663082582176719969354937987099873205187341846774456833802196925293494558488736373021623941816937109365897099327968266986460670290044528579204206806573362941945554956589570979396799578336)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2297839181092961383599183141895,1257883703437594990024479644690,18824027328157957710540156440845331,3783299521305122776650426031135,5709682303027043301730011855023843929941482530,1306838495002627783661404677102453683690533,228897690748199089324819824114635331171929360448101675765576467281830550609049,742390227920115771157917863915616119888110542595824809,93911471945161415433238939287457183631908409875702,84415389364680805607074517873792261368,37634672962157171809530,222469359995293901565762811,301058836564314606005329150,17039446328262478748656704012184616183400799488,25070088303933818263084100803042561,307104350853677379291716866,10385831787681637027841510403775747,1677052415985262292097239069823013471296774,249915472592070192913027476649657441545,37191446432922193009931,1328614575402259205255085142789941920668940,280497946928776286155480334,297423793991242609478180111,270822702007711314342681872,2047347418577496177410013833326671870893331,2069065681615862216261681366424219862048020,19797890041791246993900453969009941,164842446061467382567094106761662471469,2297850062605929531583268166958,2139393737577238715814478748977,148889763337484828175122665521602895158,279289906697023172663287096,279290349526967332749221177,2287946543324916370087401495871,166173459780907564964967657078699662660,3169272797271774568964466187593,1198462576239126330816802364747,9219876341950002712525980674395161955936046458482236530001,1257893368645937763517066943827,276872497851709278186151252,2268149173217463502580470619478,301058541002038669656857943,1263277035205884255568450698818181525413208,1911609144309554017451727428953,295012731564574960190135643,33832327020622881016240913838120284,268413411801705195739520349,19960000754931576289883107172818273,379621450331966111025306981,1990840932863155212413169180008,18175019942284445734178529555258733,151547651352256277704899360948865113457,3464772798604731183124226718560726973666770536983308440396792537193977,281709381649680333206658554,3289495296453820266086252668143631720252668397982849534566194813607423]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 113274809681160210694010174721175538685169827660952969461120630234301233830828591019811448363220745741304416034106978994375321657464311453777316622859858385693066065747057414521995005453461958266930317106120026459988407155914432441257409145274901515671290801870912917996220345223696369176084009399109684892941544819369724139671448488085463175102076639138413766882517035132671160208896387732114429541202609432033452026596332503467137695565535594649626686409708721912851768958496104407828738318261981930284017616592311844337769529591252126842038593973252948845283492300956525785940414700519914423920520339436804575229470628524297021207427847762551248046806962245325106557925276040843002035186097059237938544694052350897734534870438072837239606327997956040454097495497126724283503859654638115140712636609614797488161625405834034077533964761076243378048485895622645997015325208802241345935044577901962900919964875438119261885957361674353381756158817840573174886549698633512696726428694838821035819958906034390578483888870436405108866937321745490829411987763267743697907081248161866237431153959215466211478613562966308908399168680127536816348823834326034460360253394505217011661678905013801537734050438185673972841678034313935755490367941750837169066390505739084137458748826880418022138827718538069596289536805963487265632207299113246499027278445068491831639672689651777288427179799839730348914240373428105150245532075884697928242964726641476777999485484051315867415922047329118333787795653112487250574128460745869591097015457786174640010446866870289396750556058000237107459911401094548033361913295715835324456418084764256198599231468402011520208285969076080559914339513009443430699790313095449958587835300644509796593788990323858407886712090570897290377378892968645085202866100597845497637867308393139141867052318730078316855985510009139918199050617874076032087307126728925767171887595413228648436235153263020821405880954997732892867555432243166073127237894389687068554971391058221270682183760371788459995134611703134108105655918036573870006440036279640044086874312707263758350865649351650829720865105136393209831392641503866653315162426576109465618889199626085436807513773655276013461764352287309041328236826552280354167186069244902142112056084007329194795615611480995034814481664226117192134088293825572272064985197154488485247830840345380558571965235416979232980769112952479741965502493318995336398854817587516843229456945147626109667756802266800654682217862899577297884917471082263248327237567042782433772277618465085860182269050230964625083964299406283789796471119218704977008563522474832499970450242332715566075669379405859305328198182797756231284162614908775260709928508166621053419783298657741232128388235815027889990166256529468585238362115185665629321310846477016884216101280156565536778404654111572452080845327467350387842619808592228813295757308864085666769721946535656532395162098500018915109619548135946507443487155825387220494152951045208262296825397465286638762958874747181567684527127230358545378120337298141773272572755485509282729167240322380044134613366293809444309845382323486826365166628053082730444)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [33502710378242754944522,51629088884306812599585438669962999985850226469928143135612658,1257893376615039338133457247988,25962682755250377431154673724071669,372367009952535209028394744,516750303606391886858765074976139942794268876285790402458327752449,37192960029470448066307,275661653156333624854224644,34535655960183508999941,304677201370999989695061766,489648015238761931805433611,494483718517220448504258316,282916093842033504995942160,304684728561435151879806739,2495915633631286009384742067988,3931968378322015716519266918165,1306838495002627783660961901197088123166487,163510703383652418382148109888631775002,3763492480381300654498920668964,15659694097567212688447393966235434,3109777922941762106782305296174,18174049280013524910199632086310703,493274792805828568084127536,473931979691994501288828721,470305202233150613764710194,493274792877886163195928373,478767683042510613099454262,3892354301345483072300735438647,148883353224433887244878010851344949050,148883677812319442459611589875015786299,9220163687421766004819485935521358641700167494502946479934,2495977296375096620244014636865,297424236713100378507419458,10385792149422749001145461331369809,3050356800613450082207563685740,75110144357079076757814538012160073582,14318298074540114236015628388074977038682595183,148882136220412363314424667842948505457,4576211408288325491,760352449087366055381402735787861289791314315032141687,36749391376205698670460,33797732176031713468286,170826487982404799021120924921183084415,308310325320554326405619584,301058836402119036642303873,379611415068972046080712578,10385792185696278973728732050399107,10304612958345951031786379854618500,85080734054259980406329507454762229637,85079273245348761317871070309357363078,137394892387804252629210441093038106893413123923848,301058836456188620181381001,301057655846588686485725066,3050356800170584100454366060428,153552027870888401300791181,26043228021892487421968038851878799,696973394109864600422990007352034413649810,10304583255039596334212659381968792,30505942512520507894598563736067993,10385831793726266125914656277307290,85080734083981415483323042964798676891,152879394535203983199877190949582938014,1822460533715320677872888356767,13203641920893782702312004390577990345501220772,3783299521305122719464814518182,104510035373382395821664052612957919237990045491118,34535655960184314306484,33946044791536365871031,36454801954769975910330,2218646079346179488488421859259,939932629295429610085991680377065782638534232564178882,34536340610692238286789,2466254644255463847505362427846,19797850389019197752963990616547274,3169280050826692269940902633421,305893211515054832913227727,10385831735697826784412456428412881,85080896392775852466333774888106893270,41525139102537509211536243821622077896085006818928307325215494724422606814,939932630410777235447944629628172397330914992896221153,2317700630615416612099590201314,9817805417297810922429209673670629,3109815400085126236027799707622,148881324864598632881370339122983903208,3644650234838872595242509934570,134468142065270060496454325106149512511230000766957,301056475128840801427136495,20203558051786421936556794337828848,1219700288475833389630081457494513012449267,71783180135056067456534819369097535477,1339500287100065257281356803663317565448182,692809047009920376039687060223812075782496169829356008537415131129,6302364048420530464682163738852561936978376995579434016766,1328616569487780437487036204931147578515455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 427390065373502476070440532861101564980319453279548993120453978195881016123671378297075120897363336435277421633392497945347930067491317658161789289203374093066673895487654594697478291585879492606925112042442999413924633866781416651975364501780212721735628522364135451531864815931624920148796296133127674628236905242556285166872413470259380782514756369726934547975752032623707048363780928085943973994498140275808510832597768730121407822301811131671812168864378772379967107264496022189051608413545516413952114382334063026352520108351752819300633931552679179742976593700077965543716610502803615834472300741277673035326210621274329126200987606327361269538310649144905035446440744841819165783882618185781675267049746823439950256866233569316568003213134840333604651362285674713041977546148421402306095195722355855550575928421387167093805849908184820519468469054706049893961956042377709436139332885698193419797724359388587794605713967174739861761676274843492584333896362399817312423301283840388381704371277095273867346245375591073185879284406325795843822171821576447707508669594937946603071813764948421143277138117767847763809050587221335684036626345556145431545463616180300953651832730803499370732877305890871981669575588849855338233353940700772766996496136057863057888657781207507231095300497302668885707091996492508785119004365887661193215050876040745261371394944879728242276633519828090340549227774252942239250348627795627832369399137736194472197002308491238975595790838634653823334630295555278676225297941922019688596962895027378935482566655381700125344829907780924919015175083904682073655376672016885153105560468037398197289673889845514453366022029742154063333470832966609619562673170280672109817366034705318574366852814168658027539689058047971147165600184299097166752367449934152046813515753666374238036286430885042320249570149278640634609371873216244676587642152145612607733051814429236618409970241740228950346817474806133034280668214183431368050296143664111342892812619416570516469808260231642430501181243162426402852990503821190386930156677323914733813052905940592713604316335582780476507371891795029980662295541435709717487964304337374463879737674511494231281457951304905394933033864225394057514913775394154021794029160440180057459560453504886625900191986352852588775097389223465276895331600027869528872257992922533591731740318864299204353319141094761710775841738437194460718910452545470490692690593997850386855875452929618280382794061503205100276119810094779383484820644856955227791594907531859635295375953779824479031001423643390720738031055187891876596263530194811997718247952451929374641392993214561265776397042182256308177468414717243842008029744929798274032396862535078074410509824440802028250647637540366757827268558732234650451677713368258921462955046162596073097013810766755729552094119393932735570281254255808330130295761976022333240705987343026756609401429016358766385996311704398105078236845113243836251128064082989878141793115753345091448360502257476803651103601244126065409986968599485572672876494946721297092158549954609217994521637832179491758444266332846342532350164152526282876855583529425351608598078770325219912751129747326038747564650959063451339930252682427881847042173780736820997306779798568272815603911157159428298258870795042309083210979510393615185896)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [769322778174762315229093529327200466740023309094002751,301056475128840785321009224,297423793991242603572076622,2446464529916591988832194568271,35273525723131891064914,270830819764247585304354903,33059862408675351076959,19148862842830706249638855524229216,11151712112846476792593413095096084874974011489,1339500287343295707735453667184490901938276,277162211427961561520933230434925322381,10214961001215501301546094469026886819228164246,422945697596068016698040411614640246756301415436738991698874409112,17850659869133548515177047356350624,167496845590928366066910446216868700326,25680714168521618989224,270830820106540948193812673,2109704938332592719011907379394,2218648496459570586449060307142,18662035465722109066398482622849223,1383073046551945342150262412694983164305661,6302367041576195945153625051869892073028689576375069614363,162184396391606391237359939750552674589,76740315617624976857001259651602133353889951597461656472133923,85080896432389933723465926091082080549,84416120056309486946716135049552240936,148889763337484828174942506142808416555,165507466381075934474555168372246454575,1355837164593684895727433540844170016465202,9991414494103023389288190496353792325464138043,169496773020628560216649508632686240062,93181836490454213951817124571663928868570863247683,2218607389882488550693041873220,2287990063768978781201242530117,275661653156300639505391942,34536340610663246635335,1219700288475833389628457999887641135292748,2505861466644367417996347449677,310731423892980938812465486,310731423965091317998461263,310731423965038532850393424,37192905966452840243537,2515783127635121128878562615634,2367224277701481612386088526163,299847992139194518105268564,304684285785505571028771157,2515783128077842986647591854422,1263255766827695813455123735332400299155799,2495973667679122206547114369368,1399409924938080157815483147394946203951449,4129911850349087022102288146779,2367227904921662314042641883484,422939670058043739709721535828290613096716391241434144050788082026,769334107622568767921037019633871916102179927786693037,308307816238953788271698350,6302385011105584984140038183044363569425340988084452631039]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 206816084933853438515475492450301608620177216689743701445152219593673778257632572198517674929187263808562414189575878706026217220783976727236832691300914892016123219303537316396284160584167441979408892828626235405449063226833790286485255420566050068638870321961630660419481289953749704893596509223959468443781529612318095496328196604536155010954886041104286297335691783675238175343400190951388026277146211839258850086677960310404962221699014852269780626455247182980951073414576965682673071984275379200851144217029737802925732831791754783302507212370953799144801077636497009071763311418347068304170544755233110806021587613136509018253321827171415109927947381082946091331643729192815537191639491195235224111786614521013671618298291672910019603318573420481929471064890935598952889432455916607521139008615944210563741792676820982700098937766430241213438239013418416104313929469629490432162496222780282523785526527302350668757325542734081110102692379667906768259788685664262203773372396994103069679279756317826839148151427777027949104838663561520395230792823126302288416429759709017833923217493398132963033398008760041863939139241869421094956634167459314234301740465392183883175054802860866913743253345090488878375076320031827016244940794800935530668165226804644326137857154060694835637461894102906737815804030296283421630474623453529181442898746677374607555052939104600006004090341269357472235856305074274066918386951908855339887580811998149182716260154245471911152902082050745244864871883127568175615495412946183602909056759946366921992774039110501432987602048001684570965571085559227792439827006796905021481129566808744085935132852471960110014205618667631270046810762247452440122076986932235694178761453321290297151894124936135979305966047718077494269158364105131379639452041941612252403395439319580752018396205461029372836902813556834008683031928734375054347417174509096097518899691147507979026665105074719242123317466103810044485954647429769719259888546638577698798055777365538101401555506699385815294882983025336768323036974156120895554992908560912563498726655354545251863179792377167251796286501691323798016886321713599234286090399191837286692520137660023215366648028004252853360991953560944148150778367338153686894259994702171503014382000368558321748782873120049553897540236981636880876623114498669010360864308261718219503828440213075949771436016388022179490353836353187911811049020659233501583713789650982535193950698571953839275865532567667897924898939873563433293793131994565411544501127724002384255443562638377528332619701882821460458916457448038118935070775603829152550722946304317422863303570563530329404537645649629657388215613848974817460725615607579358619999186154444857694644332603511688695586261634484028569644973796700683818231260484689566460076703499945835705248094813234302221549074495016655980120544681922123271143718725775804831032006630622890483269637980847414418145024502758961151536384866597743412259653383415928700901139648334877362968517006903657023069666515811745307452221273882159095616950593932513284206874566522429896261002062995143890075055694430636035950576905957137032937534800101311118896677284)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93912854798257399208939062159354081845182884913696,769322778174762313232736378174623517304064578357207640,19960109668266705729672758682460761,148889763337484828175392929877219877469,270826097397764715659141726,163513218501483310183107592447117501023,9991784763194027127839955893184083771923014240,50825399182829299114165526176282684698563670708424964458947184,9168718792378057743943612610028145,165507466381065050747959701753490842226,1252391325049788955279847540999384099463797,93912542587824619780185318112035856572091416879871,275660765694750343681975040,20203548142221183407536265623511809,93912765595276605086416733469218583055706476684261,93911471945161415189562821954523038411553901028328,6302292198807652940801915008850316357362809742329065677810,6302292198807652869994600636383614285484011648205798384635,232516966694256886024856739832781479537564591609378310526653711022738093024255]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25933443398816576298031744252391697186355337730930673902070859905158288081141674663355057848000949422843537053972904459692275053684663348552454474908468667489689235295884562805387010792806530156191430525910546927084152088552814369495020591852593169775945232612631719982301043294899203591521129331455073804841175457925360291376167927726639059193748886116191902210366841297648102949849735668990991666628934279780261159005995248423930783631052401204317440212959027480144881772505751079207633063948296460387830419523229342584201364607067763947402599784996951176577208503255188060520099559613434226995158430456202962768294115946489395467582125981038150682340723934669659625342699124833504985475113267389665456828591704809671740806314845101122094565152225415668423714332633706158798654866926450660316212590086845651432106226922666018670455834975035377375488669047305833622618516852081849901454764488291597699935820265390753667824880476739492102927630202314486844263451549948014692970369244921089806806928440530590518297363023449789706523910267407832762950708509914263759987662205279540966824865542117067375369582083660714125420518874733464063567001318135195090677563414929438577739194232447779962852987707861208158290781482666546349774915171115010446081821220578271912181555236821281133707391029847669795694584703414329909312785886190091151221346086923017758204601465145221716569566596043267665975549418953085482036859988062738114068538745453363653486633565543715077918373617027855013579633616847407529051449556106701996315144601517931820459844222470413473414270126557872763382546188931747281781439952196886353946270020146304891158781676658784432888176751883678151554521554037961811941078876622778544550095133835944042976498947101969089124490954999362817266395869107630693312337199341052251568238628428837125429631113548439668892906932223402344777689496690740430422348420218975954918603726535876410741451305630511368067944154170008981046447711894850743308195160768866730560876185421969952081343873776662665856891220933201607873730615457041322325485458059858593662510312465313635155782892391714602806657079267492068163543027214337290070062837558924468994111641564200750948167671406229046712299796967727404270997478180260055383956807010394050348129903240506941152867603111306814049371777604799385483293485397329324383886080525753833664833246183178912250878576825177065337221536589526827620304790886517642769418670688609047761775466197998432125288906200776580155902262511545414082485165469941000540463450345450901967216677080808169265468520348186406681334565831084103967549725967070296214051570180177302920377203397566821017791327927421615801462547590970457644185815559235094049872816996326933549451513952548326190388799301061708715108729036493681856343931366091286536827164068455405296202229980124713048438113593352973064842671449417632132240452538327937717383805760461978)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1252387999221035223894449361878062914872369,49820793185950045498406238728193544294253886742899843072795704,2505861467382237180944729515065,51629088884314120420015195066428478766243532093548871189701696,18175019938657815939372411146740822,11463802727680836844877800205988425735242949765,1263254437762058349035416018315208904057993,93911471945161416650183551776841421238786124588170,93911471945161415189731218070149754208193716069516,51628549445876427985129593668319923315860531189154602726892686,769331914254906731586135870587162237070368203485914257,28383324394838291790900520838372882798893852337756599347699727239921181844,148889195222008144977914838135701152920,10304702155310773802318553034826907,36454801917371279746206,310731275886614597470266527,310730685590804238764614816,270827868807679313074726049,769322779825208035992604097878448739150798502604743844,310731128745075742011335845,1257898212319074416781253977255,10259562489618720554154210981053558312053777577,939944692393603562830269575566480076946491818833257644,114739342333203559915804391548642587517882302112945,6302292198807652870003906287207805408524420109373182616758,2297839181092961383601331020985,28383270460127380851745507016804778242224346575477135842152421696799679678,19797850427709989861672276854842563,6302292198807652870003906287207805408524420113775524226244,11463802731668764458832279187537947063731266757,76737593905579112334095497115638675446000833574932429223142598,28485069869609223136456,6302292198807652870003906611726365117040589315480642036942,1252387999464483560260155105260408677606659,51628377704606011054783688921688881050238698108470314268534154,422945295395678308988876902014507884812553790178905133810780644834,1904776276619410172106142836696552666144961811542853659628155322500716085564581375]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 90248205647098531061909819296223353331799669794384096012846936380413036560150821441247578050572461663596890930958666891992236871403498013394501893109515478474514916371948348193920195736003224659018835457243847781461118633344518411563323893589631478290161357179353255272767079886231084081161464979660591515112982292408686703009727466743009069292781110390628890348112222929155016169250069759350895891345806849246575659719322619931748856916867013041920694339749759579506469408923712799237565630146552197145337429672100106599609813244505600848869114019551982015276371461331635818209795584972936570450796213547463864631306952017419950197373456658784408704621455732932912889651447246249417205471271855571108523443389446580600140556222607462758625172702964494568845638816484953087239496056112343839191263257918033049223198108742233521635186546905832542133492197564744912189499354974594546981105920448510506786184184842860000891010047358198099465160135882084005149330423967091583540776833375319314366577136947220084275938771645634457251271420028120955416751088662534483990047133776892279734205609886281118675625677896350833141647380859773202042095176102405079422807274450687269348818445826432306505209892594795007988933274025564978891807164289026815298796396284213707993305690681580925382824446081584291654856531425295158361287015464905512007209136325928381509211380051865009611328597505514653693697307010467050287603960227354723353714569703067828330813596606840934112728030341441161973452181446438227715437604514285096414118102934624033432258484567259555867352981155134330897477978619895239502843963708049568771470815739090868606040923941410523282541832714396633089091375027236335007099213103979483537185088466211351069613852419089220453726836893269846326066236494609214159200733141263976055107994215283820344688449204986711249541960543329948139180686169032595455192842901398067406099620839088138497356285573794719854852282428411343800885503273255645377341912146093713416779699850047848580905329390096210259165633478584449447067026916910949889535123605127313694780700841126742815926171277260221159060092017177774070311926497907809911933486997164593609829591252813941539974328108194860537102628120636602852228591688021984316383716080680632841119035032956204378862279211768571162462077319866820860744539953325232512524450551086330156410437906599643181293929547885849842920640314838524008317883620405591960410702967338648914132070800154188330591488397581109080131292357313226348044317398881748831377585970774442630533746355273518343995416484967861462346170034176263099432640297657858562037872519765136746973397232351601247852699285886655976677151056826123375612907123936191273973926739000158464757889880850397734373068905213632000314515689366348689854043775752085241562911030083330792161041977338846127587084391945908888077943851970720959540968412763994073052492504537596797289107051443183220399929513560583519521431560898557039067297130709488459839666224680486281192550684992668435596563595799891197334249124825524968825532389696728480223311780286099497038505128315375269561057646347559577520411217357343102)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1399389981406352150282623650326187758495403]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 172 s11 9728 (Replay.Compact.unpack 172 9728 16395802403321110196968184132970888172016053202847774014978096584218288980034018252128234164487454739748268244536889111550660024976463284005166406056262212995718561532769325046485895125158042078346032183466931835461953946657266762441779047110835347661570207537895199675899310422048195615104605934208642668380286951096274806205368858244297025197432378176845689929389709971276473712885182714559843383612807839964375423678014572747236531222030833206708661494336390993764359490129379830142845703066790584380280406364944496662215986554051982238014244268921934932088459889464756670556726191359158389213999821268177808420831538539445217458764041035988362810944761236971996253129945117459566616714306954913745112310045282916028687964953104417044692110059955107318633292274152071500235846752330669959364791793610401060124774251062098285146456654853343812457954277477400468767368966726291379865962543025793826307472162552175114659676660832274474587849009569042861386267061818489654338972242124796734422899528469)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514402949491076518643694592807933770296891164304177717313536 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9899
  rw [show get s12 9899 = 231584178501592337514402949491076518643694592807933770296891164304177717313536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337514402949491076518643694592807933770296891164304177717313536 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=96 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=186 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514402949491076518643694592807933770296891164304177717313536 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514402949491076518643694592807933770296891164304177717313536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514402949491076518643694592807933770296891164304177717313536 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=96 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=186 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
