import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 6198790635083801870468)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 95117487743109)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 18143082831885)) (.fork (leaf 44532435656717) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 7748434236364146507923)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 84023517546404981246148614)))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (leaf 119307280507017))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987)))))) (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (.fork (leaf 8043618172539877081226) (leaf 18143888236557))))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 105014166282395))) (.fork (.fork (leaf 88521357582479) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 35736342749213)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 98417499201667)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 31338833174565)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 97318121808009)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 96218878664867)) (.fork (leaf 129204361732267) (.fork (leaf 129205167038635) (leaf 102816082649251))))) (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 24741897609229)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147))) (.fork (.fork (leaf 130304812916909) (leaf 8707655931444491223180)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 131404458762415) (leaf 131403519221903)) (.fork (leaf 131403384971431) (.fork (leaf 131403384971407) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 62125695688745)) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497320592))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225878437923) (leaf 63225878437907)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 101717107859607)) (.fork (leaf 135802102669479) (.fork (leaf 135802102669463) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 105016045559963) (leaf 138001528627387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064438813) (leaf 68723570860077)))))) (.fork (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (.fork (leaf 139100905971885) (leaf 9298023808194401632412))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 34638576082975)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 70)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 6912811079) (leaf 4899528711))) (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026183699) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530389) (leaf 121510330785941)))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232641372183) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 121510733373595)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 51133398294557) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 139103322218715)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 1826911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451415)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 122610245099679)) (.fork (leaf 140202699612319) (.fork (leaf 1843297) (leaf 53332690051153)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 141302345490653) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489))))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 8302034753247350751392) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))) (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 128108474179749) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029808136231)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 57731273498665) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (.fork (leaf 68727060930661) (leaf 62129722662989)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 132507057873125)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104127590605)) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192058031) (leaf 140203773485287))))) (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 141303419347177) (leaf 141303419347121))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 136905775538407)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 141303956300009) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 9187586568371679461560))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696187) (leaf 67627683504187)))))) (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768189) (leaf 141304224653501)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358985919))))) (.fork (.fork (.fork (leaf 141304358953151) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841393)) (.fork (leaf 70927023841345) (.fork (leaf 70927023743041) (leaf 70927023611969)))))) (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141304224751841) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3293443) (leaf 3326211)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3162383))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3457297) (leaf 3490067))) (.fork (.fork (leaf 3195157) (leaf 3227927)) (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3326235)))))) (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3309863))))) (.fork (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3522857) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3522863))) (.fork (.fork (leaf 3359031) (leaf 3178809)) (.fork (leaf 3211577) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3522881)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3178845))) (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3318163) (leaf 3342687))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3375461)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3539301) (leaf 3457387)) (.fork (leaf 3211631) (.fork (leaf 3285391) (leaf 3375473)))))) (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10469212167))))) (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12080021511) (leaf 12080701492)))))) (.fork (.fork (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10470121500) (.fork (leaf 10604339230) (leaf 11274616843)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 1695883)) (.fork (leaf 14228217940) (.fork (leaf 15301959780) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (.fork (leaf 92368640737296) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136))))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (.fork (leaf 92369446043676) (leaf 95667980976156)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966515908636) (leaf 105563585773596)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 125354795368476)) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556))))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 136350046027806)))))) (.fork (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 105564391079976) (leaf 11274936360)) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 125355600674856))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 125356003328046) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 125357211287616) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 58] (by decide)),⟨(m.upC 26 1 [27, 10, 58] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [44, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 1 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 0 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 31 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,151735020720144,46182978195473,81367350284306,151736094461971,81369497767956,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,362878838411290,433247582588955,433251877556252,59379265671199,59379802542112,332092513292321,340888606314530,464033908625444,340889143185445,464034445496358,85771840229415,94567933251624,367281180872745,376077273894954,376077810765867,393669996810284,499224186818605,23356280878,27651248175,19596021808,27651706929,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,178140481753151,230917039886400,160547220000833,195734815412290,230919187501123,178140479787076,230921334984773,195732665831494,459649822396487,477242008440904,512426380529737,442056560644170,512428528144459,512430675628108,477242006474829,512426378563662,398961164933269543421546576,55572861009,58794086482,63089053779,55033827412,58794152021,63089119318,63089512535,63086891096,34536232497912903700570,178141555495003,204530908565596,178141553659997,169343313154142,239718501879903,204529832726624,459650896138337,521224621297762,486039175204963,521223547293796,450852653797477,521227842523238,521223545458791,21745864809,25503961195,29798928493,21206896751,56109797489,59867893875,64162861173,55570829431,32174977212080062009464,208931102888057,208930563919994,477245765030011,490439906529404,472846644777085,490439904563326,543216462696575,208932176760960,204533591281793,208931637792898,486042931925123,490440978436228,552013629591685,34536448719079703908486,244119231500423,525629111111816,543221297156233,512434432610442,525628574109835,508035312357516,543222907768973,525628572143758,543220758188175,525630184984720,552018464051345,521231599505554,525629647851667,525629646016660,516831405510805,552017925083286,31947657367,33021399192,31410196633,31409672346,31408623771,33021464732,31947067549,31946543262,31945494687,33020809376,33019236513,26576785570,22281818275,66311590052,67385331877,65774129318,65773605031,65772556456,67385397417,66311000234,66310475947,66309427372,67384742061,67384217774,67383169199,60941766832,60940718257,56645750962,302267762492004626020765875,274909317206196,274909316681909,257312835670198,547622564827319,547622564303032,547622563254457,556418657849530,556418657325243,556418656276668,538822176313533,538822175264958,538817880297663,279307900653760,279307900129473,547623101763779,547623101239492,547623100190917,560817241297094,560817239724232,543220758712521,543216463745226,279309511921867,274910926442700,279308974526669,279308972953806,270508584964303,270504289997008,556420268658897,556420268134610,556420267086035,560818315170004,560818314645717,560818313597142,552017925607639,552013630640344,379611858025047785011482842,25962752060549764298613802255945948,295012731564574974149791966,295005647204103767823323369,218841991844292096164040942,251482546378130106297258224,311907879299243541086212338,23909610725211147210995,2416152821,4026765559,6174249208,10469216505,36780085499,38390698237,40538181887,44833149185,3490025731,4026896645,7248122119,11543089417,37853958411,38390829325,41612054799,45907022097,129757137703186,129756063437075,129756062912788,402469848453397,411265941475606,398071264547095,398071264022808,411266478346521,402469311058202,402469310533915,411265404080412,411265403556125,391704363136410020340699422,391706724319651455163306271,31289353326164871090464,33650536567599693697313,33650680682787769553186,394124871286943072905269539,33945864629959086248228,191337842970917,200133935993126,186939257491751,200133397025064,472847183614249,481643276636458,468448598135083,481643813507372,472846644646189,481642737668398,226526510551343,235322603573552,222127925072177,508035851194674,516831944216883,503637265715508,516832481087797,508035312226614,516831405248823,2525699939344351588937154498872,25962752060549764262585005237047610,110874169659,86178107708,26714110299565811962174,37635807919851809476930,379619974628471217820340548,93181881081063554290827707446968378520659747344711,257527913381994995692802377,2079965361398734984301899256139,276870726549865660946780493,3179184782133857213496648733008,111947911506,110876397908,20203726429766389912307142815322458,295012141304800008190693723,114094936412,4209126706414113260082641113437,461828554846805744978694495,461828554846755158853521761,473913975381508598435877218,2476177510334555939557612818787,494455678061052546466845029,295012731600610359648588135,2060145022143449308805405741416,2476152119350389026202514690409,2476152119350389026210031047018,2476177510334592010144664064363,116241895788,116243075441,301056917940763964056211827,5709682305685905030576451060872606052309700980,291385511383846930658562422,36750364204313750999416,461828554846805749273661818,295010370147117758516138364,19797493857452180194914308276294014,19797493857452180284986300823703937,2228553225847193157073919119747,33650536567599694778756,31288614639056880046470,102284235144,110874038665,2436495720376259463441191375242,297423793991242605182685579,28042366043830084112781,229723062631056051436032398,301057360662582140735721874,102284431763,3773395991840173693419877044628,696981374102783336584288512231770890441109,2466273990020326973536880857495,110337495448,3119763651097492908273139454361,696979375635865440794415236090395668844954,83086161844304760700203810415336296861,478750269027835068952154526,3819501137640591776,295004909280271238586569122,301050571450086497807700387,308304126367774272855937444,2525627403204806843238224007589,2198811231504886504404969623974,113022505383,27747218134252147839401,470287788290532664729211310,105505984943,8600633083084023788327799076557233,67797605706495997883648211980384342453,84567036343,3119739471842978618173023195576,664302963572076130396118206641637491347897,3070244840157428127491185906106,102283776443,83086648552810605844948581005076337087,24015492190628864552925920927945152,27009186215327559356865,105505788354,111948763589,301056475002715806500065736,25475914766627096899847914416869833,111412810186,102286004683,111950074316,3783299521305122734857978089933,37634727005355653272014,114095002063,116242289104,284125610047548079492993490,2357267556681259363553881133523,1881880445346907620353327534548,37930991895589754737109,2515715411848028972333639930329,2079960525695456527984223687130,302259054529800367040696797,1733320387077744279796490441183,34536232493505190302177,297430878405763610013012450,3169281252668854067275066937827,2436495720376259463441191571940,2466273982050450724810612576741,36749283289814641971688,302259202175839138057359850,308303240906033336071000555,37634654943360616010221,114094805486,295011697718145550341771759,696981374102783336584288512231770889916913,302266581756288516842918386,33650104160455031427572,36602664210315653419510,24339961177118580614636569025352183,25475914766626949163754738743677433,23041728504950476403144989771960827,29856974740725743986936139547644412,29856974740725743986936144111047165,696982703330798953934873850656067734213119]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7804983981208680757922854783930940387276932140665944939321652970894728402078073699602685399447358856450172307649399870130681349279696938215988255818226056489301303520826756823762337950037396595778981428778638214505446732879331051981213869612983782327872173808935644127945686309102336917517668699218993082771425535379941810104419123208094962024591786022063671778945655704485048449528565189209327732876266770323050979420292011773959280998906379717464744238098333732255288848048563264570524863329166462853443795470888927846849362585387874911107666917571806943250819397961977187625618812004098656176619203976694156178984051006483754212487714148898010351599226543370062622666655056509773270100468334399058355785423697527582381649359540403556589955153396510651679158940156132071386053384455573958770320874561198085293657572558778619428318454063876432945952349666053633032111736562141826831843259844341136262963176177797548123641161664278557808643112441892234844455710998719096158826963104751229617252032629465484111108169721343329978120886746748776596194454123353623111615431914075017649253848603724826819845555270437145771699693879827392633464688294884196154278525177657918371780805865188895270967190700157006819530223014568358102159615689000898220603710905958038323747922479234904791795671375723150327763432326927625617174196189792137812130889058954215545118325457857540666006253644259001055170365437966216665380667253820024276914932755724335056010220046619740850304389910780472878875772263917762821401647544224066103581974501600027816809314502162423184587509851478247967261343318322716267224804447732890722131131774072299989837452286843117328086565771931094326259124300129562758686067435768175173677899685192367590776292725582100267859605788867484774116320863602420365011858555655805921188390790861820767480120334747302291273758408312289903670684372902309044826716129994493725546308344468620899141905654108561696675010645632627669643533189512647540717512128891948517817638505453164670367229202403327069139290137534880764026193392695615269218675480607446549809029791185927087758966686165902387845426397323593125460976062840106301420313240626960178952859982623162813655061372064849435433566230318154914558744096939060214212169386518392160774316834457613357582261147794291920634517039965232252628869672729043258429676822176781487013379171333304002498808561004307345648574971457004121909698831645601609197401340138386333994120811958021832831087636972516460002296556565826783333285362842237905974662419172690447591286756898786112473026878412337924929941409806697254683338847321891448471640415269582950844424426741952954689223225638811243901786594996675122121294390503524728270714778549199621817369263026148816143385711151799906915389964898456830175893924990068527817979189932083745846112232737405444254416290347411185477051547913716543760581254603663209421831856969251411772364013229095543921422691988639570630614838180538985434647331969945182264594793031367281314498596878874672935834572747109433243294375151322688034737674498654481599447368112304011975414037036510516780719959813362329783107536359825400268749802000332321522363174727397659052352744537021949862121056393830915369102870412730772247099058905273362115036108254760655096696102499906481572710873443513949800418125700058349984404780675731662258433074577058807182012982830571171459602302125038914688109843813362403448238873778516525167112924335820374507816261975711094178063619449851284548422541898003971344384508219514911469450141767601931086884489366265830662608309775814428675808800777620165217318218899227275759011412661318962131758583616420212813577864371346117633941301168978664904219229292930867313383918873267771114481104797613470915416325218269416089055123755835715403280816519215000482026846929495514338774146966820870045626380591156231494093620273447564100004398233856415815377839882269318476579588392652279526146168543522614993824342610067216332876207149863867329214897457241214862779837649954712375395378635629531451439665702610537927470747932018681988971520996415628103028786080612891222971314698507915971434650615761524469360254933358657547057241856219890203482487639289726703225169508209250819580296077598669071929593688895523303282709726067082291657991888950946774642456771945583336259473747169356193891705475383516646338767589763740721728382771011420602499074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696982703330798953933988280747377105998338,30830530399284500837764638853992963,3109780340941191454815375233540,308312391481982579375968775,99062551048,301058836456188620449813005,250274653576205597506572817,3773395991840173693417729036822,70456386216624323759461067773664432666,250275686881884169804550687,23041728506159402222755218484400672,111946928673,2050258427971232285393815507496,2436495720376259463445487063593,297423351269384840449135147,461828554846790351815905837,30992789678531565876414272769593902,116242420271,479948568225676996370371121,301058541254246842370396724,297423793991242607867564598,479958604479581744309408312,70457359891139638563532955323616924219,696982703006230821012279327862065770959421,25475914766627096899847914417197630,308312981777792938081489471,302259497341767518455140928,295005647204108173386584641,114097164866,29856974740725743986936139279012420,115168154181,3119720129029576518541408604743,4594210436187886155,2545513032866859723422497837645,2436488466673677722497690833486,11463911643960144861549867936713318777185112666,195868859424670205243167323,227305210955793596409877085,27585315141253940271372237661835871,276871759909884336914338401,27747218134252143678050,116242879076,25475914766626949163759140548285029,2179035628556287330485604749937,30830530399284500837764638585557618,3763492480676610742045980365427,297422908529501671078990452,22068380834827200363113491885986421,102283252342,3773352469772257303686535320183,2436495720376259463445486867064,696982703574088768684406086027454928884354,30550780918099388043909,30551267058341058482822,301050571432061101766021767,2436488466673677724694029636232,102821302921,696979375635865440794415236090395400508043,37192365281608807649939,3783299521305122770042350047934,2080014525801965732134944946546010033033919,11240904180010569703687006102737457364894094045,4288379048182891887775764714208,301058541308290038167606084,3763492480381408725488492254021,2466271570988042082564615312198,31289353326164871648071,32027223089113253712712,3109780340941191465814249509753,25962752021863695313034906650448762,51629064367376429622000552793092072868270438412673591444673403,3763492480381300654490599134076,25962752096817538850997489246409627,957919334897534340107523926386032189151700764518159275,232516635046403841245892736886763328095987232162455120295522299847318126892003,232516635046403841245892745868056621753767149381797177667975266778285119804407,227990966717915558434857400705668204146789031680764152678210442826093432312831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2408564941707172268132040461419868148439541390692197525154308359807657842308391440140198049855479779611159276761165253772418032379360394726637387448689930049787952420985574100323919613799515633327492238406209158046810967209229651473909406502968015491908532329687499226490334731976654399059763671532083305067224048591745778357105985383647028181227827279532281279134077963880943479625511609532566117870722404386629599813318432071324002365563952586097822317192561305085468746025031965449642497109678439787410184536923892689621797527047600960642445771447160033644164330347451436570316308004994545955501342024734899801515841912418059661630294396644595247929104813757492937617603997049516246923883849773097640239633376485029456195074519690985541293218631256797681872363663895030899380933991635954119524177005539203590523383920526488550297269863031179292370866627420428033447209216317409563690333749333862114795547297077214753238032757144740995353893017734460444723230841685138365588615887666874304495321138451267230491027748650281762138186997556082463163438782849438835854336508623627096393144566900985342506122577838145655937744721346042936792777718958725531923855147096392685453155900322348103526702465427458657925206195908263058583302637248802642795148172086290158372584437472086225393848695082423861929769283613224870726729933319851951533976173462793731292930577175228953592348809540572340597440848991703526808709208262787148814986371051312130353682286257331238192829530884303324261346784654549613487478922814326048972889650314397227011747824055941985134067819727147787324231763860096281481409423006707013330675719971885790251848639637211485126295401431756227060250362016543413878184902508191873073318156832360734155860399106657983083013796536983644939052995257853009762092171158581192240631995526414440705413950168026231903207434892067650174192638583038406454919833481256726331421040752581982340435048468729189740219189733979420113573590338269694755120106002219002372105188108469518190836878112669113038696075464851859329001006206125084075215491551525046949666647135136843687126780162572768210710907289934164447941282948381297566290105668972114477508909662407499274549151517603813330769985212616215018571378658161789188404079304394774628832787886987432252919909777949618459191639416918655446379159105540750126790141866689235482467630421317453603089575409882805981694874790055886333742293352481602158586627557918726809897972931951130471006139212439759687393918796094862361343508754891097057879532559123825067319102831706358048292628356386603952779873971767481139166298843153436230770589919679886752673753353702157236932172495976070890793792807228819855258470632305013114206002478930396582578001174248144931236732834741085399757399564865694579124883403463812011162551634047486033731715029824128970717199282045862880889866585991187386071252936834982577467523456397308860823074995697945399779224707225232706092698394665159929687831023744902677516024396671350333124929208118555128856935298610811282716464368707916116967371349825831205860474653731219288860393365830238433181807295668954333332)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453476,3179160593728676871368181158950,113021064286,86177518687,3763492480381408776077034001537,36749337333016075900097,67798417171261757632956485501488141533,257527470516024240295744905,305885979580639835958941069,305885979562621034839184782,114094019983,113020540304,86176994705,110873253266,295005647186089369313842579,302259497341767517918795156,305885979634683029876970903,241814238730091270764696984,109799773593,2080014525801965717620751525415156205393307,2545510613981446161922702579100,461828554846790343225611677,2416716485041508486718147040670,22068380839662903641572008584943007,29856974723799011120428926998320545,37339633152170875229603,24583548243775866126092999677253034,696967412583903376551116235834102146799020,251480184924657299323393453,11463808186156331940065052321724306560283743663,2436488466673677744486849549744,2466199027616526871086307972530,2416686261748444168401519416756,295005647150034184015812021,36749283289818937464248,388084079850297972158830009,34831632655246777521595,28383270486465297392460310039631073726069294232718896908698726441208419775,25475944477188039748974511996179904,111949288897,2466271563903663596975080740290,276877368242553078756578758,18824344290380910050531342291867081,297428516934256594264888779,696981374102783355927101626065837685216717,301057360662648111433389518,2436545287220325404174139561423,30830530401702795198825277953578448,3466348180898822679940456748498,32470161148251430589908,2228553225847625515833628431830,99063207383,696973397761173752458366480077895551161817,28337009277541608232411,30992789678531565876407674893997532,29856974723800339718409370964760029,379620269776376397172643294,37192743583977506772448,26043881735241000870702729293338087,696981374102783361978372380764608531011049,696981374102753647790356852824752967390698,116241962475,2476169046524950453928337249772,2436495720376259463439580763629,19959772940113096557003625862895087,23909826915584906827249,297423793991242611088889330,28337117550869238257140,302267467254038449236809206,23024274935508332680696,295011108088938300936132089,20852545587093990479256738532169212,33649779844097590302206,299837512875153245937079807]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 30668293738635364383311770420749825210277029555588092567191675752687865654602435471571300664080027576744635508038176991979916572917008493917278707134717610698712216678876154036230844170980119838098291908750166512279971274270507315728753527436648595466667556645891149904217108737190747447202087736909972091786589103776388094053037185908812377732394948413071162517314480708579931446270867970436958388307755011076261296597989906221569682832402467515519041058105044315799076553041807687598885454683810952058998781110235540682413721327227084179383565584055990174419268539034460814322181718646424300389877187385723601799710227640407930423686820343068373414847964171465890554560981992623909298591996196336478837369597449285946926043474147669829853110832479180715963532660601145514129065094762122142110302101402866085812382437647401106122779767530747262406497401322862162016655946162448610098529143108667637144310912110102130587260245258053598679704493924227033963946536848339091026889318236134947106836404997427576244731946403734222630801219365414888456709026073299141135795130910462725047708311865746252547910458441269163226944251614797281887084467708863263823115910739845859661708626639063343717654186887052289898092164633142323925492080405849217687288076336229730197169426553547078641996375394106312943519805358059675587209459369736526350975028912034806641726899533679819126342093818490704158063273209861811103141915266913335264138420259821487581544102391408290707857436495258825404270287471615706948777986079882241900006990461026591434479688529776017806722002553455740056369869921516114279904668671402663246676953935833056488765226029678092869526935006188199669443805359895892573067235680641677922264618826738384539757496945200715304398630494791177639652283679960592296413829583967085356098551021501549365947390719901156880638123698753442522400117517454966622250712228712179907747104010188857987073758608954612106281005570255347358017333126791456761518498009029812012199298301230740508022437344762557712989729490815728976166688188752594803351101023846520623430223967141848035857228100447568089481587927341133269731458085185797854797018281834079623219127391115948644058922818646601230645082747493505065415579788346963904471171439772686243342940881828201596263405984278314502675705116826878258653955686310310395571123113879413681267329363825018988193166997868868259073551439569234813437930738753612529481618244268092620294414768532994990679914996531074463953851856110537850493239782474886566544233230151355886619149739967191747415345968274326493626353056036470548115993165820689588315841343852939794738826600189927173425999857996437192911318415139414956894450524059156085650747476776017894566446293072635311613716687194955021169365061460057283655306481122210885968006213398264436056613058629182111414136430356463852037879693916966303539323366065353349885140614945497345997849673443905842917840742324767154168549410276028992422669368433535733824095299854395831210076928309284141230082385209059210583800984332031447464445830272893372959074205960655867765898289629215335569294717)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36601258895891119216128,20284846164662158320711406885869059,23909718829193849738757,166172485690399667443894345174160053769,696981373615926245292694270235690526578186,20852545587093990983670891913942539,34684040540910610683405,288967363785980987213878799,3773371812585659403318149387797,1361288325845743537990507529104133618472470,23041728536384761322409794609124887,23909772878986988361240,32321614270791040505370,3783299521305050712447506159131,232139437269527187454072348,3763492480381300700669818607133,24339961183164980600127593654916638,2436525943521749829172438079007,696970071039894946381681397786508253992480,25962752079892577412450068075025953,2436488466673677744489534002722,37191446441718822901285,37191554706249824998951,3763492480676610709047746139688,32026394321216353146410,25962752021863695313034906650318379,37486702611429177890349,470287197922664710911759919,3763492480381246595901639005744,459410703171527897864082994,276872350151616307126081078,295012731564574974148908600,276870726549887653323347514,20365421132186129965482570888615483,25962752021863695313052498836493884,244598398151462392337370587051221882432,25962752094399687247816819125556802,51628990822562822698014490981319596011695638940713831561074243,51629113452142761515822965919944939303739432748113194474968645,51629113452142761515795721397599077898136171184060264609125958,51628770170146625147985134734491109953149451427280083670701639,6302367049981257683728255643488490252871015678728375539273,6302385008913377205863314530367714670556761210827463628362,6302310171990796241919568777874899231124599955020502701643,51628794672114519782570728098624415652749046444126336022124108,51628990831543750616344597967043890892324549642733975523202637,51628794672113057790197217452214536545065498690153927214011984,391706724409732243803739729,51628990822562822698128831840321542315296084130855577659545171,3763492480381408751883483223637,3644650234838908650420291540567,276870726712037031118575193,32174472690159508330074,30108185147923100735067,32173968282603196323420,32174472685761461818973,27451601799733551109726,34535655966782998517343,33945143970446965806688,34535439789602838222433,34535655966783267247714,34535655962384952006243,29517817271173190391396,31583672463447323907685,24795162540335207421542,29517529023204852635239,29517817253581004346984,36750039967126250624618,31436639013189729228395,340930363327552033328273004,442485446296811935570007661,336094070185619924984600174,336094070185633119124133487,324003335781555780356019824,355439244482743809409619569,355439244482730615270086258,423142632912737698656753267,423138205676134613663028852,422944693235285406203009449327896876280310586130474554677167298166,272040779628476411782600311,253902021312832249476519544,406213243949297436000261753,295005647186089374683272826,297422908529495076428682875,308303240906033340366493308,279289906697023172663088765,297423793973223807016081023,3109856503562975099229216085632,493257378863210619048629889,4090301392622498481251604567683,4209143638755366494641562392197,115168220806,4248709354123799555275068380808,113023030921,104430278282,105503954571,105504216716,475112864947218479671547534,475123491568991181428037264,106578024081,106578548370,106579531411,484794307758040261008234133,484794898125908214825686679,489619974782594029768021657,109799380634,109799249563,6302322144612387684415934430386268177759464946157776967324,6302322144612387684415934430386258506352908029124379317917,6302322144612387684415934430386241581391433424315933431454,6302322144612387684415934430455594028885265856181302630047,6302322144612387684415934430386251252797990341349331080864,6302322144612387684415934430386253670649629570607680493217,6302322144612387684415934430534822191399530193774846580386,6302322144612387684415934430386225864321787973094372251299,51628623017646704222847937220297364293692836260321985484461733,6302322144612387684415934430623953874228077573567583524520,6302364052076024206722942449819131492598590315528774391465,51629064394321405718361279483128062811992140733035098506958506,51628623008664679910735334853724279201644593989797911290713771,6302322144612387684415934430386225864321787973094372939436,30255578934535570724525,34682797512225863112366,4863953572553266865,4863988756925355700,769323143817780600306400694715313352749805126804739767,32470161148247404025529,423138205676125801732085434,2505892906980683557664488036028,2416677798529620899475105158846,287752387290192793398777536,19797969280834683930549271726266049,232516745528294902311418078551914232551863730072515399450395272449377757992655,51628402230519879087833277633991375075016460964849655930590931,15603934653381061623894201146802527152171251314565407736120094810011113745288745359079,24795342688717003560681,166173459780896683451945461498086233834,2545499732174068760676978530029,6302310171990796241919568777983864550949744941053469169394,167500983806671164854429396569808574197,285340734711818994744170232,4288455219806740665758913664761,51628402290386274933004469268731480661591954444796743357208318,308303093296032159240263452,302264663006639271734515487,2436534410725430145565474789153,232516414446687964351087911262589285454979030707121895760340499193817082533670,34240472021809630517034,51628794684087141195607262876032011215261060928840604774209324,51628623008659564119759569339665364402434293341303125117933357,20447046011897116604632826269275951,308312981777792936201656114,3763492480381300689674971223861,28383135662042361944561764050773633460998613486153293156378653405385070390,92085486960978154094162215381081627254277303834459,183777976401605026627983196,232516635167759808977686796742224693171136688091265829028970918762857073383261,8578361953813458854230912844547999849815361390561051007455313985036771007671160116785379116750695,37192960029468036306793,167502525477800362327216208234809530220,3464738239995846947356244995642166447577378786081332351576623713523566,232515972546184041128357321188542452895036063029526143537763638666578214950772,302267467019816075650635640,32174472685761461917561,1377629194593401295419422526826369738512253,85080896313483610685307660605618067327,2416739461273719753907621894018,27156778182317086840708,268409573888093161519683462,1881891329073773311748234581896,3464738239995405510810762614675290630422422151865437670914089857488780,188613679680063543058405272,6302385010374878864972288931511459956003199491487386998682,70273941133786009546251940506723127835110750549116653968932079747652413022262078474776841341352974237,3464772800011169806711670516273333503016234381450086519660982377551774,28383418777691502884930527286413669174483165059264349709822983780825470881,308312391481982578569746338,8578341580469573965701779188023491101570661618441874502055841721234487021183018163054530503546787,127827554164002378209076972066597611441283224052625026013485808494897145786690374290806706,8578361950829155170531703662306353404452849677456712539423219282209759365517663629770906402199484,1904778990938429137225693156037521633033707477644192255026806770885949865393035208,28383230043252278707549624927319486716052800214268351815602994470226139100,1047153874084348473287119119259287870648462087832143010245382978381581012532042212780182771678,2436525944407211570107343935455,264782796933714012697237473,308303831273901288814614498,20852704107498876407818934840203235,575682211422924022265299353803455510159873761363442180114127945025440314945660472011061682617023248078847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23428298922278516004808962530502222553325940461293425053898600905014280392739248590105376325674419026681860107136858010886974502757373645868613048200048930274661916641485445912719919678352132850893266044570741945307217927411614170231583606144097735028721374986207629918135504818217588572881705402319423633983439858143934946946280222071836831751004035875528744888136337987349093755245131776021612499440379105722200947675140130321494000778115273842749583274636862634402999572856124138431433005090494656473876258336431513946144469965770128318102032900820756946880621509158221437117950709835689447090112753155718442645299288126466017983961550009675046129266889030388672680839667888067662460045635257680919400870948712485420491004277197789586311851621424962721092945337080110850595306443892425093152977410145006368463257343086124856383681363727142491765756802553890372230521905276236792858890585676536331143525898465283080156593322011387108337532592178308670961819717996460436557337992045070829947679341192603461402424872879833169896490818243764978138667806677195293472905172944663826217078325387076405862533205394081463564021165987633538059094062655715540363719845372418602915021784672260911499219426423297378538653277995073723139130929653796979735707285885329997234523011684709932780772785836330744033750216156975318129618923017415937656904851461246715625491226773387498971284792137447793046855201526714169539785300499270440276545282754759728197897242778582825278496058508777020708360508827891761939247144763563100056610014240934091782203570361706164060818714151054025690425946813960566175806916542176677476273812556810257901581555354107410705908291934062917522342534464317330093384385956292219666221257179686648176949321027317081272245608824714949271138759303450699360041589591726263512079035421195921490498741191968522465085177977074506702226963012111147584311230524257068540482603823651510843975968603566998547695214849516152250845317975306145505014429640932659242969393821707470758369775585854959695299212139419116426808967818110279955228475834829073425287018565723015840844468224813366059884058128066031852300332296924210984601498169320913064577884627857977847762211414506273489896593091734751250425305678164509449252091171352451992860649407380793494432363429158430743335551129483353341427419822728826383305051057353647243118161663740242540644930050887561398610065468651982058918128470038069394697006226471739923415757036511803053094145795873056764896696213766396483474599369538933281710399342677077557749039170876410391787326216368078344949595188168449763334428976958557919887125326309789490959939702415722793997909704784125162081994578798550910244143563384356592287108864151862989703131116032396237201270991464672564098662402123425903095864178453027777094234480983910617545814911136152576388253238227048554324602345306562530171632131946577841153786004069961032535532183573215338262008435956175286459682626916077241461624204284698316002766310400568866862668775787718967278956977770987176209516363665708361636284850380380410712872458298106014949453893702437764649252883220012053856094895866479084205420280153608645127098748333775304826724357811276523795933652991153285938887304448892954233013044505226912115552180327830252894110450425184010363511578437344369461564916337988031325489140415022794463371594082199655344197804007645933573047190569657428347821401131634950292212519808468257547387070661684588930386347566021039614224483552505008068564682517801711609673343067435493895338365953063663586078742324841874446317760671100917058889787636207579767872207536575691865570388196244478405404748006144473791274264297820)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295012731564508993519982661,2436488466673677744489534298227,696981374102476294813105850433238800832630,170825595427642525089939519466132609165,6302367043769875817628722043618091775864706066631615748375,85080896313483610685307660606423374114,411048357058066173695498532,28337333651061303843109,232516304018739833683813471629231661699916165894201783619504293910458846845225,696981374102783355927101626065837685741892,297428516934256593191147871,422942483254103849641864960571924476514066179047579781037317953954,304675872664733015638186404,299834856075427733699991973,3763492480676610673863373527462,28883300214535773545715035251448231,28883389355890008650011861386041768,102285613481,24339961177118137820708011818654124,2416730997464582686614689028525,3763492480381300674281539541424,244588337076039802588686110220977740209,279289906678997778231400883,51628402230519879355442220016358872594993852628550984505137590,769323143817780604295950782582542512520974924158245305,36601637270827585771963,36306615475246240864701,4090308651047897095818109196734,3109858921414632362678089488832,2268127411667122595333709863361,470287197976725500236962243,357857391305911442713319877,51628598500711205543408590877870475155878204994524888320874952,4107742508908419529,2436553755900015493231129434570,51628524928949698940033105605540015448809226886660335437519307,51628524928949699519896042894018608231937965247313672903498188,295011108088942715088804301,37045314008291889781199,2238421686427551918456736684496,2297896001934901052658784934353,2416724951802412882353000192466,2337507670653596706381431478740,295010370201160965587343829,276877220776704463463422424,3793195785555478722275456653785,2228552016921805888008971622875,297428516934256610371115484,1350403942564537833399225782042702287706591,422944291231055126262107444463982521434660010687173804466070002145,422939871709963936174297942651849766564318512184315702784994187747,3464723429048318831229766327407349438079735497442370027247888992999908,422939871072430825397321925469096453463301958180006675793531279847,36455018197933184129513,256315593253331624262572523,28383162633512784452456934449839015645371921203569829537952723398657743341,769331183548727672144517018718113411754451108187511279,34831632655242214119921,25962752096817538851017280992877043,51628524928949699564481199737467649468763159811453671041309172,191033302206723878061644277,230931840426270136929819127,28189921929233952086521,297428959638095568348846588,2357267556533577324573147830781,167503093385266846279572862773031475711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 82573428410704543749885986026949611152087709828196188747545520756680373586665825251894265129226180321070373911231954218275456618662784114997246929271627587909715951351606453824331562878350777208681028379415752211749260330575088648716782582932055403863432219015003761038668313186064138180690102108793288488076699726017368906034333465886431756332542817074670383599368580717628575806407752079054032073948404078360692840033175822113872595507042072576489649960619859253093733914080909328096741691261462944231108599921505251625492511019933992218438519554739348980201463127491219830080269945562933058741635974805363021853524708359524728441134696264213797957412166517845414874277502981380470013766078993913016173958310099817254356641531316018256975388827039384397504915376984817297219366915130283807813680577434015987000084112896015122727455103615919408685883421721588307578313645752980900043693966806484674349828346226621271587056090898315808825332307240609187586108308325408111186174839715099012622401806896464986480892168791206281937819002583279157132867030602798651665258721258678455458718642169252560647187503632518233807682404916373041891103011770229038318616890666268825491356409911902470917327203811113233924592217045363791967698683962987926158314519380742862436620235436957304429169148926986058484311193531980190431249078132316213322715215315592301753823812200793289960399958285108337288362221862660333147041545460349226066208553278218515053284954001732733663571222035706402844340855602243490851730148493554252388871584808888640289541737896911226949853031753134740412523902476748599282013563367414620564120636948693065880966068140636423448380398130298424732183048604946924150640592801309336834261211004779250386560714824900205392198968971221064598336937861013592438116275126839003236703910091199796630675970517196517801230267691094730775427662254786807696273120088622986618387220984496463250865715323175603193400747547202839645827614532233567072360976186099423931468571794097949623080677734853086213598520743736597220216979565624213718005873939592417165872493126143613409284239662368203708761546243150620152713839952125729564590905484510368823164394992912117187603293804899124726085361505741254127252259272968960751105905720796926039327273941594366171872116154494216372928029319975576242547453269903100995359220376823201040876486947809637763833120595836785515075677534152124170030670732004567739440624373691574045847309807766802286075983514429559286123022367985251663254561440441644275004076867591547331827804667101007880030077540847991203606053569429159092943225514649780958513558261685323644402696317412728440532892065091812316809578911382678469715507990507495856798279181590748309610183087858537593577316122296009295058475020192841331154861339605714358628029875739446381975910636491037848852749921367939801644904943380830794272238905773739463927063069215116034089879912982005506782755479095833756183828150165935304543964391151753676481118661415810416707966806649068282782432716635206889259408193738486739585505316925801667956702957312032739630545187889192727115004571390348947577828877700972640)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109856503562993133419739552262,2228552017806835285577062619655,28042438110221288937993,27156489905753658497548,379625582438669625524034061,28383162633512784452456934450775695956999359205595741917433701152656366096,33208084954392925542930,3763492480381156550297638574611,3464731657976881962897504427459178717964183264970737597057619872619030,259947093583189105867266584,276876482852898333780482585,30992789678531565876414268742539802,29856974740725743986936139279145499,301058541308287839143500319,307098446706524521676904995,229723062631075845329590820,6302295194155258710381130373090680270195932646072997288485,2436487257009826217531498338855,4143813095423580712,168167626213903181131345639724951935538,388084079850297963568536115,51628500409011909942227481104628684441077817511757561407085113,3423140386208717371,20040902584573217726409714872490560,85080571794990405781694210867874372165,6302310171990930002828633279222645245370964049251228097094,17525824341162468728607610947967565,261155133526676654541412943,222466703393909317098969681,23203690676168195185877944975694419,23909772878988867476053,276870726549892051369925209,67798741600669224645452894423341996635,274454203490631046900324957,3763492480381408725489834433119,35273525729731649313376,299847253152301344269572706,2357317124706043034587751717475,295009779797257610433043045,85080895838114635599865756829499791975,3763491271455481086042254514808,3109856504005751019983640271506,95841327816,631635859755516942799583184777927449516746,36749337333015270103755,32617194543530491058892,11463808176186391686090213208898776679495604943,51628402230519878552582725097418031514757574398992990401370833,217632328424945755207801555,3763492480381156539303864474324,305885979526585640750291669,6302295194155258612375820204438000106514728899271772216023,2416735833167915194939288623832,20528215254729396253992505972136665,20852822935234505527828168246827738,305895130138592277502958299,28383337896205996949264693366047284572824962222986822126839081278876588765,24015403015424706445376282373135072,36306507388855183973094,3464738239995748837710076046180223471163015713291524525474717961198312,297423794045288006176938730,90473405163,2476149696628070683185024572141,238184952586128548187151086,25962742176372263129407868882033393,2228552017807249618943145876210,2228560480287842803958927629047,2466202654393805274084086127353,25680714304861597833979,4090308651047897043032960768764,51628990831542288623971087320634011784641001888761566715091710,3464762924773918236751268494938309269457317818094299972743232881072899,301057360662648111432375044,310731423838972927658334984,85080490189924980418096507144166087433,1272149491666300458289085926913464087531104615779212046,232516966478544401793060775976263423434422811667205535809501186210386465430290,3464731657976881959895579885959206988274630762665694756630127086836500,295005647204103770776640277,295010370201167567222086422,36749301299813494135578,257528356446190115056556827,16414045439516299805913073099222574590314289952,357850307612056555664677666,272040779520321841877621540,34805427028982903952681496392342309,232138552600624301496736552,24015373314535170207209913720806186,34978125583382422362924,19959713518990767974763075358464813,34387757689040325974830,307088411101201899805121327,28383270468362135815917719595236639693561478634233345978864942681022700336,281709381649664939238497074,149555675508627120747522684244203805493,217629079942488143663766327,223678285904736399758465850,13630789516704225927292148277975868,3644650234838800546445638769470,3763492480380742148762907876161,243021246520722781740604229,308312391481989175639513932,4090301392622498481252409875277,1034583358044311657611519524814524665928526,28189921856644709292879,253908023169185270478725872963636599633,10142324010852117916111627854060405,411053226980487224038824824,92085665475830764367597928985440894115621079784319,24339961188000683932649102191532928,33797822254624552360834,276871759909884328860097411,273244834714931881091111812,299847400960540079474613126,37634654943364911504263,20121962889880486367384436092017547,15416473566350498960768513977293721,37191897052389272591259,32616690140372225661853,37192960029470452226975,35422018535405181606817,6302340108660075082301736011454432860714779094795190442917,307104351286161486280137640,93911516579318921341488106116644645479885116447657,4594082886394813354,3927605124642085803,29518339688731844582316,51652612997558112590765,33649113238778796219310,51628402230519879400043710413988174885264106815889983841672113,31436639006588096060340,37340461887071689808821,51628402230519878552582719115486402290563112923382274114100150,47815762257045511871415,37634745028553745963960,459410703171512495842433977,305895129976440694243204026,295004614078322860752018363,51628941800665908967542412653158847193501453834680370422258620,297430878387744801109089213,276871021877967608932834238,51628721100354473833235468820220647766544002530497961265634239,459410555597559907776633792,308312390563164690628418497,259946208121428378947197892,279289021235282238562311109,264782796915679820830972870,2545476756089449403287930674119,3525804362961725590651708677064,2486073775323033812326495165385,4209143639198070324804252408778,3525793483957514632296224037835,1881896165367509749794790808524,2971186667866548685143282326477,51628868207941717978642618826362977160789923085262019471711182,422939871268605222963486567866745278955324070311727207744785521617,3464762924773918239756482619471417243254211659714800580504030528576466,2812711000024906160493820419027,1267792054142494204109090364374,422942884890436422358891667745579631359905729468179139671528741847,20852654580225308662357477175204824,29856964834787577992600490628914138,20608176124192823071773857920719835,422944692891994420368910652371185577049941907143695411518843034588,85080896363065285472934564519535352797,166172891338591740477356867314714221534,85080734143368688331677951454622817247,3464762926782688883774300959303194552380798561423521235226153515916256,70456386216586847059251190246918003681,169496854308714830139764693340192054242,696981374102783355927101626057038639700963,14274186705065594804948363146619334659224280036,23041728506159402204740819974921189,20608740705845667904280376445410282,20203577843105996864890802501655535,37339633152170874706930,276871612173769171545463795,51629088923230987446268067678661154748773189925842040500165625,29856974723800044516414816594992122,769333375801140111027025244248596895924365091422444539,2783043960411833435905317673980,232516304018734896366378183878212877517424950554539066409395442106087075388415]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 17104655923484361790673884224977297299052361971277385300711342959823198078024664995668050668901104517828757753949071823456791430447478147581315351223027750586757276098751405080355058839682486646716430597702992483799629740906368491329885835992159126398695607304812942974336658606347112218774736070386223794565441513571654816648285464388479297770286581469297786339159343201670928311701773572432888839711813362935691113160095089939469261324899244043248840852868015590984936392078651730308410039675606874268597818302561546861115102507125851453619413022900339372549794299753927375654534074451571784940938156390839311797523895439139065816472026949670122700259673855221288723933161344685000584307195823877075456961703318060251430344185665197971351437632759890361103190444219819660817030425996900261784289228594304052730995277243727092650047132312880325647698410885905740324732189224250245814512689720672877379264869703443051258074617406776046630171053406883264420330815670180411370359299992625336218502542217880384465121551536677120629807025830253774967602948482232601489912747045316456272731243077301388120089742673249070331338123547909668784553441501200633977643956064979550763368299327725514107385185216901256001479714365320854831799751425943618490552536495945480919217041678377724434234915764675568281265907036295717310535203607791650456705734938397851373792339348455812804530916962423483668880800581800996774330869254915942284360287210841807342881625249200209486344911096972616285718745248432938159872765058160241994564088870506603119425493706106849545322793827772041526724507748683707044522893464357265179920651972353576278881241119564278577399914619770987424963595204933085422958758308664018208691976488084327576089359827507443981836346900363055012033168257181997840473977613248865020677820749301999508676544685283378799144428957369985428939429087741964078893900003757465335457527834036516224576771357985947399523918251309099421696979366977699386248901248836671856174736827927246538226909634408241440886757306584299857326385221406592964525462396939011667314307909944001938374743293194235755003335625954154894906502105716943041610517983271133571970009943984543319734241586799035152827865859114858019649413340786513729531737559653584008337008312002221087765310440448823930880482003441651135848561574913446045534677901873378939058651117799693665954816520214618604081309658603810174749567631912638665987323621631559976541329478141255132320072540474153002993950406917094310052883432398591649752549732466286216100921100225845478917419991549843713500011871002641694599658172170540370215387302459861146569937322535879647633014148776957307378980233096446854566661441599175849709918669125310062880414606878377205663909059260226400324767028879658316438374836353610508645282016349181866197018282396938180553193964176714802958492934264041014761055196030070951915207322813615735300987738247379077714579792186842097521438189126954799731571894854477547846863355189261249854715227824179176914990953809818346340326192231146289807185657065242087335354672810583670787061732430894186434430096192185133104789642433402350242953321010864291113070372340638814359853214889903502738268211263508423663824053474504626665343937462941108167823050954503862551691415127592331512418057440176299714551650454571946267448061440920304768783503881200959786518982020168086512273633971484568671888011850892746273066565212546847855046315040917187909642814930395758450401744190144011332141285392701030097602938124673911312449386649150710051928870328486260132079817414203339201458508568154985553192726865535432920309216586621027089969451727398688353495266442963979471878616411257944425140)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28383337868228602530956675874596707588299894098920289752503721058666716160,422939871072430825397901810180466621816456586839001452654661901314,308312981777799533271424053,2525699945690716108436011981973,3179184782133857213492353768860,696982703574187846202461666431055875579294,691534862065506381993547226121776928300448,307103758846479370974961057,37488323869906533653923,2080014525801965732132583763304575209905572,461847149182795861154799015,24340129601038615233457584094715305,696982703574088819461061451322748981091754,696982703574088819461061451322750323269035,51628500415010279420057839716326120554533791707334452538940844,422939871366684935020740284466907921663696493883679429132958473645,2139382856949714265773850140078,37340497948865331535280,212796772756690750714387890,6302295194155258683156547177412007790858499462149540945331,430393531643407235837730229,19797890041790804217986280237178296,2476177510334213606610425716154,2436487257009934310518014188988,296213834703536110908841406,3070233967941727076852239113663,374785747035486605189782977,461828554846755158048349635,1822466577016127052733388955076,2525695110135119790055116447173,3783299521305050719057461845447,28383418759587939672004489254914968680958030946069928986291551229026147784,299849025319003227543576009,24421288964529243791253746905587153,3763488852275622205095306239442,3763488851832612035582506212820,3763492480381246611295070232021,3763488851832612105955277446614,232140322929408911361875415,379621450331966117467987416,2436525943521749829174854393305,276871169560024181851692506,24502408684908899866776931010026972,3464762924773967288593256387675952239802520081817519252921989947891165,295005647258153567937764830,37634727007558166060511,32322569069099636366816,3179155757435102593695609920994,275663424097700137112968676,307100808070002313457343974,22433835009961551175144,37487243104964090764783,25680894418060366618097,23319422911065019686387,307100806844889060970700276,696967412583903371714232239643079863737848,3773394791769709966293831425534,1372180684819442497272825114518492808093183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 26856889234862288103184728011194248475690137511569965665402525820443653137099505851109254469283032442695315928671009425756144738699691631298522965638673182000248552471234315836416677507345340189268601230685578557737470296049212642007708174201677976008555597948808356606758788950575711941640079009896538866020120754354550911096916669940546653000381321520269399578719649090234516896626531504569257038653782189868992553790429182477423042776740269358632791246995043641348969505294750651446726393030677615163442846996167954821812149091760730895337441655664422286869551606694806735321686215234512670740487466673204669497324137046605241112139341738567615173867509074137498261481458791760284768145033132622812453078727410632972931690129993831033275250639267154677724528973581674661930054505247792390662205816095773112834771483578508619374194127106637457078030925759789011854819245021177116096437314886812383263519221637081756443589448070386273273268407638204101191467964380993073738460188739984774900092114537643908591146588851456577142043530359563568323196155262323612180294346199966493347219708101583041888077145430423327195994587360955493405465937553516026656009818684746269472990709812893897150046506259064912636650632418984730869333310313860077651259305328097242968285328756491643437161690690519940197761409670726313444528142749692451011488202325371862344249524806000101630511726400539064506079966793974687271053640883254598075605116646272959644135710507126922216204948718163248453440346779494790154911165118671284019187019808466848097355999529407352845321071764583350067031379619465920733227261791832271995478340685030234518809907009819842098689872593814029305658444679876484233063298987787272119270955274840265698531380948902508254123605345482743370694038969976107273300617053263692871958904257124994307465628191963161729503772221159640678601736648286887807402733761229049505199161267291736906221731873859337884900865930130006753528336947987962304892265951421005809318324587306756831310904617026978763255526166970674212277211666661211206065426193133578155995299728153120818717854782416098609298948493535913121511074289654692957798343367716229997592675857495010378369902806823864921999020771494173385476799108653666888821732161162851577370542792477645415998087919954383764192331544824956856250475564114143861931199637568449465738914203302963077627109552224427877164765168477554689655554822954593050149308412067579170022379267532106217009199129534106698292394692855512150187997756462801738737353340933635925670708777528658806879862819741701407269591211589734414101078349928881556836551605148064256150787203344147910600835707831026036714021310213525167920348174935940385050688524925697485576166986185511051754210163045597590645710211109491980251251173795457498079676628087531622783145637001654220284736125729861433035992292891266814190649250590704577865414866542563665384091371605379879388172349554871384626311651861148843379950113813563239934135108980970805311999871805646709495251362567750828054802017556091416018023568669389883404139118229592898033959672)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2832519253416520878227651763713,2971186667866800910915966475780,297422760703314519340654154,6302367043039124862844341154344877122240384251162227285679,3464762926782664366838803394977338034356769016584185378058584003616433,2297839181240535336186712071858,10385851605610567035968202602880692,279289021235262444668559030,696981373372557189079511717144487114219195,2525699947904541684425098731196,3842681952546502449131768651453,3464762923367749332392172347973230906774810161611157225263447328333503,276871169560024183193870023,162184639830051325739460424228714716877,17039707665120274088873382851348301961787219664,253902021709162212166835921,299838398426915574646611667,301049538324314381729177301,3109815400085126236027799543510,3119687488328099291270843735767,29856974723799454220597860818656985,422939871072230258409877215822308796165880845056831812650823524060,1812555803146926324958976581341,265995560126407549630193374,295010370147117773816504032,51628402290386272122843756984182809148119702470754588692717284,3109849250008075445639591141093,3525783811222792113366019251945,51628402230496857716027684091552280677396537174259542119292654,143603999675937392993456383447094885093141444173551,149084630815928278936720258395936088932049835433713,144700125903935570182109203897787239873082037804786,146527002950599198829863809938682593647651953483507,142142498038606490075252755440533744588684155854580,143603999675937392993456440273250027608340088397557,149450006225261004666271122777960017171765174345462,145065501313268295911660068279811168112797376716535,51628402230496857716049464821491251922971196088918092617490168,51628402230496857716049472797832881351619022572377462362283769,295009779797226828402892539,56377825827973983313660,3464738239995111244720844632025819780950316425766431694785089970380541,3367337155829698736953710190335,32765309057824266592006,2416686261453242200233012403975,19878583880573357099700322149080845,422944693161713635561619378106925309589649634792179487696265584403,2466273990020326920764349259540,31732093114755835895573,2416724952245188803124070227734,1822468994720084232015351914264,3549170796561997594,422944491828480681348899513644360526830114957010690755960566095650,513810151120622790387408675,31879288760580645822245,51628402230519879132418434477927075291615074365799562398408486,422939871072418849852771815243178600788917943792691518044099223336,22433835009961551109929,107797209561330271497466105045545951111571096870698,3763492480381300654490329718572,6302310171990930117169492281168948845816154190997326569261,1208826539343171935518875293334841816457010,31436566948994058133302,374784271350003903954624316,696981374102595161235836397127579852611390,3179184781838457049551477841727,6302367043769875817628722043618074849869691376138659995457,51629137966079988069555031633255139977292672746500520853020485,304685907207250112625549132,7789277281442849524710684846333774,3763492480381408787072150282063,17708191078279821278278816928795997309610630993,51628524928949699564568312023399409715409783710956203703443282,696967412583883564673603673563082477543251,3773381491076774974134491946838,28383014287977897012763220547386277593205431983086933724162698183584423771,475120244689819433395429212,217631442692999842339888989,304674101705382887438458719,1604554069186609381551642025824,680641837828475275013869633627040556949345,299839431570735084245360482,244598073632957093009733976497927462757,4129922732009881348442291052390,28383014287977897135437701104613792211434237886357076003740241790277951335,24015492136224988880823779756384105,85080734143402544896157597950016790378,3464741531808504156713624333308514141362158322502758920491012285964139,3464741532411204038951264939743223394959612629123091899218283904540527,36749301304219057397616,2466273990020326973545471811441,422944692965566191009676329948524080744301489400427796347336695668,307091953344616543834382199,275659882034579010687377273,275661800676214423111212922,3464762926782958611970787764410069583330984953651469321815989010472827,297422908529473087269969788,31436548934595548847998,85080734143368687593267697174912049024,232515972694463741771030605054240407285750796598055338808449839868442658119556,28383270461773287070009010551627719346118514994032322013586773895868718981,3464731657976881962897504382857688321065196258728514415152474870947719,6228816243121226863909629223116287410403103902066188361614,37486918606071883734928,769330818173274777292104898413413516852085816680685459,4107749086650343317,1742414544708890681414017436585549544431512,51628402230519878686419864060440247675982356069624792026095513,33650104057087244509082,307089590593983898610048924,769330818173274777958909604535127354938331315926638500,15173064852528383440886769256275882,3464749760737459667110970852360117227882718844063521564008997065236395,3783299521305122723869572931501,3464749760737459667110604540270472874958772690842623103906707519479727,257528799204034895367741363,257528356446190115055902644,257528208872217734170648501,297423793973223808626892729,297422760919513692418056123,162183666145628870042725544627421126589,20446778552776890976761374972977087,2228552017807249618943146270656,217629671319171210910769089,422939871268605220405234199997692113646756802372172950298963648450,35126762546024131370948,232140323704228159728263109,31731696813386354171846,27747164064665387048903,33208012896797813874632,36750166096499361030089,299841940490078486540361674,34831578539479455080395,308310325320560923475386316,259946208121448173377920973,259946060457416992473522126,295004613916182279050862543,285340291827831633759870928,422944692965566191010657611747224860748138032324302151266690572241,51628990831542287642689288619529489385977170550321087117696978,1257898212318317783456016441301,3169280050826692272139925954518,2198842669479695075289219243991,10385802025136883935279261779664856,422944692892006405048113702868254250401340959808862711793701003225,10304702158946406058651975116922842,10142413171556249846133802480869339,51628402230496857716027684091552151914706899724311181843013596,84416120105873029470470410794578517981,85080896432375420562882314982115385310,85080896432375420562882314983457562591,1372160081785507831076795105509058462752736,253908023169185266345754480522927448033,83086648671663730686843616574586757090,83086648671663730686843616574586232803,12750378673776654640990984583382249244804661561561364396397334727917047520624659555918030356389860,51628990840523947605390182232769581903563933064964171674066918,14168810935221840748520,6302295197444038824127441643943788072938709008813422714858,92085665366934423236059777476765331196118861389804,1257898212762012445133373874158,422944692695799073274150120895870039607220995320899700839377444848,10385623761771669292130675460710386,11062498208452790201884288093475751232536190963,188614861694892112805142516,2466237717670549623838492696566,297428516934256595875504119,99028199737344853988243996049248252993635501613048,308311063262366074879844346,28383230021853286515697800421333686341993350260568936480495067467355693052,3783299521305032704646066970622,307093723817714255209832447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15393856326173384985162432591182173458605354365956777757812031605535559660770095752920555497128564180542324164885285656826081816322652307828408156804138031217445722262066500424295647604796812491796723277780498797562125437521532717748177184626209473639461151029928127799520763779341810955194502212993086759847387409927915308624900637479892858186529049265672850329287996236563745336217124522954817937165157788436251192488356625859464159824778753240364578321517615843299383994403515209538042532507975138119709312579026835957951547127460496224231615103200428001854636913076976695002756612072004966256622285088585135334891875757569349051485203644602009506093935790910524239436493900076042602443740519545016298500832111942966570879462299968890804000781836022080627198958875824426854292277676076554269964913392741583101674031265173775484648335145991723082883307325186015380019185575918450372894428155320694142348059871645432690846323184122464115814357449267479705657903051211027092484861976838299218863825092090689285214141514880795003423837028812710003844404799402894236658237858087883264645157488235413309919370023467900555773757624027968975430879377885829246698175370697757813262820577960418911284057772838973081992081356393352200601635977567991313248119179625770371592981768190727473167528830611508415254315367114140951592133488583874778480494395095600146320787515339311400540525412856888803827500742436853052064396304555386780536470956031376700604618030548366106517532675475669329581120717567077186039658015465373879789900049574928298897458569756282914341694830894888419179700537272196968786623185892896205514664299018879034320960079485487550037100417472417122093842129372883049204298656038048797406576196955905402563264064198524389024284862236522705046898802628809597884975715508753741741102028577748992081968601291606438833476785456590363780958745723101260294432255396274116829988089684128607870711871584567530954560515086143706568232089453570653081770306974907026040176506728156453956376815356545534096543939774230222009384576538720547096010478932069853362515565123538113672977863377051545887457002915125187790319961142964887987325394240554049879510427843365991322398765006191224439221269137083516218284831179975272489286334458471164436937419086009796098771291123186348050164520924540369773705227753239032336292917114302554558843453967588392452369380988228116059337406355968609131352151421981429268807445134943549740839087697090265889020781985776836671856712048376148656501282253396320996891904482037697286952389597489746453348473552657651233591050514873548623269404274238587306099790354199022177206975060406817718969994724738812478983474456413003030154015524370728604441662554288242296560317656943705087385390856667579833559417572645350881743006508210910295315694302304737321011681183632073642115935566584458522480398924031200230534741222268133707822417920520767821065317547092653446969130359189407045600810364698744934034375547997590505137495758023740204510584639475411993244432321766903101651096481355037477428201561134149722654418649094241724286274437300000414530757607949428184250135401082674995484565818423035711392924199265529451360543663062620070625799205742490763546033872803864963233489227364240749080328702988050665305689312901512010292950400670173835737392560156282713364370215277436133351755551589891134452781090652947408091067262951813568462891787891955575984527184244815229708224739100048250629551565672816038440454854056623065425258866590679871453261084676199387239870984539569284445670272734363621646274921320474886699687024261513676835365430212078374721686343194943945442017519853203627922)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307095495623888467509518336,2466273990020326973540907393031,3525783811222792113367361429540,232515420339022121931368312962892231366958340120541700720882791318629702344742,20122259995491243817070573943300137,36602447800010035339306,301058835699517911549026347,2476177510334555939558418128940,308312391463996776758845485,2525697520754338138586103816238,2525699947904433569438149091375,203121971530267669343772721,276871759891869938404859954,3109852884902137712962876284979,3654553748068741149434301128756,6302367043039124862844340099303042536639395394930265563190,696982702600533162113296851814684260573240,51628770170146624924798007677194405926588518724383228336447545,217632033277260507711709242,164844231250270890557362369942523748415,6302331124078447445483463873974434400242402959824390627392,2466271570397674122256652738647,307100955878227854523048025,276871759909884330202275931,10385851615281973592885236000530524,295005647204103772118818915,295005056854223827994550373,2367221859996695764190116356199,276875449258699078823485544,1633520203991203492749241836497716188192878,259947093583189105867464815,251482546468226288100483190,232139438260512621669589133,275663424097785897677529235,199392962369014254456686341409119445141,1372146124404754448302574346879327861645487,1901679023789758189140256268466,18580588891685641199430918284812468,299847400960540079474614455,754345309395400682593977508552512076391634971374559425,222469359995307095705198786,28383337861639954971134412914030926206635553246613894822508159005382582480,70455412472758985807693058785398694193,6302331124077287692376330543249457056094522027295735456051,92815524155781964260505274222678923643924528636218,11240904170040872927755462138354692151061553468,2416686261896018120989047169341,1904776275956963844219554507475806094113674462183083077539328096813704037216461137,2416730997464690779615702163794,3464754695844962729356578829442634826701563186032181702440954763845971,28383351381112831016027826676347204230688409665029717068543455028655333718,151546921076557315087465407751392010584,422944692965566191009676329956499854367203057671259117654044483929,307098446670588099741786459,252573928227026243896456886648697659741,1047157852548793273185121626111027229824359136616588546615848480245032553546197065074667331937,5136292785789228894759657935662198731771095680727744818390414856200547,28383405266449765335289513081635284237068692060184478915417693125170602341,307090182313070274271420774,90623271808679954981699233462827919122027901264237,301049538378357577257623918,37487243005999187534210,1904778086533655235548899176315622749947879172666247542597821732315960447059009925,3464771150086257668848630399475464190785762695427331566410161978778104,3464771150086257668848630711685896970214486676927387383487223062503929,391749862212990291990308494066413030471735505274173479133810028455478729023999]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 98216249241018778788405259155442452761287804942763149107190603446809274081488319030053487500816587194734863458073732986904010788448568340519781993110325148400342220854243029391983522146763239453929071236128062466642283784536840937588806816602612165869962085243511694148730731983901555216847095657488150856146259531535423866478137423421454005757302361324564192063088518490414002584437875174060968597844799796182549110518558583768169558650327307279622043521426003234538710447930010325614806410302451640390685871915498966247638164676770152910825861321239867672354945096792735212765778085927972901386393731231739538805165856920708201059889952184142269774167069669463659573237801802955533019310664452551006954068745919215923253076233631961139729015069746248886165401369643395636910278949764079686599830427815197852964868523409694049534218966738606048785975774670698351885977512363593888296736059303543630775780438562672418066135949126714851949112526306445039803200152333515275520050290739468687588726025605288727355147945496780609572469068213474303389430248018748779583073737631061969778679547109013200454069185596620649238017952988915591128350289853077344218940838744210196837331563272677009481589344978517022801923658989957703854549863521095415372693178148051362034137614331627902205911145154727387290104268900414514680872780399853374022733028091284962778163511774499920249334431740672924814022752524445609303085554447701824807305376425162281245534580372986624556699619113971104930117165534434291746408962050823928061870023151712652772357369616251737977372870535166909124740827801549683874466766617700278514987926062176710511831642146342227632112678298279998335281398639939748628527341449543326215796429296412999153439723484469262518073435495677041697413430189030184861129671568576453278857685925357401513037770920894875465311892348868027182282439424833711769573366697817964766392673493790731529995914371343493396224967239031985861508993185601266994529235762465808078138037718220409605467714425222705325956694307667824326966372375403782378682368200561892792509540757349039725960786204355033826130324896731952704516275366476198728655099489480224111794143666107413968257118907684668977084220515996811969843521529226894021515272627703108958789880588964763222515139005537342734694756496057994864531787744398097279817657439159064367772326637985496556408552375854420401007199144838079612118124277403860914849036467537339588374456208321529625267015494676599424838330081020818322993937693388367205032155823917622142585415595646549308521294463405689691652988680946490905315084754647252394460916110950615138090524925616630337673245898657190175619257776059335757976493347748618834447819817843208473926514778156615324354363289891384416538545283052969187909610097191073817246327934606469283655017916584760056552388741659482803562243410236577077197548741610414009072601935032042161998429204791236227915931698346645434438466016306325726696549179224276815450915599462278956343306095417378113483645196490469080381423542408823342765059637709914825997967996055257808714217441599251495515097416759772285)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [273244834823031467629715990,28337225564670246953540,257528946796050266359767733,257528946796050267701945014,6302295194152448451655559638675425941556338095788266758840,2525695110135119783458046681788,24340010752750362510993420037792447,301050276302181319259103948,165507384894864844945265952432606913251,257528356446190116398080741,299836627395369305083650790,299840317194642992893010664,256321348637542010306765545,28383337896205996900209866262443075453315947981876400897171388750846403340,307093723817714268094735146,1257898212318335824243342091058,232515751622846767878430118811370118979023116027726249508826247798769921205084,2228543553112470649139099870046,2416730996874286876269943759786,769323143817780590337190538133752006751863873723605950,167502525002367305317672434099403531201,305894243776030252389770179,2080014525801965721247528984259043729515460,51628402230496857715962344560029089313229521878882255515100101,18824027328157957710566546867758022,769333375801140109032939851750037853974338703563006921,19797929612346304102956218670293964,6302367041941526736653094700682754844393351522337311597543,422939871072418845102757634996058449557970394877703300133071365096,6302367041941526736660405454659571881694322461168853492714,696982703330749425451641064552421783806961,3783299521305122776650426033139,24339961177118580614634365438305268,28383337896203787335879084419963252721047516014804555129071524128730031094,33507798548936882687172607150040061,1904778086533655235548899127275765442239435705199142673787927856516308537183740927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6798826824591705660337574979494784686381245599514413391871019714357172918028806388555208315864240114907254188596357036602242569241838108509386184079034937036380594703595843202005692534826437488205429520420832065493207973053826770602189581678206456729361867865712840421114301805425849557052326911192113887948615353957390695108088232285332562244635683835831512014672805878549614702150070740645169425542747665829202271318426444690910470113950669112992717251380658419038966596308867746902971407022750903255819588999407652000015818889725717888244010950301995751382650845200139355752357205553445639849966859232281162912431011458786739098060174065206137877253232525559953649068665319828086228493027541080522314864664353328543038536243583519107291504900332929303435707287547883761215228493557789879874752811147627708537717551067281857905902285139406543203206525602807643576800182206966573707375530478911471649118646802549375307673515484011339741238303376409287337094673218801271546952449693903025888766379171826699238353910470949763050357970942066819198010417242432510424986678065075054340231253354543715076051557036220052504947711615313221087504714065137786125604108610263730670897449649550605586012096867499066676680520606969921242407663349577544824762342612969117782462155248366609645214708818015734885799118877875343458704173799483466431679989843232252092540396842852093153093714259676899696109106019721608717590420053851844945303928796610085883039508698187399896641606928136247042087025227954253546233259898690163646189474077899604975236636797120806036803308614257130732749306781984537823462788098142293875465121923123266401494945368338277232107073585924523174346449894493005735343865017816355321406087076152077311644149561956332167977541699037183921448700253691141299007093495189146110740960370845750147981659364230753224780253265024994022372700951827292071454519935773963996499553476023320180405792206159449126179180130028659291012309551293522426772912789144623616843455170406848712495431418677593270108043096445985525522521408493275166600297239890254779723992010632596728277987678200829529073813815896862482032071095144691217663580312081630792204909391850801771575105328407128871648199011091057852197307834923018433894173049727471321464194572853520728350222851635810570119638571255246163903426663776631947698102116897700252236035418010550326486749577593769325815499270035117268815989194295634268180238070725903150413101055954924459889005532428904602088727396464233121390185864514450653667879633201050741449149946252468272269609247107471729497760021933228088924434641786506259211609930339705916724465685036138840752966839100508763459110293580458370372543820002241366280027067163357617163880254589241474512174017248487738170425148811303093189031768591308432329535795286163052481732945251359400662056268845661708003203249470745611431000584241623891316882371163345099737585318887121606893929238319967012694292856640169145134686767342486232909634711319403972217408493)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24795162366590891303943,696982702600533162112558927979952511001616,93911516579318919718895323316367185738509623665863,51628524928940563841126924497748737348657526078489828127057099,51628402230519878552582719115729771384258160576548650357368012,37634672962157171811534,222469359995293901565764815,61149518437970387446862592061469238480,299841939787457571044500689,20447154954256502023191889649476819,2069085620035798989999774815437126276392148,3209062893137841020540272193266727826973456481776502708180677678699161505837786327,307093872112330767941444825,252573441607618231214372233678394139866,31288920815652421903579,2228553225847589487036609438940,14273859956236839295439435010808968871251191006,24340010744287881575528233357944031,25475964284228668315058909844972768,37339579102378276300002,301058836564314606005331171,307093723817687866930767076,4090301392622498481245430326503,2466271563903735654562407261419,24339961226686310160317237124539628,29858014611569735651398727828415725,24340010744287881575528233358894319,232139436386788674066752752,20528274684314352480884928457843954,29856974723799011120373950611498227,3763492480381246631096749008116,2069153403848387370243707879703593044190453,301049243176385011509765367,6302385010010440304741216033553454000556257340604761449723,2486009695022209477409674765567,297423793973223811311674625,276877220794718876200477954,297423793991242609478182147,28383418751360416860842606679505040549965795859887877027498424043551761680,23319495089605336671511,31731822944967077963033,379619974628471217819821338,388082455365773622042764571,5709557067813683773750473736338643430239380791,6302385000873646258796130253610943286609464762230222792055,37192094951268534363513,24014927625896258540359340074902906,276871612317917347922945404,3464762926782664351868641187154711404392714323935492563082385491928451,51629064394321405852214751335148416799945176312395442165294469,7356864657108652269365480748969000631875487073963955332489,37931099981980278465930,3525789855851890149130914538892,20852842742269378079185035127432591,232516966640297497367034000439964776211221928593558994778813061518255449351580,3464772795591329947471442884043822407245264698823083127315714687804839,51629137927167507377033155010606843128921103568350088837637568,4716004357197759264684030033190818150564990866597293053824451952359028953225879649775207154360357767628629503]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 64252501860549320641681566048944891313826538719768283500781454169978385799856792008983363612647070816475653105078708799106763776573904732905363258687093137650283615243368230619774716706239190308007009040240394235216425131664437131424493043176568546994897431684367097106303709985498574687062382364005799790801230518416007214990558388912107644134457407738553770296402741933405676744702105402457702971392929693868273481602463793310490897001141000771509623815774839878519184426899544032624908051187175491083967493215928295966330071690318860848523735308741918154684996682726875476589525421161283786805674252427046281322499552651822432616119148728675413872368066698483187541463250745926684247143762744657954895385353842132042580260899022454449596524398907369812980177529084694444153992129696350646954913152831079415988832353944803229663054893606762181208208425572760517227179857733119616242048793255873741164235520617635730773544944081417188288648004504495058668196982614511304377670868122791714307561621220515561311675475592847041353185590135442425023783620068169525758459422733818508518785705479696187599030317349496821060438946091604240386636096847313432963161747480889387759788453521562035192931466632613763962003224461069987839132136103500003649840224473688200291493249239905223266619294505140865429704062298924481313163987814998925609741794200575392258444650034829957546468318917913794308963044533590668414032664502557780882009104795400311939897894183328911820008122174830579489928310241513980487171816947693457262259396810211073791682036642473778155071427143455235662530761640742342076466263599376001893464390429247419875272259884446023300491464884484440498469100460786217603494887249342031037479713647362945675038611913273965480280545162677241734401681125356975215312334521539982311813457523468368419768677918468668186632721226820096511437776852074446334137421035762292871314615345188592503989828704704279614296396848147080441277992160471540335053072810064597928902068424833997407582102954637538021179643567998121068936279929143993154824774349455779717398101903568043939234321492730317791238210328946330430608471230047295610308485301282027738105919190243300238926806282331270326918791998150807870324826199377640980183057931907187690690349811860244602583590516137967021312011678852360221810956344081375433481177795448493803057277747076866728677120183463336843350727947676791374788840168378982041093365901099524921611380440425105829218576536893816584975646256086567776199458945927272058813594289339432907923156591524115265635450605174301962527367046553378721503121675011742280256308723047602681454418317372168423951117998204640648611586923409534263565068248796436078235773756189321899473839436718935052716359195971821365408901580098913708219916189538924839901464523241547297891104019694529854032402908620359182560050653360065543992210573178246563859552523078308742757982643431958855844291084147893206538521639277932758988375687603753362250219510655919461769507975784125633565067883258547750192063104506430904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302385000873646258796130253640657474329772732715325892229,769334106551958771825699493848987230349539430960113353,20284846164661863190820631143327434,279289906697023172663289548,232514868334176650235277719566118611399913706162455679335679129862962201142999,3109856503562993133414639052505,2495990595001978371718526412507,2505867516734332337680407635676,232516635369965991803309126330671812808044050849620506188666527536392992892648,208698694095027766174269825507474253545,3464749760536592411578597067917371966340073518748246189786147960825578,3464749759331290765744664326362128619362330849856747045207687176824555,2545510613982238887826297333484,25962752096817538851017276697519853,2466271567593102496904482957038,257527913670269359289575151,92816461081100220736602829895634927973297193428721,26043881735236867899202532417644276,226096285172231957805475573,305892915628477941418534646,167502525477800362327216089487285266168,232516303830015269696544447532979658361448360446973218783054067482962691532542,51629064367370945957572607609745644146830625462750024130766592,1388518230497209830032462206716756895016705,379621450331966111025309445,696982703574049205384822085774369082189580,35450833960540159518743138344867671410818647295518716347789055671335593756,2525623776427347999349089085214,51629088923230987446268067678661154722176821894320198656632608,6302295194155258612375820204438000106514728899271771531044,3109858921119466405711731140389,276871021986040802896422696,11330118039870736900258375333520554983353329453,295010370147117773814409006,257528208872237526721668911,459410260233473144847771442,25962722369331634563323470496048947,3464762924171218291662116465692619640164018336614822508897580373944129,93911516579318919475149872870783166335532386199530,37930559332320614262764,84416120086088958432476980157497255917,32026394321216353249262,422945295886079872663463570584670746951887572676358724026290644991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 518131857620485151776947828569693649362747742958695003441391745528151233111605957887756303846019829228226412503015692999384463498995907116176053167219741888307784696345667044161825218046249433629607356713278888282552510410615113823019370174251418223992911601039828700344455111114677841607253550143301544536822669406644068007908664234759290595445231942086083150220464265650541065126356443487495357585882455851903628704637567114256922104755110005053821405741219712168406046582360503464058679833806595797758261542736828654315886875411615031922958879312090016257499878452056484951568261657507910383858641733084281720800863178063583201524542295274100006166546896279244304002527507869482132439923792497765630136657996489871273280206210539397749743700040749405596808708064049094947499639462430608302199319234716831840064857540299605728694695171483066916871303273422308553070124429511986094849718503491716133918400039549938968531309332346551827437520148345858888001548626691348642658154274760275641186332145385272376861751310677609555744557799986092420307901522566103692900388849032534199486257021931886568492869592912865423211724805869384857036452049240960183647813619392963941824200248565928783139647419814864046263184415586723272654982239090606270538923674817092617147721466015549679343982698599347053896034241212881497289450645360841365231323464217773715667304724959325971358851586371453236750958310169602445639261813141580169935493256765365046098755633526658192819720123219449583160835800891039885875200112396684217636941008791402442141809321775467974676089502519301701672836970640747448131858049274744454152368197639474274427062960426530047199951672554094816118653073288866321605982989357418719824653010197228849711906175158322144446723207030101642372988181034784779941123810855070974288154551081209284967132342394046758855975182491878511677437580345763590228499909561239983888900921747605229312603990215210902957217546131169880261367844434037617892726088503825078588114070154993823282047760079553990438508036817585906810471333197374762933743639932418567190937629849860864915251627145211622674426377089371180581704467976423529095459156978414609198845273277572364843729181452303507903411885123011358917180665955502050958157447321614097686487704537935811169868806959972506803418220747605535866135387866794672222440138176449137319588767318395396224882383796653519101361087467101656646152216802870829870093868489903152082795689631741476953416416099426501982053553463386258510649697047369888190001980438038998556567263949116438798572048523646361694878843827007987115457739862882453530169511967329200835557583485772492231513646170141752890950255290108296499843595336534988877753532200542257298634532364541478255839065904080634138608921448963488920394283102598863672232641689374210144207197506281832540544769277583209433458583622239383983917952464424428563810875134359497631258950544881236204107150224864207947031195375900486553075880)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [304677644146914148392282211,30107896884559181424740,37192960029470448068709,304684728561435147316406374,290170534095339431124183143,275659882268902548737271912,290170534095326230542198890,166172485690399667443894345171471870060,166172891338591740477356867312026036333,167502525477800362327216208232658151534,9637101284108526921945626534479701601702830346263578421362,10029420142570194469685363373430180752709227561542580578419,9735180998723943808880560744217321389454429650083328960628,37192960029468032149621,2486073775323033812324343785590,1372160081785507831076795105491464125589626,1188376586758293921982490325221840989923649628986812540,151546921036939606610116493107076180093,34977837320018503051390,2495990595001978371716375029888,165507384894864844945265943636241459329,28383378341060301733802383585287086521760253612926343113873626519456622724,217631442927400352914778245,167502525477800362327216087286110660743,6302295194155481755958699696792680300284564485591893944657,2466273990020272877568820816237,696969406425897053925368457537443566365039,19797454239743702809986264134232433,3109777922941762106782305298803,6302382007718293005106952230971532804194909565303980992938,25962752094399687247816815367072171,422939871072418842908899345648402450402331758639911645038694771116,3464723423825255161109703439573493603959351951929984597339110537046445,9612581355454672700211892982045348643593174781156616743342,9735180998723943808880560744217373378282673910931304917423,9539021569493110035010692324742133802779475303291803838896,9833260713339360695815494953954993166034273214751055456690,10004900213916340247951629820995832630893218322905061304755,9710661070070089587146827191782973267638420411445809686964,9833260713339360695815494953954998002327919541220497861045,9539021569493110035010692324742138639073121629761246243254,9637101284108526921945626534479758426824720933580996782519,78143664697287557406807591524287560115998305178746599955016120,422939871072418842908899345651061230952069330069578211112048011705,422939871072418842908899345651061230783701021212813353815088998842,422939871072418842908899345651062204646412234289112052253228181947,3464723423825255161109703439573493604689687065970301605573491197389244,3464723423825255161109703439551712872641147134282998319718970052356541,855663428366977882680571986706355148183133107281354218902012327478733841778737949973606401578886484502974,51628402230519878284777752154670253380807746838569168906135999,51628402230519878284777752153372347534482896696313630576224704,290413231804744997825953945483035836279134005862958928242431217797126857304514,1742413216940832195155386025127122006190532,51629064367370948589392685206661108978455779676933506414848462,34535439787402737396175,232516966532472522448472170588144562032637031959072961387184753420607614790099,575684125768015729429724324384147810023819818047851935558113296090184845990056079429517245289564548278767,1425324858207865870186414965781615178205384434421066981779028147790773658137605214395766786192227044322045951095477513729028497254911]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 208109535057755009764429777579569544471985081575449420001108736801504487617853004493769101122936883579232190473424018630459514324838630751021850298797783472239656949552000078573131975067982300663384406266763626963647327756039077631462395229783259632038866754422553013395530266982955741549084080977270340384803857791330534162757490477022824942358344729337426433449590890213447604564384645835774947913451038704700834033880818043983484492122088899163206126592201417281906325501333129137520235315438560258837767126870397302864722357098164379572859553366571467260048852655274578289149709778323793560981844179040607809851428138313480905493042896975468062508557100592307804401712380738161769368557448959075952976950882232555079194669673933984474053421970731191131758729479972583515797359410764850966320311764709444102637161054113528573835713489119365021313395473192576605417108058823069075142030657954349613285080313461599389411230889438549541907403164365510431027847921890689756061089556486832624918251426756787311530033231331937704251612513136233956462462123495574432292330258199088290271039788106654370297246395949453472117654435186654119968851580226665488624203718201661691332686146430387634830047386593972697039036917928709195756463683826290234847644194459582319575088779270349639710629171265652954455646130646352794311252783110657788274232219536736853582756164128991014021165797919417742357148835587356355678999986748872412510705596031279083349653633536493308343036108219261331821585433635876017828098101736513676483074989955427980398366519188438153438096327781855597263595493089409306585408944991896255102162079966642168381773810781880988492565530397209673361372899342718588446595445719507825172164809992396173084136155298411615017512565855073342318492060953116104957879544775539081592554659736111900353217763960612119205152727978375650560577530621203811784908738573064372378999998455673509500121192053069309557129822789335251253838734024791535567525184699492628927296015924052626929416081902416140353369290328005740456994902971505289063678442546505242337960637344559139326471412826457988470852718716615634353026467750144058887955605619336783043356319257571729572756272655547722128953541055985354889136383130860282467314381797075529271122435432373748245058457993652174511015991765673890048652545283215937250484845732754485425264439818475278062914979965432006540441206270776281703323838449580513613634785837268228425852233842574382385012427745685596619239048153470820100652555193797380913448941805022262294963382614579284064442280888096029527671309035976252303810055482975419017740096563802702114738817565820621685028530478117786612712990633471304001875619821634213725879182404047513206949257753775254634617366840498562282942722126573579601718769980132016153149551551302080852109045162245507783558020240035185130537562896246424250262520390782754094703106891059797869969130336646643655827361944642605115915522795217570688853759930170229216232224496797746949019516297131539963999463815050787067613563300526234163387724765205520798379488427195563851041021303399179995816866056810475246338837385347468940)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28337333772007582902836,37192095160176280513079,168167626213903181131345639724950923832,6302385000873646280575531451354334539498741590142802635407,51628402230519878954028806442807656047350923720880477397494442,252573928623278292400632431446867749548,289508606498551995181750604648149683779770074246932190526654578033903862196917,344690774025710494563296152191352514866094051314151521826708582912674963040969,2371654504436137944528901321112492440453128019095286675578648274839383838568000323,10170174393223151077390193015368529410272996252,422939871072418844006631303539412915006554577595664766119609543583,51629064436225579504181614844781005154009947047945139012414435,38633415945257143981373328434248709430947059530540136233556910561416946338929867887943002268224293600271204264942,287758586387105632583101423,70273874367888880538756305564247383496684693910532879915133264411665585053674271549923363345266977791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1217705763359951868116538462863905138962652598139064582307080408324827099084513377508545449536342736445710784589388676283078811201170569504727851771854196082235451176060714855413148534769799173936498933284947891858345803553557407880858582817102791642374809606966618119094050697585952014270964492988018378596905266475445788695018139745886135802705835126622652461924465305759069581218469418581969263373408375300865302285615219377602623361458171012858880246040310649811270784699159144889627219027232549720524691019519378916145876557819760642506391565238138797145726295988672484128072105926075937868837998466505959336794323897819485600496633888434726843287605004747394759575920934657886148204026106786809585584992038817071968856475886522071806976765042827635941671773728049771256876526052077619463150561371355495700880129989472980850883243521943195285913202820712532338124118160120425627016902963501828753600526482097209355742786267614140472222129115372019477385923299846222534886439504362993145568885312555108448013950977146447800056989941678209356969619946405721937622965460714570898868699035887616240034986806641748020964010982702586901801788717145887827694347139473857089963956467557047560228699123150033580178091384434770568972852439876037502461727030024362491227722088447804108927827354079806488784586243936977024941538210303621226305559656917005706491113783224715914585845588244192529834050658248941175903074699876987242141883381479372052012214435658256552825909982052462450031657241646163644145785949682629352018227101690954328727319858192500279139195477379851448030356824517984129244816450784681017797801451942505329588824575269865084144539895324736456216792134567097003604879997623487751077827703973436301450174791604244649969594850832906754123843304025871043815855994625458777242379160020008185954568161881518613048288337818762980561911625391149544014313306585370795878647045030140510103258484076004919889905162670478173093537799512934930611738691948799172660858443395353335113918335317645501569734123032191634369823917790574989550647535158145564804955713883360788842133837551948522885933894592005902200451165425795505130972548684508736443296863811206100506238260275215164577945452902911362067994782244675002233173948159446702831976837015596202786900320479291679453525522128106336414264167224052556215665112702957822881826778998283161755918076312342239386147503625346174725938741525739451403053675878997646581843204423773665700516677455298081646386524512618038589332763573056756716348426515945237282720734238963162907720137129423935143263116068961923939799577233644583172240341988498878210903776899424914481166740071653292874681638789654151858882546391734928409336887688416391559170507545954298314268062688107244524184323738215129373498483869217004796699566625608506966989549529275535751383298862811957415013031966293054523006551138447757604655886774636998860986917034111367027548)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [487120977369307508356289656267617816236347217703618154486964628641,769323143817802384361438005337982353734830423526518196,8263985279492690504856547598153024573180440092787070873013,37488324008449295297975,24015492190628864552934718363151800,6302382007718293005106952230704130501120359277108432481721,3109777922941762106782305398202,3464723423825255161109703439573497593022850207545861250620820229598651,208713946784002256839533280177427557822,310727143599617570201284031,1185383431405040232806009178684445421681588500386196929,3109834742898240070094595468739,162184639830034396645680959728705973701,232513653047103408372380837661892594199028101837393355034270874705635656478150,301050276248127121098681800,93911516688192661539902869734341254085169322044891,232516855902262254167695227196516259424965890528718874631305332371292844633567,310729505017169330948419040,310731571052505586418200033,301057655846588688633408995,10884026937243816481697589070641883358520159722,10884026937243897611336003677233507154977893868,422944692695736213722906963841607781424430373289222807740119526904,4715997638236939071871264387271313864260253862566998667272613850040850977583416197032115595197705941159423485,30993888970496115055544550708588031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1578116164903644511509805614292262084423254905256901958835048864106933614613165168997025478584946418146515113882370905670751687754988153369922031240082972793825946035897542440907111615398004723115272838731985650418814351572542582897954709774984208763441974302702174035172557264252817953991187602301301400760898247257818668988030285267609275976684869712894135271954033692680432473714537575396476960406284151699114709335715090797502019427339834340288959124662281246485568342603879570681587694896123985306863845578605720150824366853407575668436242367236114425619010261634715339760338348521815302992895939553129162468984446282082953619725263925364331882076513460823012808709333525003616370409919687247590937182228014468862422672168107074755350504580326297284677423838890511442681143972875964255281093304509029676447959734062319323112983736086487706930631263266264883727804665914075099186331413628001695579925928188701924097808202440626949366941852812044035873891766164200803694746967166999746947504581585869983545511323445665292720334084033241486421317822304220784419145547139341992377977206982328847339545948949588457473011904413289522462605392857739568688702797910246948159667831802818336423070134875452210378424826760103051412281595751529007585940624617855639250411083955616517328569933270728216578360513391656621737738095834842138619444100301055640656014876403626904451186380779515930120202518314596561993318438219854435990371246394738744679807085497228459608939697515372932427462393693850480065155445342059494821889483186404737257265856689204112296376284686266650616608512315155041260207455373481885831561751608993887400654713485709203292733007156313891002916786955782423489937300957179124917179297318434356432121048220503030516559444590939610947588128358296178169941336851190192867305330831841595630685847781117497180489016590595501731397673930184034834898589075776414915519163525621749027783904874513770583539862923148119529868042887027423259705255535685476064462601781043699757759148518148220519641875881204834516872449979501612258445936392418879350561857756984943593973052260247351956287854677288798614197098952658102473224601772510510158387511357988102519691835331716495896915303664446083804658749624000133920271188271620489412852016326592586223777212350296567654003259201913609317498537063274777050051119379443048026058707095319724584216366445467857103807890276619822194356125138193563120324927136808530827280314765253395317600333731770361956488579459463911159134626991794837457117684606777613073896328555207253217947109294104750648513660548008519822267735782073878238245087186667696878469735266931519851197369519109258197344885812825856768730459565398746394194716002778979355690727547019089699799388738043745908019365941247300471324952071573198277248682315645106156153427835061901907520812415912771493974754622882776614632)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302376021407586497727934898099184090537195216221402082864,24340129601038763005572956227251761,1383048449991718703968328695541619619573299,75110144357079076757814538012160077365,77103905656923706592079835640368344633,3464723423825255161111165253459379546848320539425394535567823444815419,310731423478434250561957436,310731423983055112666623549,422939871072418842908899345651060094968763216719269617169479118399,8999583139108317156868554171185229806439325458752618278464,2129510768263911259776335064641,218839925862992428948926018,36749175161640532422212,2436561008569273250905637695046,24339961177118580614623372737949255,85080734083975371739830841334800854604,6302310171990796241919568777874914947160254945199773888077,6302310171990796241919568777874898022198780340391328001614,6302310171990796241919568777944250469692612772256697200207,6302310171990796241919568777874919782863533403716472712785,36749337333016076430936,36749301304219056385625,37339579102378276826715,33797732176031713472092,302267762221753456221335133,308310325320554326405623390,499300237109910068563390047,301058836402119036642307680,308303683645916501410688609,379611415068972046080716386,3644649025913053013596536548963,2416739454484507192292116967012,4090307440055771812398194142821,422944692867474499388341554385106262317103471780190568025677016678,20122259991862400286769258042109543,20203538195173783657722684865162856,85080896313541645765783302704748047977,253908023169185268706937721962045550186,85079273245348761317871070309357366891,301058836456188620181384812,301057655846588686485728877,153552027870888401300794990,6302295194155258596042264888391696440196748597879320784499,10304583255039596334212659381972815,6302295194155258612377814857866725418934689995133331877744,10142323978210678118726260724510578,83085918386032233683047832667863658355,232513653047103408372307277875931031533825571708626191318477884753946939666292,5174360963117194438887455758878790776087785336,34387865826016434925435,6302295194155258612375820204438000106514728910268768104395,3464762922563471062811476956596226577497968442741359719916577867706335,3464762923970351036130839030517984337586680576723245617131057388629996,9541222135353041843965576821821952027566318601215359816077299620134235144903212728620021068006809432051404809952259523936865270097593856068948897791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 182162307655276686643254093470561837523913969526116219909162724720837247299887316545214742289972050523040358281107627597365247178810845246649089460494430141358505022119210473189502677848601574043148047902017954347593051452333368234316684867156809161266310621682039317331034327483775701194291097238269183439876741501333139417171282541372609361203860707743783038546474962137798598990181748092275811682853011725945937628259439871618041628332420534789321278615156943900274488070006194442351467992640214537072997739148097781899374819738768738391084887379401567850120978983739249779386284051268652814012605572196306766614206840320512609352288118300556523868254502890146320612574511110499517811135365082098984780336749505467998237065703277384217459996237026380047007793756449878235211956156847504862189289283859370600897668344996618810982944402724807516444295194829241690630507282807868118420957733959053648562403240997428852854954587408000519032241542872013336396395450103559651764040355524283232811044500144477079891045416067765722844517888884621729779780500655519084960269297169236007591585469491889232554503589853371935850404164230684278862312969550451477898986118405637853898158856731325243785201687465971782096815091345127304741752900332538891586195525870889120245105914811102654690874988150086725057706199150136978780286871440964589637938039902802127572285494182179262446579377987523856425318836323087848673054815781208202377969723048935166080436296582909457138317668071911909218405731255746398961906591738915963991074703274841345758628625983258713103827091112075923381761519125416538519053748299573841053427545402465337522141559773448353152120325639002229307408426946966026705460998724124379255377594169796923895829649998841641912103676404062332476629664659137743409756515476629169477532771604494116566604667828186455986328108301183063249739242804247741673150542089232576987533800302544606454390556471888530672455897677993272914264524319463513581692238852231222939545612616336149475357854205434323458146535336610688152406199365756427250130016315817184378925366959012552963771849891625868255933952154458388890655338855808998235769990478822246028647141241590201262421420220564206809404118003726644683148640418997524606136853642112965660273722476168192704636544362041512102129095601034234872016161817351461634246291865370734006625042296395683883275164901984064098023497929452487164362672691695981659099317737554653629515511100793454574141128713198651593792677437751995425847377377193425668665041140871562616501014186119589157669229878098094310466440209702645841276979205125677721439288814680880123789949316969450291834272169745233680136851672585828303545916439938400666109520466588389128468088647528956107991495462977085389972598392684859326200179510218724089155213009088905216804014201346233032226234700993186390096397895236595793983748235090997802841355468280433248861721002769955670660064536059225201796135032717921289310669565178426259972484619483726303148038059859725762328580107767562610697664785986546171149658373481543759427700567997)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [422944692695736213722104120678250314635982475920576137685129146427,1257864355311818869322107760703,2080014540567569833150925644613477519568962,6302367041941526736648442159209571700019138513862774927491,24339961197672090489566135589187716,769323143817780592331032739799560559877286242586898565,2337507671391592660293560709255,51629088899284282583241775152831472631511880806482102948638859,3464723423825255161109703439551712874669625808152584481327341400895629,28383337868228602530956678432313792237710154089772975533517189517187395726,13203641920893782702312004390577990345501225107,3783299521305122719464814522517,31731660751601301827736,24340010744287881557513834848465049,147223281704417327326219532498511584881560998734621165007942728486831829374640503235162268,51628402293379430509385407771092875868140702236873324580221089,769324972166845244374947360580429968887833848775618724,28383014287976490353478235612744589283749912432898978631934790460731994292,18214425616461971910991340514050172780933737922115055664957282652761770479077718306998,422945697032073741987406859598557380521188100115145386449870172345,6302307178834461662877540932504578201423679862839900025019,19473014909411644491352796263002300,1306842482686674560739539740471879649374398,422939871072418844006631303536089682728081928166638082132014444739,769331915280915244595734331480526529159613111923552741,769331183548684110018078046223792116019905069835530728,3763488851832612072969928618473,6302295194155258715830301272076740750729529978593692004842,93912497991788045916078737634422292027512848822764,6302295201828543763352046133181208571477989011579785884141,51628402230519878418778251910282720334456048715227107601166832,24339961197672090489566136931365363,3464754695041371113576337311904856915587357699909527396904392958849524,93912497991782728273691167751927748524390049296886,769326433668504356007804495896756086953343258434384375,51628990822562822698134276358192277353681088697252440270352888,422943688359458553680995721038155553179847070985008113198214590972,3464723423825255161109703439573495598937418067099972917142819380572669,6302295202194276006386018699768097086426155021669800260094,25962752096817538850999684779979263]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 77435550122101732632356098758462841407931060147208756245908668061271161433562759039275018431394588308287375191165564070145949161089358238337082405224457818660331077185771022304522396144511889581197695015954840978521943209357901463562929431229520679030467737140767916040075980270374723396358737836010911308088467015490764621233025565215048764759889944909280501988582251063621006861393879274324268523859479475334776608308296442414919999464844884308569167403153494846427258060358995842019003993822450349918279765962475837902705473120918721793286086024333952649012366076036257964379262177658734820329248557308821785151815493112644193970919639766038922583352607744158266836708167594486439608458725483608552253555465929325445302167275726245506062976464735327236478442086946464613075827712192385608178537389865660451990290261972176973504072384628963025744498253656389113305875455008236492226338854357013744235152117328320230572117980793472393035064106429449399520841471709180902414752839074085095293701669468516399764659345639576660960703196457370631759367585480363060704964122861162682754637745826758070327846948538609390955710699592657282122834521166178450482543909433585672864526514901250210489111617884251118098353088213703753660250485258885468946261527428374379904683070526936519450817779204525715004133211562591340492399079054328654888641544817864845331011637559868293500199567884366242614461716937145252655204088688184449389008802492752179081370443597958718405337155952369005364592168072119178127769094333599625562530671629227412210133639758787413748383949176711066160644764453227508578901727107753378973079649346745275993250647332455394063922536902387385634833467471769371373864307603790178552071548310945804277189738982086318468917037816018523917634889975419098151821109344992830290232192591265156048220274740655006092799108947716513632941854606043294232814605424408358969646352727827396983929799512068378509555185321088524966590136899750730091300503043824800807992847264895588959552632611300957709492669775145070275544792419790876497268658326618711629795251472518597955864969971412934922117406328129190049325623587872671718675367582193355435917930536350913489644719620373728818011926586389758435126240021640485642527310208840587814440276117940469191952971361439370450499012096801871773078109640651246994549034001158036376935902041920656834149344265524204769493688517917974687005803230825668125702789506382436795418749453443568900740368659012818474159107932887425696233477483209689584087662868984386782582904639216395809407847857550340083448774189399156706531769052330063270607334936180205786202118919320231942041595493088661083211258744957491245939313178093902523707442156602876656413537022366276997261982331511379238566483020938854049561948910505705805486419715390827816087559172694523299355088115714440217523785210454749175663385967162281290459263666052702218377967955320966469822765960789427726568879958514103225129)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [212686865177129276496447943445840835072,43204940484966876809023267388385047043,422943688359458553681040333425564778585882837168314091212486652422,3169280050826692269940902638088,310731275958742558641893897,6302310171990930122627967776293873254209446807359662240267,6302379024064172433825162257917479046380914425815727780370,6302379018949095147249519980305316736628387725692013818417,769323143817780590337190805528800492393992254938427954,2971186667128732985179490136627,310731275904538834413302324,6302367043769875817643344282005893226780456867615800209973,3109815400085126236027799712310,310731275904538834413302327,51628402230519878284777752153372278209840696715018236225565263,3644650234838872560057064108627,17355315457631682998780282162670546285335375539236885043194780246022635825498467890200935920909922427921713966747190555145719770216215162,23071097864217827401458151688960499672858266765797174318773078772855738662787748737701,51628990822564284556578085919729845037060746487319449040237242,297428516934256602317959868,769323143817780588343023976376648634967121425630769853,422939871072418842908899345651061474430116256718170678274753737406,422939871072427832242682377300687234549529740282916532318350258883,1904751845761871121386744861042211726160248351630887633417781708413881061875528388,28383014287976691809277922636784298825209119136757006311553482581050045128,2223440627009518055540935121344015232047575419311780340729010856517549378016719561,34805456739543846801808093971329738,71783180135056067456534819369097540300,3464757986050338588518339068784441482062185058493831020058182426211021,3464762923367749332392172392585601698540838879325453827070419726152403,1306842485850750275622858889197154733568729,6302367041941526736646448317027718977757667699083464586042,769323143817780590337190557946838298406471463276557229,167502200899823163720375942702526018478,769324241415906788228972833270397180134167310077539247,308310325320554326405723056,6302367044866180495159252681523912460375800070516128527282,46051916349210466844925803740090456097467076284276293743360931751354971071,769323143817780596983574212988750597178817908290532300,422945697620590940699500408388724574316499705190504267506995606519,51628990807584987026656707270122442195926942967352174073787385,1047162329732938261157883432952361332051713254330403195942663496730845059572988255151167288319]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1757841089915477030444863214218682962342372572011797776102648913066949533293119400406542239566464496070294061021292481171391699715933582789641659431838980953697383659202771252956473791501708030879037143047957228040179688252284163673597199249839942330472733300606452913671640471494316017265128605102061189124724650588273440287730932083229534530304346230264743366063689489842763263189689274897486804423273322724084014360849954298551927062950196133857255341331356197576347870818241265705602049392409910925827026492615449827270917977967815347243442840755348584875846902544076014089054194094225239175077356039524372087934116403134002559267668220596561438403872840645810645496260874444792402386537571390707391386646904450274462995411601542833056807635208790756014765459711721159913254531717941321445257853397605250579373093375684927219719443005493184137184213509469632814325852901481200369914134578032896973319621177104917895875969190442714178565879945771035816456921640398678344208733831037469601948143690311429751746404696319569184822306838766418490059169422494403924722998946157893577253793970459623901373621075122737222304131335090065885582339255082615118502095862244379557159016973923468753634336255743565445657881092315436076448420192543764533871165923010784881192452807809498064082665620484422151092650881204126106330973077545034525397979576949621204790866043610471808692287267103781092009413476630164412558389511881787687514708268015589036456300851517914283073424078378765142229797331220176672312324823154555800093486234063103226456153735250898703833707067581684839165379691787387628104940060735595371769339211677230857949816551289746951597581818312111187393760906655509531983102636581976225383395854178147691934177894030322992414589952177478546670122905381829863286057297864978586484862184254867159676441608035961479538349478918945198692160761932825716624489840413061944588598906878888261777149267935611039127129891153287065246718609257422516358351889233634404023493406233048073568715477184266124439628493691900318979188472823488097978163891488893451346159926531062898868272341036942899864003882598772073683635873073098784082405704752835241111395104609538284774101055814577682207904518048585481040902923031820256150084172600506047369717474949257049082460712549213574381150537116780957249951415119921024337085392364752678526166712170255027064394454635283469625779158455686188264143437507273116606144720225607255056262148097531492908372305898682253297111814217636071257636998216625461158583300282548283312547374000273655820831687041706679946430749429637889953391693944065635976033721151406406682264016473290004452063955464865741658487782170464373243729560922119741099895911365796228361253627948190292279674442512727999574453822184593169544411774586700299617955339192397062491565661594587871883739557684328422494649257926863182146124844798378370209302733343316355168216021313511227386864885173811708519551814310416776902020445915577733384344973249835891390027155638504)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [422945496483628177813682297497523897586405546664537587386607383560,3464762926782958611970787764410069583330984976621059894493943329895505,51628990807584987026727491984211674352822315772225295121560664,6302367043769875817628722043618114745455278744585935172697,277154422952948692408208216586257216604,3464723423825255161111896004278048322188797359959149403052098054435933,6302367044866002029293345620194581514613648245080043467872,304677643588342438729561185,304677643984659205938885731,28383337868228602530956677701607585953683798165429838821922555929371784303,297423793991242603572081776,769331914522689919144131108840097027571928833103148145,422939871611908170091334763427071355366810291889425614865343886450,769324972166861586568541538228629384743736465472009331,93911516579318921341488106116644645479885116454005,8564400920318776823176510870718251688887497856,422944692793914713426778851070951038295910050626749517703337653378,24015403015424706445376279420253316,232516635369959408981488282593289804135927515934972761960751428773390010725511,3464757986050412124356134489853355617321244116635365353825934389982351,422943688482168957218877790901756553272284059475485529903713399954,301056770294751575146149078,10385831768342660890769587916551403,769333741176549439097941216657441783959268526975792365,6302382017584900955275642042855341363144553538398530745582,51628500409011910165316612823076243187372962188848865473901810,3464757986854077365780890529811988076472848079873932600866605352006909,93911516688215258578447025331468895917019565044990,25680714168521618994432,189495756799249191909427036756434229008308979316387042520339956935852392846585898826478863,422939871072418842908899345648402450521194556659251035318278993168,310727142518753659630400785,769333376960958539745353511867476737431433780464629010,769323143817780588343023976376647749397289700816598291,1236237474771980884148270402580591660220813736856466721,85080896432379053391773967959612077392,6302367041941526736661070879953848485698347931724489864678,232515972734915187736751611901764806188183827216866061585049606957263375218173,51628990840523216676121999050099614805538516792516185328891390,6302367043404589654849549482821338858595782168004592580095]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 41881014104289315763047241109318523817745501127119518393219430606141102100768989366632811505076092222575118932957449218498513473902481688238256600321559819377169318735392602881542290681435163293827680954046322792818645486217095413036547298437779398444262219442979090726645336921975441062617065166626699932657732223546453752624717743996665662954557729125234510280039601820294686184893431973131777382110595415494097770227459629452539428574475561071192211437730104123638615994542486146956580952491158926627515989538898593164144531491443612028659066331239008189890255768339004764242120261929419394414627045411974188343654986273820441952756243538422320452865930645033497102622032631308511456639567442725948695197237777299202040797525575043554913295514468062522805716464571611189831149446629479819526870394857204052677615308737567002837016479174843631474436510305675429541406702447522091184344975337668933262123399589751387903375729836444014204754916421367987481895524940316978092267399211362625127425080548087831479052503075437218865444494027966809068092608693785706268874597550266525593830245773696850137777768989655058346588526270332932782320599151903028075422437652356616826464949136554697520087543794332790894450361891386312262652759862422575448393165538054988878452092950159781491251139742377038386822728558642987994980272675569506242019923959793944085933447872277360088329783608667750388841731510840904143910782937197519337712816285938212149025250442464478706029551444501289291954819735048116719811548885067064799535253924419693511352576057798024127675926002077242819294168900808159597595813918323861588920362097561484610906987975900493423921651978475318909811433193771969285416252660858322508108529485643679308056321217733461240195875927478233893211580442774257440202644333639906043395347173078683738144849928837964423725097724373725768647301806118490388491356535442870929350983181738667671502036974936171086492658281977318311833305925829595433439901112591244636784643672240430657564067973462231348169943005246055476756738637288628258880994293336123445052916485565118279142299185667193475669108082668329202102594410708656318947273764093989873140040579800069898263168783707384790272947969157743772653097284818110299315199059857204165029871181599141316447435877642849398626363602343769797676600276915520101483606095539331735341757075266403844447357811573218832138203142808938761420301670614410272529360665884706262622436312772035819809127898548970168568053203166909909205379423020380708884628264429620978190417635768050751607534603711781893614712324965214140549016617093687547707325994850280796548177650260623418605035472323214733626738268243230119556849250763279425198689800951821465230612810979289209680300309969383216239054740469550141619328463733473320579657395197675423055850249481194742751896147988013053373263135694444554725688724062908004170429062664201267744592667259684913655689368308701384640402695691882259654456949333841978904399688403759679463564715989245937812357445507692821461432712807583093)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769331914299502775471322128900616270226756751903340075,1267801728500530117955602396716,422945295297502810844037339072582167531235894248441522044810999342,85080896432389933723465926091082085997,1238076657496366618994812565158,3464767863898864522290254202279270288794215529480689252125855754663597,422939871268605222963531196571091468445839961772700741097716365029,232516966653812028505337895157185974400284772669618749508122608386611489453802,769323143817780589672576540241294070299949346587621102,51628402230519879400043710413988174916697211665956026893907695,2287990063768978781201242535664,281713662087026933195388657,299847992139194518105274098,1295948794647149965315249431878072672892659,1295922874538893641164783074424582957348596,232516414473647911620913880438976405218360415030084587543945352678376237086456,93912854803705904763661432323420110898174144984832,422941277952392165926333226760469311863888873529062335728781276937,3464754695041272962017953953623922058357925809497156424076483985061650,297422760919493896913401620,3464757986854077365780890529811994058242148698970203272946461753915163,379620269830417386161747744,10385831787682522525606837301983014,9367358125867207164518142637072200617679968248669205575482,769323143817780588340833476139454254633408111572334399,93911516579318919475199398942804366331970629613378,6302295194155258579688107836534457611284811749144762169198,6302295194155258579688772856249876455861210344047676667813,1904751845761871121386142087615159383841840318213108041451450299870606449171249093,26043881732821378235887833511901131,51628402230519878284804979396890148005881092097378911935018961,31568953324788143762717428018138233536644072500231026527471555570352894598931639254293186085143915522180382312721200647747583]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 50239096556044328092401386951104842251864958433905445534746476254436116733896835151586453102838357774062654034041028788907559648665837903000652243836281434831018442095664958091701133539227773837744561956166316363493065741351197080901627875232829550280466318014332819137807619048432553233331401576537971340860981316074799113778551464487719676678465577222197094953711787783007683851099232435720696575346391723770159207854464501313194344434771605491895653358589603601846109459493308952564780432099052589478752841665727672989827029525843668187883838201497821082897980530731569173835343300761590091036449426646914332446987600720318290984303042943296435110845054294184610656291690330760563361503558038944539242739674212466452541208165634985019778668482872401985322165649027622946869691682889007207050330127678009654824827622916987597776115839859530022082538898346266549748767557078163779370592515353975646374799922096740859273364567806025606223995134871666067675551188823186704227599203970276751890097309033204664520210579624093093883998066731350362116415918799721339576579086673170221689909790039067498976572412190712190671759397351319871686512346472453551927935391713037840239841423497463699376793877870785504667864943365590166134792645230633196116164304326258283097131030801033504280001569738788435004085925455450396744096706170758659192580971194715145350856567257297266311037563517598294874572492658854452802258089984900529714242241377458051301390859015790579795391503337504568326248470702400152659165460229933397635241337148714374743462053648478946967922702105138701790727378481749287106147670758301189175959393592951083753238069537845675918521852727166854116670415455045949194375992232531920598987035147704651027979119618998186266970794956488173218912188507722558638355006815968388236819922058335755279433588001853741464007084480405213518536508652205662789190784295839264440837249625954518677914126954247091349944628358170084485552539729406600851006649063569150390433118892826842271161384813375010922359620224577237744403076110818808930868713407754346543133827942269057767079560891159392438119510022192003566225530380557271092810464168719249230700325016748464345966395113551814327525526488319038724847648351180343695600665655411897294340487582733680745806106872025441524985687138905915490373991406772978065284930757855039265855301677516663448694769812720429056100962005523011533007166511297831131030082038289087884439760426275142216052311564981487585808629311878366713859267512353168280165058339279824390724914410768985031809566530945968132984858741224916731828409626897953361736756237237646550552854801742543835664091643366948638137665100491712802008108537214473949137556557099924198621992141723475403065092930906445901734736243023191034012407212488928216337059752509883183084121487252834701016071514640351620969489024902799882959862765567566416386254008224261637533371619562489957)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28383014287976490279825658911692490932968616177768960686111071409468880911,1372184009593213789808985027094978795845697,310727586555662519854315586,10385851542738455350479259406710854,377257298732732144393632166278061841375690013465720708283873655388649800251471,183033165424417946285091658660151229028474872538799620559878224296943080509704402465536371,769331914299502775471322000117375484139154657978530204,4090307436956430621619302414750,3109858921414632362676747090378,2912674044589141195103171689245322947684827461856494174281561299800113021733910988,64283824137401552548415144763471495351415130555396470990682580,108164234615961867897429064396593288614199022598616,189996540651817022692710969490122628261833901282010446076907607162379628603616253690493432,3712300684994059861570231874377383277541153657485612478868316859447204028876564260523812482955058682360210917919744932351]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 523316518858973129953060759797655390859841819870488591973846758694288905317043866693691232930056465466849459270460980684546826596129853164387398475138131225695311539060791104227261063452132683015590621797870444198606226897509662484891197829371449983363334497945091066635997301209987015123921038520144551960486150697751400981662151005777497803391832329051350668370767568780018913007108082128070559246589728343511770254599950885507232020323424961030242289537432148408567091435778677865143511526877166070542392046946510155824066253112964761872663704956925835915209982172547304489213222133064374458299956349658991565166615387361645015339193795113241488126055385717920979002879635694679430245300742893903775619542190648972324728936630718728412769142774654154280487556144522204241562043205909220834416832347195980230287548708725380972856767603996695474429149819067843439752657699892248182932349775531731294014737124496262294161621151803056452316422338591657233131467262512229804896585431590765899918753265520060468518959698071612284980863477984078074212290235300869781274375563295076302140963784098204483351853815448917250574040208463164702054572550433426368694792651187577749978605408533681028623420595708994362778122821420230559613528671300208926022515237851678615210339276802144691706416262143692142514532610609138915803192522424189129725729492732587973790390855508355572099261289076266155061641680486384974837280932972628646031148854925618944092395830181133896194488669292071097103439869432044526986178557745031061102644564691804425349799035955773523174898679152497738936179895118439792348718753033169259869179953568842328255368451033010160022800725975765595581504971165258908976304590431430487969162843940301338372932461084001272638828192862187543181992764474143343456253031809846106154390740390792883904009669283926760922366373306719406184099473154883331241740987404476066176007525763803087201508962381516566064880675314401491548362091339354575781121386411172294684080722710798201659958701566879628467853804815964535731636239339373907126460398607442363643884558788219341972338483008791773293844329479184648671858164441863599893324807844586267599094693203139396763635739393731805491048314607320724130366474358396494475471306152582396660216461806429563291682872579618931098744504701786645080072131095913947409757599478211917318366487416368845941743649441126037911233279204484517391029974807465907528013454954688762255880618154098678595390195936561855990679699424706303732260753705341596829268172769838764593554936851333144028306172526693411724783764723951939551906814572775929760101552220775503136901711245461848960158789146784309511133074795820045515683001515556377800258504461970595139802323173540826857230434200455009709186034222327711307468730528492403194232545525644897784047667626219172030248959093705140657989)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93912587194763522396401611341715066046218319084264,2831117511326953449123835822345032198720387835717722056237556678862919582434048757,1372160081785507831076795105473842142952182,6302295194155258715825648243895040879548841109071609641719,422944090093993565133204500148631042745986990279683899750614481658,212686865038479994162790933477553126139,646734919429464494445187666497193419048355592753749113825309670140,9168718792378057743943612610034429,93912810202215507702385402423266128035978312858366,51628524940925244248466672917527880950040587520402061478247167,696982703330798934585419044165379387538178,19064343256810728379518605098285456312625464161532724664756072264492906149718673734403,22068054008985422447789486073199364,422944693210765477549199829085226540553234015683096826920798960393,51628990819569666229674535901613409152024980409191799635491606,422945898487909341393493181678617787390200362007103111929435437851,1350345453611362925082315075638132645215012,28383014287976490279834640935692365857366204491529635488820290486048275239,6302295194155258650487443514612212179730004099970664676187,310727143023156817896815453,51628966287656333172369635331516414359578917187463127357143906,93911516579318920449062069047827320989613674478436,28383391816097925106180802519317059392849303828840821088232343902371625833,296213834991799473751571307,93912720999234713579892833862541398213273939524461,93912720999234713579922583109110475008005109103472,6302295194155258579687443222536516795430077492916074593137,6302295194155258596042264482713793806220490992336179084208,51628402230519878418778230642066702043534178387675237439093694,159656362614661993380144587863159576524854380217339283012091436719633263887511626771119103]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 71427000255675696372780096260246541093128377784953755126645980786687240857961735486757218440142855946912250115023768081079908142563616630166441811444426876175122652188343255962775329052914487906234172657289088599917055478483120267506287956056231622502988245700445856516985422721909281239288432891057433793011889024174777098578266032498635454514670130372877491891022868160131243346073636493833188743349513454404559375906800832883541860331024235408084689549459628946770469977251881989042370812876378388823049803978688992086610449455163430640815097794482288028241367440775451115764517431872357200089333934739635987137509098913787300655697950302257885121661779851560210043796997029473259496836356041695730910243182112188331976917690211623627091989031574676300382470946756386498669515957541121064088144677948996120791878906827926989449909129953960316402482748707887125471274343800552766410859963539707086592012294085701532099565817385753126276922797633513835046650017762522269052882049311109834703220188235736102482550298155334036874758116798491373002579322620365783354509842770342850283345702241539088877654358752907993152592933056918521325394439916309548524844303830538348014545029785161019470038719285542534270478781487222477546973425370674880233169840632570119365056620396995378372773944213176289678155037582046257058869791617069859220166410741540571364939104180056954604859141688768395858059914324355925739955705360670972668551158949546106012569950296513723269887173463290772213183534380786184997004509321725788134199703936580638572928988010992499450171348422104016405011776681904178846767408769819814222458862453075093441374651301749837686642011388004237620775404691804757622762727147252555826463162531155933018611666396438143207690584381369011632508305340516207728381966133687465116804235585237495342703547281039663125757804375478984581204473739441582435493713928307067202920241972528908259797546375738641115143242481112084948523132195013119255650126795477860948764383610929126932332999689240164305867823534910700848409204750490431749966044145368407268307269195319651787376594713560104852473621351958849527573584393021612648101295809285183647033802118119371558097972417618416026189448125039260617624568972633584877256269733830461316674975964567028233753838105753217276554001263751317010061785597262649326436155121287547075148187913967294981580872539553120209982220486389727209079112961897326991258931082927207192190527067052794523969530605333924362499972031122844964146766543254077434066377300138326396098353028971015026165961699040412496430949129137115032846838650764937560626267323918441218122518209463830006133466860220882185749695383924260486434924091031618211648563173869363980632191704201836140214889418497508473059412966088535134438734803061561611154370727484530583091261468813699317999010428088708506116056690310538641925165117717746814161088569016919924520)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11463808176186391567247964272017478726503021780,11463808176186391537493880965761851823935110358,31365000123240147105264640341626377146217430457817243102197318289399004381,6302382007718293048666420457549365805944056945582445870302,6302295202193919145444235578176166859793829692880157326561,769323143817780600306400456994549917900241113254903010,51628966287656333172369613398686101066962904529977449622453475,51629088887299602443478282066448273089279742389877965961215206,11463808176186391537493880965671764436345371879,769323143817780600971014454887007854280080452287380804,1222356873324722234208981903404169884613727802679722013199603631642232640926162789858825256269,769323143817780604295626264014375942076456961851178409,769323143817780600971988367083184013045068788114308587,422939871072418842909256233806794373055788940964798905377918434799,232513653047105059301678299033343006981663539574689080159575138406733236846079]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 30016834413786540415420994515652748572994336069411310314620686504218548575143654183771512295524359784085658402898822722637160965626659222738273570955162405560084677305006470879846914678791680896235622861334908201938620793367109159582112914762890032222497209349038710629736866094474453620045258620531973292402461653502677606486895532372745686575324555721522857284367987840499290023857685183621404135345734872169654617378628547722023894923866016942342161976297289012024460943419449334186238935389567078229983725853457895270543902565552429879302461218562814323710975813253990732322680987149926482344450250723560762346968886288058315674824636057227871681218721289166863049285998541534685780563828391202429645418591762632477755528284834842287145778634551697914599211533982820946075602320765364478963862407965417108607217189594902874714178751838990203021897473717940539176325312953407245011417788338896886762257552932996530836802810583262672088906068487548286152883931920692784830569983113641098965438621745112082485297079788072132061232730989613540702572537390632084466029506361193614319833925380828814428131084131781341566474509397831232829570858300396875332104162870723387745709992230718554294964556617805122584396681268715346354660638892112016747000113325737524944543210243230662678244940643757935849889752859441683493509601936037722564596774371995700152676924824576669094743752245115901679170557171316372888296450563063073898318104551347429125034967995971732008097380461535770685879773832646949623496587265565839234254927081167107706765107555227539662596584017710958454680333639448515755853547631235383869826629749064705532607734302363275959883256661526428616232575455875299774758422780733515701854555524547201124311004744357767856173515665166584682787052810558785836947226661728437967368075038961042251939919734374381701580276290437254986492377750422832883687149198746796353080135682140158504077009289779081462502090985904361427665823524467529907858994627724804403917459119934770259589683834323709670403846416534929112452493350423425195404712367316663867692074704415482630830478846661442193446330585260356645147605400130076745773544845489651353276596119406609308818488777445168097109747846406250183999233776571387706452171507991730683989549010641508998329754514572848864267605609758547688619259622816085174383208058989494831357251825656338302497866301497991122995593567840115269983520316491120792993389033782260103960753116267359260980636005079374351302869782135983157836546890537368950594869967554318259371897233448416697523535317453103795626811616218678064678724038861669628517995011418712579498109381559840737980486705071757900915549591002780532824453814452598055406977725310609247704091068531404604383682560518740150021449411919183143271495103228195552247821038431926262759304286593145626446795962804890565)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93911516579318921016969537950074200961922809380580,6302364050249147018487889347707426336705753564852721729314,93912587194763522396153987066083401552363253055273,769331548924093442743564178519195532196446019224256421,769331548924093442743563851694555596460933749038038955,769333011451744727852341813203256702136058950026969024,64489383623614942470607588694357482813748598044408577122359714938881570221590153302686511649172823207036685434879]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1081958579763092954963052411997285346559666258649982593685155996632142616877948132013387807454919231388171714236010484586614488990826136451108922509303124090794131605400652325692016340724496019224710468465048668671920807827070407677044949503722444457730808794588725422881012530278874968754289001395282646450236371880995141391561967003750038475767940504552740208159390631082804841887433494004033532025261377216138335045477696199112034172362107764944069704444738330106221790988010944306234148655471838285001112839618894523559109409243375611373100351512339460596531717656455427454599023295107590003995182147317480228076017304141453949607151403364004575225698960566831224746329601479590855126616520186340719993668198811343939446673378613746801667400141811801893151198506029968966413110757843645685769690957955983949388938293020089612044603947663573721798001577073326248156593290858477825232754399528839086885511319611939881196244371808584836805166607980931241216147386873191539810851742292490900199146807298332481715762833950399189913762594060777183199253299387052897689291391941831891343507021459232068703804042555204375260611954258042369817383741396609614032418148005938641571632625090385756500257110687019148936094355556718470938461496196414615725070106852252678774444616789624647263637897389027459909072663529835183390607754427892986041869404135295642177208760820508174646185001066321252443053984579013570573850226820248376259476390317214180649942272984326494429793087032491118089464526064593627060065042214442982155024477888294119285355864029961730079106566681506439257121764050176908202124475096634403125910161870895088530124414577676943645496597379579928999109954308753272633774179882137861377184310431110059999298497181616012987753597646678403529396738774746639902254506703532752690498999749301675219030464299091333411759947277250342169799330299476123463371055935921752371020997154204458215150596759487224523316400140691492114135322292286739261278910529648487161833013479749715342620187643322945956897585403009533185700555752180600367991354170402338949737858034448780070381079404723661397175027896775859735207577879547254862624734576359455695879643094764542542126335549765969910071047323232514990884644987424437414353604949462916418065979054685446236177616261179356594039670365776805995424976766398289636605791143255943040905641625313086648252604063560065314065451876945696874221673115099600504225037961359516764352940049659716465787412610700068559535630705857461358520781752374096670879948153273240434188444397544611122774967194213058325767130635038184714807928680092476853036121591813790973229888862027625077093335351860679880633480110287607017046367880929555699480240557161922711838854310513635523689975829750430978979154100942012839479820909734248950895672884859245050591529925516920893201157532906297131933753770010217061558)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399390646507127873229233516317354057187356]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 29 s24 16384 (Replay.Compact.unpack 29 16384 398289166855070547752674319160899719902773765386027051366231117562299886202418233338328717282609683083496001337967076855694855364283205945223253870643501)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611306514797607616407922957518101141127891792720560128 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16412
  rw [show get s25 16412 = 231584178528552284187732611306514797607616407922957518101141127891792720560128 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit6 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732611306514797607616407922957518101141127891792720560128 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=113 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611306514797607616407922957518101141127891792720560128 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611306514797607616407922957518101141127891792720560128 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611306514797607616407922957518101141127891792720560128 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=113 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
