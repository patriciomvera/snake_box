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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379454313395251101828)))) (.fork (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 44531361882121))) (.fork (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)) (.fork (leaf 114908697059465) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 45631276212227) (leaf 82814444134824463330082835))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 1220629)) (.fork (leaf 46731190509587) (leaf 15944596496389)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46731190509573) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092911641)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651)))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 18143888236557)) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (leaf 88521357615255))) (.fork (.fork (leaf 88521357582479) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 18144022470673) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 87046201075363972919787536)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 23641983311875) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (leaf 55528357404707))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239321546787))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727112241189) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128105521160359)) (.fork (leaf 97318121808009) (leaf 101716168319113))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 102816082649251))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (leaf 1433647))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 97318524510375) (leaf 97318524477583))) (.fork (.fork (leaf 96218744414351) (leaf 131404458746023)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 62125695639569)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 106114751733905) (leaf 1466419))))) (.fork (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 103915996881045))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 135801968320663) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524279136281)) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (.fork (leaf 1531963) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 105015911211163))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 106115557187765))))) (.fork (.fork (.fork (.fork (leaf 139101174472891) (leaf 106115557138605)) (.fork (leaf 139101174472885) (leaf 9298010295745849426076))) (.fork (.fork (leaf 1564735) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 96114251527134608588390430) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 1581121) (leaf 96718788228420168508112928)) (.fork (leaf 106115691421873) (leaf 141300197744829))) (.fork (.fork (leaf 141300197744817) (leaf 141300197744801)) (.fork (leaf 141300197728433) (leaf 141300197728417))))) (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (leaf 4899528711))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933703852103) (leaf 57729796874311))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62127843418129) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 8855378520966094717072) (leaf 1728595)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 119311307415701)))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 119311441748167))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 135804116066455)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 104576584825608357357961242)) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103053766869) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 141302345490641)) (.fork (leaf 141302345474257) (leaf 141302345474209)))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100089443) (leaf 63229100056611))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 134705812644005) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738633))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 128108608659625))) (.fork (.fork (leaf 128108474212521) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579047833768) (leaf 1925227)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 138004481532075))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 139104127639781) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 110621361574202983892762670)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363505) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 69827377979507))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 2089087))))) (.fork (.fork (.fork (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 141304359002337) (leaf 141304359002305))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3326221)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3326229))) (.fork (.fork (leaf 3211543) (leaf 3326231)) (.fork (leaf 3424537) (leaf 3490073))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3195173) (leaf 3309861))) (.fork (.fork (leaf 3326245) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3375405))))) (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3424567)))) (.fork (.fork (.fork (leaf 3522871) (leaf 3178809)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3211583))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244351) (.fork (leaf 3326271) (leaf 3350935))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205)))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3391821) (leaf 3178833))) (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3211615) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3359083) (leaf 3457387))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119)))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10603446283)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 1695883))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 138548129792016))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139647641436176) (.fork (leaf 85772107743256) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 95667980976156))))) (.fork (.fork (.fork (.fork (leaf 98966515908636) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 125354795368476) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 92369580261406)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 125354929586206) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95668786282536))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 125355600674856) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080242740) (leaf 13893009460))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 125356405981236)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 14228774996) (leaf 15302516836)) (.fork (leaf 16912449615) (leaf 16913129596)))) (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 41] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 5 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 17 1 (by decide)),(m.bitC 17 4 (by decide))⟩⟩,⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 30 2 (by decide)),⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 37 1 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759800330,81367350284300,151736094461965,151742536912910,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,182525104853019,332092513292316,340888606314525,340889143185439,464034445496352,94567933251617,367281180872738,376077273894947,376077810765860,393671070552101,499224186818598,23356280871,19596021800,23354118185,27649085482,55572729900,57720213549,62015180846,53959954479,57720410160,62015377457,62015639602,57718050867,62013018164,195734815412278,230919187501111,230921334984760,230917037920313,477242008440890,512426380529723,442056560644156,512428528144445,512430675628094,477242006474815,512426378563648,24430153793,28725121090,28725579843,398961164933269543421546565,55572860998,58794086471,63089053768,55033827401,58794152010,63089119307,63089512524,63086891085,34536232497912903700559,178141555494992,178141553659985,169343313154130,459650896138323,521224621297748,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,521223545458779,21745864797,25503961183,29798928481,21206896739,56109797477,59867893863,64162861161,55570829419,208931102888044,195736424386669,208930563919982,477245766996079,543217001664624,477245765030001,472846644777074,543216462696563,490440978436212,552013629591669,244119770468470,525629111111799,543221297156216,512434432610425,525628574109818,508035312357499,543222907768956,525628572143741,543220758188158,244120305373311,525630184984704,552018464051329,521231599505538,552019000922243,525629646016644,552017925083269,31947657350,33021399175,31410196616,31409672329,31408623754,33021464715,31947067532,31946543245,31945494670,33020809359,33020285072,33019236497,26577834130,26576785555,22281818260,66311590037,67385331862,65774129303,65773605016,65772556441,67385397402,66311000219,66310475932,66309427357,67384742046,67384217759,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,274910391472293,266113224183974,266113223659687,274909317206184,274909316681897,257312835670186,556418656276651,538822176313516,538822175264941,538817880297646,279308438048943,266113761120432,266113760596145,266113759547570,279307900653747,279307900129460,560817239724215,543220758712504,543216463745209,279309511921850,274910926442683,279308974526652,279308972953789,270508584964286,270504289996991,560818315169984,560818314645697,552017925607618,30507002302834934255472677865918661,379611858025047785011482823,33649887875507965694153,275657520292919820109484234,33946116849130403926221,295012731564574974149791951,218841106616742743149580504,295005647204103767823323355,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,3490025715,4026896629,7248122103,11543089401,37853958395,38390829309,41612054783,45907022081,129757137703170,129756063437059,129756062912772,402469848453381,411265941475590,398071264547079,398071264022792,411266478346505,402469311058186,402469310533899,411265404080396,391706724319651455163306253,31289353326164871090446,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,186939257491731,472847183614228,481643276636437,468448598135062,481643813507351,226526510551320,235322603573529,222127925072154,235323140444443,235322064605468,508035851194653,516831944216862,503637265715487,2357267556681259372349974155552,110874169634,26714110299565811962148,37635807919851809476902,257527913381994995692802344,276870726549865660946780458,2416740668871139603660973150507,111947911468,110876397870,114094936367,4209126706414113260082641113392,28558900489821163078034899138744625,3783414369405650210799482769714,473913975381508598435877171,2476177510334555939557612818740,494455678061052546466844982,24339961177120203982164849943744823,295012731600610359648588089,2060145022143449308805405741370,2139382855178826834701491671355,116241895740,1911609144309427916660282003774,102822875455,1911609144309409902263651832129,1911606725867492890238977347907,116243075399,2416744296976998214624686018889,5709682305685905030576451060872606052309700938,278084965896596592349352268,19797493857452180284986300823703889,31288614639056880046419,3268312835528038054057002471765,2416744297419774144188359414102,102823137624,110339461465,116242747738,102286266715,113023684956,102284235101,2436495720376259463441191375198,297423793991242605182685535,28042366043830084112737,113021522283,478750269027835068952154476,3819501137640591726,295004909280271238586569074,4413925684876120435,308304126367774272855937396,2525627403204806843238224007541,15416443861833299621844737072763260,113022505341,27747218134252147839359,3783299521305122794240196153728,470287788290532664729211268,105505984901,470277161668759962972721542,67797605706495997883648211980384342410,3119739471842978618173023195533,102283776398,680645826161727554313344698854611398824336,28485214002356463538578,1881890119114936044387171766675,1121696972879479797572253746692960312824216,24015571433298488652639064568369561,233350725533615477018628507,696981374102704108421036125896660724355485,27009186215327559356830,105505788319,102823268768,461828407236833154376339874,10304702164991478401066422056653221,111948763558,102286004649,19797543375053751772243895710323117,111950074286,4129922732009881355041239863727,3793203041324257920268678074800,25151445801896717317554086385226161,3525797111177821447951515521458,114095002035,102820712885,203122561411852428332896694,3723878399419406515654096589239,2357267556681259363553881133496,1881880445346907620353327534521,101211345338,308304126367774272855413179,302259054529800367040696766,34536232493505190302144,297430878405763610013012417,2357267557714277038278685790660,2436495720376259463441191571909,308303240906033336071000518,37634654943360616010184,1822452069906183584195434549705,114094805450,101209903563,24339961175909654795021939850645965,25475914766626949163754738743677391,101212262864,29856974740725743986936139547644369,696982703330798953933988280747377105998294,30830530399284500837764638853992919,3109780340941191454815375233496,70456386216624323759461067773664432604,2050262054748691116086126285280,250275686881884169804550629,115170382310,2436495720376259463445487063527,297423351269384840449135081,3367340786149004507199608328682,2416744297419720059198232465899,287752387290192786956325356,30992789678531565876414272769593837,30992789678531565930457468298039790,30831807953405043350208334750192111,250273620774712451441103351,116242420216,479948568225676996370371066,297423793991242607867564540,479958604479581744309408254,400169500385016218778800639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 97056227666887613222806152617295145460266344637320125440431805334021676946518954327302894061152532278415068963315627002584943675796800714212394692713602507495575342466581479680345801717165069200017041857785396095594443843437524967894193805345687619149694260720663909187627834297230422349578821132736863577583199169492788467054420287467883367209512894373204273648058181685366370623501848950289659987558145202561347012207266514897218050402903090726182504423070419567351079499268201954256624561529325631392468497662011693631288870639925713243999873791925323886642163914641144258513935434811853835878610145127595641037574802729951611070616918265386078913144852629573991235704320402923377859827276922866227274563380460542886680924330161984151420547709696641637729958398548724611578877981401663347118376918654995865764624177019101309394120072124137212580369654944701788147988335048729886084991381744499372016519964835512494833061882993564390090883318236434262085224274095784332369303464940140077343920361431316034924145702618098069454098391974274166249369073794527860654371773813259766425197575964757012496162775207088163944104106135109729170403436093067113193808611583788002484607513946384125893034844214734259260281315545543360084202560570138364377261967295845008430603575762360863014876877284314086803048343727495197473596364773068853854178697785913393771805754426803462566722147529389053509323802508585271644059706828721352159495885219871181025562919649434516890410835465049149554375444508277363753627114328802075803954717810182161306115568755795385058141757933706082945721354588698107191154313450003644325842784692356895580612986517828518597201042027501386651040250914610401145220843667703356157299797637473750110388775395725844418941037738187770384898753452294911353747984538458064399415930989630936156984157581478059853772919375661803455761740349356513070991461569011059825666827368684203904178994135551505029462342427894033114506859598937226095465701081004746830334442994942764155531271760903034185544642311743193111496848166614192934009116664875523028254862664431419618783338790574478721584623485680637929279550864334659905735900314647940140431512642102787846978528674793605174789095284980985808604575184108516998064436551820466427470054645348437637356166523125416359881955267596998276545611401560095180231177972278018411369954459353827788849362979678315944014975715404656122992987198781844872855726350810634999433601311611995255274189492672115732734059962859084742140416925173652235611160992563785400526964185425725292956154759447065602115942516248577483307865365818227800207529815079779632327324838411313327962627604145552394150495612197058581467823520215475498428951727955180372168335579122146849210323597486424269073722956086653400546851586874624141404536769274987230787523182525131162364529351589171090093247617138719004445892079664868333576881659883915984221839995030700630083898503535583874433415718820672699652982509029560295483838450154381972345874496755669536837191590859558888968027584351561239474235213312213459835450629849106772623659550991451754284502435264478487479928436541135692510680064212114779512449590469214589775699338810967586931770348930032194360846305121995364341409574243706137402218391063650923081271143737440562688972860265157050435070886421763091810373922607177970425285665109601724883138501141171327261080528007701633596058835686998239485962692745152126018535249879737227666393956236470256153222847437999679866175516064979211873919676268362560587609526222143959050082154637996327494801820714232542918091547014825293674564997953968233808312018037248688353797826024848784364598913536355593020659575693733518998848465307189156429236366907366849277304424347011454982191185992879231749799713538591077948348030735527697423415952077658460422474789442704158450665562473355742868082410086539695605500029310620890087626047157322671814296068998086418624912240890875306756350034815895020264194075831317388410653924418800909367632189018623107628007350219822221563204134874187398988482901120182741905253405702018662774434343004986976220692560227753956016722903697126308969379686053589176550453008715145922304062186963433805981732405773354141272341124052231324303551260819292741361470204094800457128699868450817927900754228051814907906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70457359891139638563532955323616924162,696982703006230821012279327862065770959365,24339961175909507221069350174233094,25475914766627096899847914417197575,696982703574227489305465605738508566008328,73112570400034631188710815710216786444,308312981777792938081489421,461828407164757958756635154,3733752895034952956850416652824,22716853402797709424417319644860954,114097164827,115168154144,2047375332365407694500056957029573159162409,253228318989209752806616308309103350319,2416716485631858346873209000496,195868859424670205243167281,227305210955793596409877091,27585315141253940271372237661835910,101209379463,276871759909884336914338442,3723878398533908723922275439261,3723878398533908688737902826270,116242879319,30830530399284500837764638585557980,1911609144309554043844301951965,2416692306967892101700038824927,3763492480676610742045980365792,102283252705,3773352469772257303686535320546,3773352469772257303688145933283,2436495720376259463445486867428,11463808186156413069703467075979954938965300199,30506011840789780536692826153063400,85080734083956028483959120700346536938,3763492480381408725488492254189,2292419178002394448254877134422637060822003,3109780340941191465814249509876,3763492480381300654490599134197,111947453430,113021064183,3763492480381408776077034001400,114094019577,113020539898,302259497341767517918794747,461828554846790343225611260,2416716485041508486718147040253,1822468994867658184605565195262,2254284291417342912567871474991124889015295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 340810942071767950978126079175263543855082458849505210375295911795792704629628385581918157865407094309636610547219964838097018395355279540443242496189463152337520000801639475184355833601741859219461692165186303602954035678844980500578141211541755063567686777481955755982200387380602994514398274189915235852624169621374215661161508691372006490656323403597328392327948969688854186793812563160887067271645935817534335934366131770452757519237186578742580439589100838882633368220276702873804724646446869121520496897252723635853690510171016724886197193694286151173036788687458332860454648217878973853244594580404899655982489469450382996815066109686624280734862400721416297358676708523383010663455149420232247151649815683869764657758702381466303619234817547535053621893782894121230763310092104178384339292953388786495142274888276096218492746841456996407002570163052917250908817272019477249683818640125187243641427199147239244500567705957168959516988566436248581187381137142117714431581814066618006528102449207862753375948598003905912179694464016877189138460809457956098622869586276275970715994069243383182148461743605035504315347896619168970613823259987444596409811802008589443080151652536679664324698353270386923927533530830857905724929853675788300797810573958421801110931230867129421859035870847291933975190624336274024498968589410245013442379981869992887163909742904279651035695820759474161612159289812046864201827146050448215243426976825263919355192777575630134171200535552604261022640724636766792673664239528414654702373227857052279062537961003247313046458266318515318840451630995918031823763107861679568429371905277198876029539786867760991371532938509047709635122893022121968143957111122713704468167500445520063177882561887518935252549400201175716682663505626985172249632595217666870730545114625955322686591072540541898851608992616493814031543679147637719289680535167651369426793793489275540632681873923535964332969297512409200764945737860056085080052930117879396864578618145711985362921746458496962314432760682994937069897319864070587852249341974248157551340969192227630977234089553400715988279429966431413156963030475905634436747716400243941697869236060906512760430925448199743062582744771406800507288269219176283147874981772299474128122351879123727256863752363970838020923465133977673230920798129275135457965811591817018293748758924266244429598455333979409300694404691903318923183250770448749957812456764794182793023928726975394475435418602020314951351283756949970331915724771680230698389591146445185531535446212528498840272159261778986186247560241969373729637398438954599054737053547365678562050218990325147690878765886504141511939219559916919426059597231862267184114974719991656817817076191139644482778375994546770211501033989305742566418058449581208136256545043851716543308982863589765276830697418467495680470506900308386293379921155766372173310909292846875115774337989583179022015223848055001415138448615915636076346371467447566408839026304161049816609819988098381529817084981213643646792140840762083468020832601558755083899166655790)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015571418791378817272311907095559,2436488466673677744486849549320,116241765385,295005647150034184015811594,105504740363,34831632655246777521165,28383270486465297392460310039631079170587164967734312470266397939176215569,25475944477188039748974511996179474,111949288467,2436545287220325404174139560980,658865096222756303902391921652823510094870,30830530401702795198825277953578007,489630011036498777707058201,3723878399124258614864468775964,32470161148251430589470,2228553225847625515833628431392,30992789678531565876407674893997089,2080014525801965717620751507369967074841635,454574999821002989960434725,29856974723800339718409370964759590,37192743583977506772008,696981374102783361978372380764608531010622,11330150684376379159741045083753889043728766037,9367750274891524977288076328003526235516343829036895540319,5709682307680071592390374242083761383137514592,11330150730902604643429862662542746907487507561,116241962126,29938104371886057809117016161916053,696978714916565614411619260651752140182680,93912141179860216235518942350814417762614594933930,2436495720376259463439580763307,23909826915584906826925,29856974733472189105270564448539836,1065678039078857287007594720008810947028783441850045633,15603949490148667032153883984209346103733854896384374282038984291317110006744509486288,33649779844097590301906,85080409535713575534448343484636206291,23909718829193849738453,696982702356688631741398027796764844823766,20852545587093990983670891913942231,83086161844304760257265753474571834586,34684040540910610683100,257528946796050265823352063,34481364123104769961930537741751572,92816594787527549677116549169270900906119419368732,2476113429001218344082526770467,4540129834176255453,696982703574187872805471228387572096931297,23909772878986988361186,32321614270791040505316,28383324404710314038423326755910586615994900298549977139656086297611867626,3783299521305050712447506159083,696981373615698460698393135481845781009901,3763492480381300700669818607086,15603942081264207238255385370657299634630991259554934593532241962066800960834209486328,232516856091036184496912012439966485060740426573527684666802951581042690397695]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 62994421875309871374259604549496406392862697610515600285427832104158065913408249741843030090352917778772408619972001598233077552020010343995960416705860069723921101613207167617301458619957860030037683288543905769062779281997265311061463605908910829519345447264437447229974599261968800265413489111463835378876562985483018524792934482225738981139851112569446681048027446554271767394935080457619375962435511077119768797922962302082554650189995861988722309111249839837489638461669891982483316076069085364662649821674795246205881593218507769307970749889193323725971518058288475865702577558912105192638283015915299735519190684268925353703153862985454398627818119515532115727787997811365087867836626458978838943502732496252828262547311322857992315083053792560356015175757267092436147392707577786937422229324733773970622817673064287280756528404082932513795578825743185126704622388933414551692922328573092481379750136009946740910410663717822647951832627009695963000216254466384620547642032990070430162809781337754556352710436712413889831702165151451281146660124910344031466990862892870682465952708485463638913732839020632423394195795730728658097177327108113739798607336411567691926212655333249897506065470039538546663856338383042271985052723248998962991078017955658584096594366996503983670259857502753912242699809107845030751002743798488327413871272442100956224778003958912686563910802136819869967420273618564411007163229953359028518438781650394699595949677038724780279544583755462203046202256880616336301070395198623747998108577207529183426071202156992754098435486005483686557782762517017055885086111362108635383463335602681357776094708269605869681409049053271952172330598850666962607745146846112484161009699403389528091263964983551278443810362011542152392987537120655780711844390884768629688433781494665244668047909378706936879505151288693075881880547744187359555540593427167563434982486453669564246456789519037982722848720463355353857575612737108678564497465608687679813996776946031451855940144813986531934024538038734789588996674418121092707678234857834991480207355910811465067215708194839898321064117328796003137237606256381505485836923169948685833902509431525002353901118197766460811918860285272023360264197029876694724026688436650002616992695692779297653873727800859677919301831542121667361933903161571409426079019842840607114753977019662956682746681917559019835393136256575489046752167169610285343964575966356181709488171074284237695113897930524931763136181138538677253494036954063698366340971532307134569250260135758298875141870493445795908911656475018628277743551982054106322602104469615095939980900245409504555003934889971233758002658616460667878753316740625776647266581545492696321031932370476183589890278863633877010132800022552218831096721724031973158280542572248490440589915033776412143476403092484289565851280193261633284925295096348379494026944007398230501034468904275420801121164613797614784300963415755212686094653433225843831973695517154676073917603991544941614325501952954066609183516227652748695223516531917678530793046556)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37191554706249824999075,3763492480676610709047746139812,37486702611429177890470,470287197922664710911760040,459410703171527897864083114,295012731564574974148908719,680637185043761743939122031412482794526384,30506011840789780536690616122513073,304684728561435151883966130,3773396000105323967916474635967,85080734133505069652937873131429992130,10385831803405642649062245852813006,1911609144309572045044376442575,15659872394787220599591808007345948,2416724951802412891149093476125,244598398151462392337370587051221882655,51629113449144489077921590718607781445617328279690696222742331,468280382616925646485327670351186534471485,51629113452142761515822965920026068942154187003761573156525887,51628770128233314657425305514769326268646324993865814870759232,51629113452142761515795722062213075790594255209916384425711425,51629113452142761337389760473968090658308509028729492377868098,51628770170146625147985135399105107845607535453136203487287107,6302385008913377205863979144365607128640787066947280213828,6302310171990796241920233391872791689208625811140319287109,51628524928949699519857925285206952144153463543189232560805702,32174472690159508330311,30108185147923100735304,32173968282603196323657,32174472685761461819210,34535655966782998517579,33945143970446965806924,34535439789602838222669,34535655966783267247950,34535655962384952006479,29517817271173190391632,31583672463447323907921,29517817253581004347218,340930363327552033328273235,442485446296811935570007892,336094069753274360757032789,336094070185633119124133718,319167042423459685991585623,324003335781555780356020056,423138205676134613663029081,285340291935918021595535194,233350725623694065024931675,406213243949297436000261980,297422908529495076428683101,308303240906033340366493534,279289906697023172663088991,297423793973223807016081249,1257898213499540007081870235490,3070244848864345375677988149091,3723878398533908730530352502628,3109856503562975099229216085861,30911660032861337989466484223645542,454574852247050402700892008,493256788495342665231177577,4090253029095270880087980480363,4090301392622498481251604567917,4090301394983969988251246466927,4209143638755366494641562392433,115168221042,4129898548622791936488379914100,113023031157,475112864947218479671547767,475123491568991181428037497,484794307758040261008234363,489619974782594029768021885,109800560510,109799249791,109798922112,109799184257,109799708546,6302322144612387684416599044384160635843490802277593552771,6302322144612387684416599044384134039475459280435750016900,6302322144612387684416599044384143710882016197469147666309,6302322144612387684416599044384146128733655426727497078662,6302322144612387684416599044532714649483556049894663165831,6302322144612387684416599044384119531184059491253687129992,51628623008664679910740779373055387323813111205824447890495369,6302322144612387684416599044621846332312103429687400109964,51629064394321405718361280147742060704450224758891218323543949,51628623008664679910740779371595014218268933803131448756803470,6302322144612387684416599044384119531184059491253687818127,30255578934535570724752,34682797512225863112593,4863953572553267092,769323143862382090703624319117457921628952407819327383,769323143862382080069637974719057953638597957250357146,769323143862382090703461940998384936869054439493113757,32470161148247404025759,2416677798529620899475105159073,295012731564541987458783138,51628524928943487245814999877136341442000445085463029944326051,499305107572811463172528036,51628402233513034441086966810472521613628334408719634953312168,24795342688717003560878,6302310171990796241920233391981757009033770797173285754802,3070237586602510439716138194867,285340734711818994744170420,51628402290386640308413801994461031584009059335166286515050425,308303093296032159240263613,304675134849193602017925054,2060145022143449308805405611967,232516414446687964351087911262589330056469427768368178831924618443129770907587,2416739461273719756116578146244,3733781919733761615448401385413,34240472021809630517191,162184964378319165392880931968048699339,51628623008659564164361059736726610685505877460552437806307276,20447046011897116604632826269276110,308312981777792936201656271,3763492480381300689674971224016,28383135662042361969081692704627855194732165920559449020098093989497411537,37192960029468036306899,167502525477800362327216208234809530326,3464738239995846947356245040243656844638625069152916470825936401897432,232515972546184041128357321188907828304368788759077064746090283374081874499550,295011698492852656843921376,460619628919076135833966561,20852614927453702359517551235602406,34683139858365310703592,302267467019820483630143466,754364311325455059119579091290670544502695540657493997,302267467019816075650635759,32174472685761461917680,1904778990275740156654662326993817288193895095118835204271214031680787538674882545,18580598797625725637155619521959926,6302376028351503449011782691502586249805813192473939154943]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 204857783935643200202766492635586007378134693331649355546748861064516273476682428950082159100565258898122222932211908504037315775750135439605860161965764983647476136052764463984709247698258910191978415424982611041460397932739894375732935953255141641309218741501152822161268853033607392282765080497124057022174965276527252990497926595447318114766316416933846114147004672591640405986787137709868275313478612702697388995055862402552076624416603870062780054418334084134590945145820985080475528922895905192107690610417828818246477094039733495903006455457512859294914174866927031661183485269905935113222259612245403005507054776858048654384636358321536692224178613399210555521624044608565832326099228431686781116637704726553881773631879578797027931252040639124223826634768233304425893803337340005569794993704366806868158496837765588956144958016065695739854653885017977599797533388662509433085567912906555396396921053749780587856877868714321315364890740933754346288312073973479113007852711855472406818677954551196444169056732967813643373332354207974669302632373586327373150912824665374600156830600785785446308362065320883350756539127895270844761144750703194865794540823909253679248426495872664109647799522748999590786087491849693186433097671299270566015874379406298879833292168248868719505536781299216958336830008867417414424253005877101633206094902437090568452733806264775142791776996490206459183814471371194391655632361992053476454811955076893523560006318793768348137533600639638201620112766266471047853976157686398616015634464105721963491120498449169563728499814703162095682387852599692675654489704399158984226965524276689681535388703291877104435221007264005028644932428012879524253746633786505101933225848752712313204607201643447641974655029549069809542875795511687576482154397971126407910664393411508378731126604501184079941337175702069119398880057131838029864169424671857089057033600455909754384202660465612412323504655880976345688727020213526019742867783589417870498296905936259515671130930365922387125480771826232355680704874911981292716884328851067382527079398982741277539345206980098241094242165247211915359763899930893526458749426981955616249164944219363586863842715474100420999908337150017038112295581281395449484381153652641313629923536277616630512378990580822609725691196100844709196426673934132400590235418526555515783654899786326628447544604228010410672118172870395008014275016640258990896767330662730767408078141153657454429298638029177008252879030333059571462330015303533318054321580018756412029607662246357758303847227742850729203524157420193736264033793828902478547069985357059058688267214700535371102296562097051656458088235325197088327817498424838902760998667405790965664996314615328322828866595420349242931022239793979545958766935152098378660933384376510734036553372630792382426768566122262790290514966984655617125101419948854853361277070244541910269601803952523119744620490379858185948109884196699075891607136887487174459750447263794312298323706038935663568367935081147244649398638398466587749797751779190129055342262850766959934896928632264261924904324516035483788761984780729848550996046055160355206057617340242129591341360610114464682743698240336623428812732322296279715991502813498667046115127366429232221634890052548955949521977680005523347301344166148528519635028323532856276643902595540137411333524925337122357212994413173897779755034032679093478219049249494812193598865832)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422940675350628559402615991340536181637913606337473350504948177018,3723878398533872701730917554315,85080896313483610685307660605618067637,2416739461273719753907621894338,27156778182317086841052,3464744822817618739259313110286120400751786672018868172576997254797617,16949965741529861696488507722371168254496250165,229723062631075843718977979,469168769508273696697267379791344919528175152039648305012206719565727784111672153403843987802897626132151873777048063]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 824284928191042001817680476689320529794045628644726069386044781401766867811829739460661442315048647257351960830809207112174814055369583609771268860808196920086597040147614426592690405710631132385297282443525876657550571590919237647867662946820480944055558822395369740592429430717834330075725530901057085082232005914704830867578978366695058892964953033504136669977989671099166157659617234353669485311475613510167241888869846213845269192087783522703914167759387476797972890423408070642178749189542709528953972055697813922833079788497983758883287138893259153882009220882852714428481685053401535290396272580117623688601564843100646049430013877684476874483918923830185146641749368600984076050718271695566520666414898971256855168807153223242282943471493800554517794489561444595933874178799096281235594039531903549050698295182024847112388306739148592347188486466735418959112266066372618134974909763666199769702628913064492818857474413576171335791312129296056442529374064896606865822530669788018581298402426454122502191054856868572228814856886302170031631736335787823857365495448752757428196909906723380557006076354670182699631105550454531585669605928604219803428189007218099459723198675570931849933994417683016802638278552098827441964282353275371913272920671204124013005193318192838837279885169265033697393195549998754524891888876691634054558266890700741353197433895708481457306272939436704002715432322434848353435027890535482815184935978849993919380278613942142801639477810626418230015871286957906311791411874768334112842534785622996108728711662461175838718744319855940242234294013016293781008993306960609683668025117757581690445672588503800004350606093665664037752861438069040892359626893399009106662143537605453950022975883766898216403666499866552909161526335282831046039882971791096259503022657413561977449652449479693820861706549043600999807168432743369023422638655556602497791777110903678115069886912474716374552790522459781372330875957555137345357389630054020461811492739022246634004210041937381501195520517174069459428379475741981291893969422470334163948708227797299111061444471375696493743351101337875292046282373437237203242905752874439694518811129521274514717904173167217683271895330027073480307038110549864818579723320229523042161203408756888493682607940171673357285426526795279272966465395203818894994725237370168336203963194702538653987432870401303982222887618556313513484220026391643853552637529764883155577351805714890271101698576214765661161971244562682587689637410041523698188154363970246658144952847128170314337552440181908158312978523255327761935476651526233266146314842094291561795234069756595283919895447187572292018726910645019711416308147624910942844114957278042580948814892410050958445025658553080775207366488476898337403026582554542504)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422942483254103850007240369904650206064988596152470150580475795983,6302385010374878864972953545509352414087225347607203584529,2436525944407211570107343936018,295012731564508993519983123,2436488466673677744489534298646,4090423499148424518974465579543,34978377824552296487448,85080896313483610685307660606423374362,411048357058066173695498780,304675872664733015638186526,3763492480676610673863373527585,3723878398533656513547049146916,24015571418791378763220315990956582,71783180135054858235495241966531975724,3842681951956134581177951197741,6302295194520634103388942634767482515994680517234466921008,3763492480381300674281539541555,279289906678997778231401013,769323143862382094693012028865614096640224236846619195,37191933081186291554877,34535493832798366833215,122302606976214152304122268360259017283,5665048142198713684233763371006647496075975248,3109858921414632362678089488978,2268127411667122595333709863507,31560479239759029987970100188420693,51628598500711205543414035395741210171293766562196386288671320,2436553755900015493231129434713,51628524928949699519896043558632606124396049273169792720083547,295011108088942715088804444,85080896432399607344587011642351163998,229723062631056049825225311,2228535091960079097015898348129,37045314008291889781347,422944291231055126262152045954379582680943082271293053778758376039,1361255759516408360197053730528824851634795,422939871096950754051176147202830005897706905265480454338145327727,256315593253331624262572657,769331183548727672809131016610571495780307228004096627,3464757987657644506536386364398523873777147253984306241654092375431803,230931840426270136929819261,28189921929233952086655,297428959638095568348846722,2357267556533577324573147830915,696981374102832883206426034821534257519237,696981374102832883207163850541287111137927,3109856503562993133419739552392,28042438110221288938122,168822178809387606603971444087015479948,28383162633512784452456934450775701401517229940611157479001372650624162445,3464731657976906482826158281680912451516617669917823070836164486666896,259947093583189105867266706,276876482852898333780482707,461828554846816746537982613,30992789678531565876414268742539926,29856974740725743986936139279145623,2357324384901914691888170343064,2228552018249989541686609058459,380830377250577804051323549,2287990063768852693607158782623,4209143638755366494642367699616,24339961175909212001093382643948193,28883300220580402643788181124979362,229723062631075845329590947,6302295194520634119713856102641601478522577353576656837284,3892234614885201898028365322918,3423140386208717483,73112408130840983329384587631895943853,6302310171990930008273151149957660660932531720749195893429,167497657115120075139612624473637952185,1911609144161998110052523809478,17525824341162468728607610947967689,261155133526676654541413067,222466703393909317098969805,11240626494312310050100074085998339775129754323,233349840089919731243096788,298631686324746573507533525,51629113452142761515795722062213006465952055228620990074755798,23203690676168195185877944975694552,422942483254103850007240369907973276054450885834729668231176657625,85080896432399606900892277393736375002,51628721106341882182650196577528597771276016536717606805478113,2357317124706043034587751717602,295009779797257610433043172,577178715886279451109385750502753301633766,83086161844304760256977487909752543979,24352620850743750105836,19797493857452180447155474391046895,28485195987994196286192,769323143862382088709620056250063178069891006797880065,276872497851704879334333186,631635859755516942799583184777927449516806,696981374102783336583550101968689448753927,51628402233513033905836414273899178052160669597200929925798665,308303093296051953671117578,6302295194520634021708545933988922523619619268814930057995,23041728506159402168703226862934797,3464738239995748837710076090781713868224261996363108644724030649572111,297423794045288006176938768,2228552017806835285576793922322,30108185147925248514835,2228552017807249618943145876244,2003805897119490486601946643012169627081495,30830500685096632955841576960924440,3464731657976906479824233740180940721827065167612780230408671700884250,296215310875440560202357533,295005647204103770776640286,295010370201167567222086431,30994037586171907878884575243016993,166172485720110228386743467371007908644,257528356446190115056556837,85080896432399606901774991719746804521,3723878398533872664338930375467,658863766021046400477284489219673850256173,3367337155682124784364033809199,10142403270453787094221273487940400,34978125583382422362929,34387757689040325974834,1911583752734730963988171496243,307088411101201899805121332,28383270468362135815917719595281241183958539880516417562984191993711074101,478752777568851908727479095,2416692306082340262380816702264,256315298033368850871622458,1260165177169609706096111527340017896493736958324054844,223678285904736399758465854,13630789516704225927292148277975872,2436499348039234091454317665089,19797899940475415060339222150617926,2060175245436675758910058470215,15603838323409956639471500241189478542131842615612490164533242532118237817335191083850,109623863426307377741239000459156761482101424659283,253898207106926586700665757332300110681,4090256657200949340478120762204,1990830052235756898354532096862,243021246520722781740604256,23617473472964891330952056802322523324280893815213237964892037517368505802195043228576,2047364698541441415172483304642159219186594,469077976774987722344504227,164175317381546085392101686828750543784,62082439488402401265774517267381058448408341716697728479418756148390008282719677979931564436574920207622207642577,30506011840789780536712614140746706,508589566540948050831092886317300801409797959502965538111908274297525143575128729568052613823153954197480138084654066,42960702467740748126043413401863414240547267995362800085259618421620022271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 144574308133825490287567913208743448614593611061750725918806961133144638953854655390083946080650426315379662338641865759272756609010895804099655057000604362363411211827121505936341002182277670128161233701958043988336014148317570328299527153190404591957347524997132497474193781045077919078920288619146007511470495505171742459626499189213464103409733364729594010706352478313947745187729652803827137184133331521174014594455526501531221502831351323749934782695714300613869895466701051457674780665757129372465137342052440788219223866119463330418309700687002833307746224669912436494747991101502543761582596545229647177504887960934045638300605044071390886186055720123454566662324623705952922427064273621094667445465586761808080335193420660883257435028370694078659880589026223781709203576873933986060992648317810605353087782049763986490051680337417897744507725212047371390434894433011767661668859115911748964248059316828178806801414018486610083221114362509045239990485151233420162021321102742246175322171611493955508829667659779508811222474782314278813580723245975698093329810631040274742918464521874420008738360852431704776773525884806583333511787673535166114811744684506996991528450925939752257121324025028579309865013046379997017930426564095851225910769058252827546931651919420231080537327511703505133779957015033253484796809086578624647910396752534424640022067160361217600393178360611798416024567394097779530171295693266260051905555411028216928294644576345289761034527351753256628412423887892920414649366857900099114042524039575676245091504725262203701573095980028491819479258592924361187369867391592742617800120980989377394334113029791433471705657769559114729222981692449569600967562708754606579597238901996566803644505481034083277462701839808249494172920628172297299982958073810391316629678455987759662124620280272228481209539111484307875750763106986733592999275750485340563810838442464249883818286826115525536642353339334593878496085871486531239595191251351327724533156403235236839589356268544168359625202689146081164113615427324590769413626596546027387032819051480670109913044260689772086183403802895009879007278830627555799505629738410690470235255685887785960230210755503213003514984348826902669501797366822293279192696867499185216373360024564782251826974706156391468750400070309776096408703871271278589868846839350013701728774499788741061553914551174945093730226475311302409936263510442806419791664198147152286260700980177521414965342863484180598583505971296118204059410187265107469888754075834012812665304037873992620720280280829917555177101599435806130022217938499690912996156710260085273871470107891497716447914700912027586015797346430759314343635589786611704485539263472439175554352199779661427393390981905219928389553949593834114396362127137595834755678957946555555853819126057815771887957885090564547453936641328226929319244125832960784088721147947736748159639454527984283285855286378606978778703429990429305546003843061439609572724068741171157619820874481702941499498259139814213533015441185164050677218428914182200759932324613925364898760708212448650221899841660826557482214430202613898992807163714417422589333315157511797602236881010379336055425154964455832962080433742300943011219752111622040966210993486435459700632325614052077420288182985418580703147042944533301668919792914187217370244348657713597516153634461598271010488252261787515801453786617425970815914965106579513840853068385330291925)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51629064367378256543605132729877700043292970351143799959067697,1822468997523502718130885729403,83086161844304760256959469112122809468,2297850062753755709945628728459,9367382068916175089827421917088299741116436960946395421843,3208861485036234814373688155287,10385831803404314033131170755812516,25475914801685945668672159140977829,2545476760369310130794398358695,9367382068917022567146291693758844084093607860542694595759,1904776275956802063148193152154112069010975868773581222475324325326337460879138073,15603927239065202972226740894107463538654627221930272402709508253569150222782878588224,3464767862090961103873620508518984812687410374654931375099059626614091,1904776275956802063148193127553357623349371339043300025526651007494166531692862975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1920099276596440730975113523213864232893341715326659405878927891209929405655859322620033876390201581534368677372152386023265428963174946124002722823580915261887628271058417396565720911402592332845939637142035711406741381320224763758521014725815978053024849189147584496950689210508587279633175965722434718835133517345366210057210151658030159484792195776831529526920016552929501985075613335994076682570677966662063841450463419290311162807277780106304951243056569457370055820974922366442191710340315220385598260425972937438377657883646921331845590642554099983481818506436293881166126827301733218363653700802958162581095446909713760647358097249763571950691327959583995073880698119698032414512398802029587226306378279059180941716428034244649182859494539652770869334302213224642277499927449679231496570386451819573265396142882320700103342682933070907326280524767932251770995614068960722625025455643403755217732926586533753495668701816814470628862938817601287442156535766503083276210435419139515674829772625053535532499825678015717868527591991927469204960592543584139687853989988966409259158270416870862824725951022454224286393694659873126474372064357292053758293605949782784950649394855423404979189362156433730263140673107991374513056240709294963418541644326132982529476727381321438763825194695323996661936211166473237816168185065712819149805435053161049187895369525969801991392326103378911368178202526840601938110448516422067976794062084901910181661838070544436974480267310945535256503747935678237597064975800000311702679580871574356597642988205711587844453167349256137301571696613747759642315741785550592201867353163587639115149076311490202009271640483202957740196512057840668985648715396146518139965381941890668367247905166354526484489051510594770400132174618562154890666247104614924389719865854619645762424848761937905194276549244575821004396645692223643796291503183917033370465460825675937384998603917901044457144477217513090922586704172499961248073744115433949668624995752635106390182999436854580159530042395876469454505963960865432108996163581764122930421983273921908556498262462166284319701317313895509963785787937519440648346398684328906086165592245821384981723978615273737305000903462503226637988503668341886196512741002953235867021527205176483103231560152991038616657266894429136665216670366447429461274173482520992723246543664242422080107642735221084607726253267230124614333683937339060061931714244728674122728502832578650198925757336681842880955165028023197990469369344255587793017498012411749024884235597869745570449408141226646710021615605431287099345484225630974224920015937208077162822359686807938583791701715692518898809230880360384118297969076568536936229116901367441831195977959299139536453046814860883429000863799269813574237279962376607706095375904385)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51629064412280337570214576479352858281386776221498064328105627,253908023169185270478725872963636600477,6964429060838327511888881013093047527741291804445689650852,1911609144309572031850236911276,2060165573882382757501375749806,51629064412280337570214576481300009254896475686821936609271487,196735561181581219042491285537764318933,3723878398533818590357076352766,51629064412280337570214576479352858286223661064359215996772191,51629064412280337570214576480407583232335802188168257552686958,2079973325008156795739418224167441686962031,227986990759301395427102727355400074613406873324261655448977577002329096986507,1047162827238159041125023968523443308667496314953356047297091304530680302652935963609528049646,136960766179879066553397017225375703265039579731583507774184852126912866994459945032488496043921210775892382718628609484100234848926190673919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16268580322194920267077871295161052858419021049190219193702586024416955626271331366548767981067343267052678418404456598813491857627216956701632090175835971408040570384606240815278626421980939919056426083228051618337124509939648485837357782364472510908453146344245111126914481373027738765975873998580070736043293223260899753154044113939385447504378129325450854230107444670059441918446251592624311792415574771821509699375124376795511682811152500559039585406450132488619470097947172019717866389454977440905327659202859433870860666297673224025953216257892766695566706632070446729666158714844978822201060438135630178497867035318552546615971901418598348619102974813509284373985238027792535780246197636564973178471622095854304533146866331974988127826071816741528007265961245154739534499217029868780001638900357497479089232626088488791685809507003915730082739752585257130468292654301450089642492903872053690920931364333810136009194368955376761149269550334534347983224721958044947719733174451866737460568030241171182605211048053074924917721490769326110380388851891337575691403555430199882387339708606058287559711749234964784928394773445472878745073286337172433325208798130807652447145593373513430624559489868494244515888602305868867877367408087383663324848599248973557515329138570898142162294180741528633589470920698320609288060654032187538100036870928789242419184445447411978220891945325679185107706790640995873877431810498534405135476927851552311883893754056119124858270658787100910590560272502109109673086721574398037754693300623690783106537161011305844088797354556828745585526800261925466169965183109486584387085523517100462358388895145065718991716564414557640200296976527904391508943678789807124898963283825777721148452998453451270612512478444656615023979824828695286882233073679938310031673372113590492905227219872599290320115625325227361821219942969207108268397684496321696519329915539289930111052509750275145899400309382742956682954349664273012298258179916636101879929944526614138588162299268744189676730178620885749380127670334717308626070015368536368982254398991869566528120542157323983246506940517984638842352673146742782736320671207486857248733525046627827945355545294817787508418518007881616511105619505641070938881220328842246889010663304315161784111604943327953682959480877397103540580082450644774233013888978198635624781359980442685997936277833362570784157524049976142530604656073136950324406735049041122688165039084707106836784520698861591006445414144516771160440061470898168777939378416757457529065013484737747433707928357723201282449841000743248429090820316547763782276681396410953474792902534018168354015484584560676970913366343198455354138551737845194418511353086313087581648058174939109765496127809299530390527794301704053555168674530154663590821280013930207924831776728140371236689575214924303144)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51629064412280337570214576480650972147579622233255624568119372,33797822254624552362064,276871759909884328860098641,20284826335851861729320266833141842,362693684952237913229598805,35273525725333334073441,15416473566350498960768513977294947,1911606725867474862646596968552,37192960029470452228203,33945143977044304175212,93911516584763439212223121532206213151383084245102,6302319153284223758602562959271406338525677285849834102896,33649113238778796220529,459410703171512495842435186,295004614078322860752019571,51628941800665908967547857171029582208917015402351868390056052,297430878387744801109090421,276871021877967608932835446,233350725605710460357812343,272040041290279719398940792,272040041236183747312164985,51628721100354473877836959217281894049615586649747273954009210,297424236767143568129859707,233347625940143951204360316,251485055405562098671165568,2545476756089449403287930675329,1238086335987392001253194375298,2931588307957733810748174934147,3525793483957514632296224039044,3464754695040708991683736265643966382470991485846394742870498453397637,422939871268608216118839821555921760101861473406925415684309950600,3783298311641415384663353434249,2268167311384726566704895467658,3723878398533908750318340186251,3763488853161210071018967539852,422942884890439415514244921434756112506443132563377347611053170829,4090256657200985369275139727503,10304702164991478743359784409112720,20608176124192823071773857920721041,20040932297552012376965537136320658,10304702164991035931339861804753043,85080409535713575534448336886492700821,85080734083947566003203784101304639638,70456386216586847059251190246918004887,249922448552422045979533735536020299928,850150031840616151353623160623131805535075323473436825,28485141944798668988580,28383405286197628637631359929220042771667086558094720418225380330835452070,28485195987986680094892,1881890118967272017599482241397,281713808976379604833345985,2228561688623078371256443675074,24340129601038615233457584094716356,51628500415010279420057840380940118446991875733190572355527109,2139382856949714265776266060231,2228535090779487476296339366344,3783299521305050677263940297161,6302295194520634092489272906962930207963389831692698788299,430393531643407235837731277,297424236695074984881856976,1822466577016127052733388956114,3464723428847181832536957944987669969125588362836378861614820715045333,3783299521305050719057461846487,24421288964529243791253746905588191,287752387290192760380301792,304677201316954599441965538,2228535090779487476296339300836,2436525943521749829174854394341,276871169560024181851693542,31288920806856328880615,307100807313386580942823912,24502408684908899884795727566807529,2003751402991008639111279139738506539573739,17663899846303076964073697593491385225784402413,3773394791769709966293831426547,84416120086088964778120943507185508853,85080896363070128997650544478802846198,10385851605610567035968202602881527,257529684737870812538511864,272041074794409176534131193,20040902579736923990031048924275194,4209054166732307195291261739515,5709671410667825758239147532401347876587184636,459410260377623521054335486,498095886605291654644933119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 573072619819277054500016608481905746185176949237725963762127391532712853410578485332508739172746848991225959866578342069286255324765258008972446961163683190694199022955841014753356869401932944045722440274253564881715927048084879180383043972998367061408886815102589510649952616119514746279005332354773819435132010543659099386966927128693926683390449166539823329950774263303969472518437181636749025710319893830516860930058509632083049652153094799732166000271354288513444368314924826945877898062763102922766393443392831873088815230124961449155011008250005452491421344775462947227143006348293327839173251024535750396859127614864843982578848864056641104734630171377665235906771234928889594137266399303251550861612224426591181231588189919673166516515066972473756692315396695437358711653477998216120869549066603066519774455499731401314094605441122416187977102917112953458301898571881976996669475846573475661538596146340628184652355821251600569332956132759520512311817716617322294198297283456810442219066586287611040626228105132289461108263956067578337970437586512006778841497492595104355847860446775705342238830278884860859579695546873344486060826636860885006320070046743993340234487596525462068858634551989229393254143135656342095180289936049900803403348210983038468924963017554550824168315554542047717781187757751990946469608674263203854688040483087518598165545241570037795234004239339254184217540973236734757657387617886359658755962536897747062037322753164470349335683637761205898825641002238064499284677476334887907867150302134284648178895091956200188206924698335793440553563202168014027010585393486821066531672769871660827444331283378981032227845102078924043078653929089698300014217467274385364881616703033829975016177247446600097474479370226410110726171019018058763674418830813150693981244520755638234526013429082238262828327853600134274180426335338301304449590210378544563619645403115853608269260185570448587608247191184253690311543377318036494189894796939540409316412446513909416956907719769693671140822225120186235958885755875263843126694315198308573712142734919304937865460041201944902940126929511567441577167714759150071227799296869652552342853081978444664876595359642641675612916961383885177488673276488185460975881274782660368618749168302630569439395873373284997711505084000362081539488496516818114911892609423522860604033527868010516112355605258359148863488540770837323178622269321777771695784899676658848534534506944412748157933153091573991809202690831994989024284513180367362148065524122572901216631671585821708806688209522419305347726050169055180494194366328978173239749741376955042717362485483142022649807168985649069685452467569895363276306098071064263923990370462602140402307705409608677159124546775282984771723688436285442688597784715127330802682914854373446497056046753684728415478421614440375624158627760273687749031479916424719322166992144649972612822425546407332585046933018408840813417807551514559511288987332555547895155919546571956808056173893563031034399173258406494219685776962843676533962728588196369638783997577772507808746723415955475436591977502117043988707191735766340573040784949203143266575426566838123765498966846659235239581736085477462196052506206613254728472)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [276871169560024183193870855,11463808176851005535387547827943282595659620986,31073909396492041102154636983476859,51629088914250059706436485733315086820523367258758431141962365,1916655063575693999298098441904903649043071,673062992346606784275020432551803674950465888412275095965907755650,19959772941322317524549829649605251,295010370147117773816504965,297424236767143569740571270,233349692191672781339009673,2436499347153718307328715694730,28383014289621994837134889774315854737039397666954038182069680516624425612,78947133719417417919987905960801264334815701719249679003296397,81357540785805903333300849099313008238599006209923868256248462,82161009807935398471071830145483589539860107706815264673899151,79750602741546913057758887006971845636076803216141075420947088,3120134566063308152874402600754568024596970968582350413843962862716947835291640466,646734919429467487600540947414276733889334074297113433283031376531,28383014289621994837134889774494282476699450110701644010952526197858378388,28383014289621994837134889774494347818890078390176174459112660895208252053,28383014289621994837146865319222885789782055825278593666002023395184812694,358266453916316679410263223726522894122490745294385079961155090913971374301847,295009779797226828402893465,430406665797251917004546714,295006385145924310243320475,3464738239995135764649498486247553514502750831922295414225674082722460,233349840089919732853711518,2416724952245188803124070228639,3763492480381300654490329719459,304675872178476213652300452,6302310171990930117170156895166841303900180047117143155365,28383014327470609014821552712433182760996689719421512917520563813622391463,28383014289622196366593139810381855181240869830887081770926962923206517417,31436566948994058134190,167502687241840722303115969454858445493,1904751845872299062934791132734044132027804909395452496355411242452180901726200503,3464741531808504159714453016249321102442264906170491637580687381799608,2228560480287986919146734953147,2416730996874286876269943595708,265995560126475717472068285,3763492480381408787072150282942,28383014289621995131478798443282881993865921311373634794298295789290791618,217631442693122987642200772,28383014289623401570084426589541246775762782488069669737370230636609446601,1663987281216199845507476792011,203122561970316361427985101,3464741531808504156713989708717846867091709243711085565198515945513679,15659882301934312215355111972315862,3464741532411204038951264939748667912830347644538653466889781872337626,31436548934595548848875,85080734143368687593267697176254227182,3464731657976906482826158237079422054617630663675599888931019484996336,2228535091960331296396007842545,33650104057087244509938,3783299521305122723869572932340,257528356446190115055903478,297423793973223808626893562,297422760919513692418056956,20446778552776890976761374972977919,1904756372534883485252177322198435427487881878437966059805938940128898714497884930,295009337021345646195942147,233350430385732287898362630,35126762546024131371784,28485141944798668759817,27747164064665387049738,28485069849815329579787,34831578539479455081229,287751354254497071139169038,259946208121448173377921807,1257898213499882300444222694160,2446402867910741228296811520785,1881891329073755308344841184021,10385792179652536075982462998848278,10385831759876785952599403114963735,10304702164991035048625535794324248,3783299521305104720459468743449,28383081742146818054434462126535150479286187901599927930294596836280148762,422939871096938780699636789094068724317208372618099992639275705116,6302295197444083425617838705190071144522828258126111089438,1257898212762012445133373874976,422941478819713548814015445992036452591437767373971944819524018978,286550102550648480237822764,2476177510334555939558418129709,34156845569445014835367112732189487,3724022261739514609115563041584,696982703330828668123036808334367241249586,422939871096953747207376910885294404460019884737959592162208686899,295011108070930515604153140,3723878398533872721526152504118,1911609144309572031849968476985,6302331124078447445484128487972326858326428815944207213370,232513653060585032635131001326648157644725205898134749490093980493734636593979,276871759909884330202276669,10385851615281973592885236000531262,51629113452142761649600193253396814639808564845806553461596991,24340585156928443155325597608616783,295005647204103772118819664,2971186666981141018193452114769,28383378326251564088758160922101286262927070605977875451222405622363759481,210377887775435212593767328,307091953344616558866768802,276875449258699078823486371,10884026937243897532080031589239174628882162669,259947093583189105867465711,24339961226686310358480019850044402,51628696568441506151476013925542335459381174870065276664587251,18580479937245705474918397387777012,222469359995307095705199605,70455412472758985807693058785398694902,939895361449779688318121679784259522047400567336281079,162184396411408589521477348556355544056,217632033277264906562970617,422940675350628559768080690776976844439891845468784105761761829887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1537382938294088959895181835349942337317980473805773650869314954011221556322324885806261267507435398016266335570917992137304860632536128130380384392885260507650447848884853870227301283403532959214689048031793096236759625477313341395287208299626355391629797148047263489812946168148232035838788015900560602400906788237789230808709227920809685071465216226220905580517599550461697134296382900970720029323312649075919024417408502107656941225826461221525089395341233529407844186469386550103232284699273022172038543876796998531902793778495936794904474559764087423237401803961449536324310946089886270833493277439029096157404196199047826988990976754722587990034968921941417468036888496266218962115193286697498416463356603083118131629838217391796569798563911208320052114137353086421713094626515918460797782129375810781824813831593043380366613933950391902230559434896704987557405984699150864221778946856357457085490551711810831020079644918401210256181435173622393395194605562938796700992732910681291211780526160615772185990113085172266555788589471292094167795550952843339518036373886428191547773580558900459721738466104639011277720421645342654272181547741597070058508675004648158952092268101014642863953387423150107999517920672109692393851743754995329755878323351254185508939799990783422740194945748584522763137271713495248713778270770706855594823693261878419235752453527967387137535784228214793161583908832929196834939355026273569377520609800425023076060325692551313870324773846574828834839044632038468587297129186968317205677616187570279677320420845110063792262102430047227150482797289076480015267156234050223241417980307967629742787185968847836638866841175015499968858235111809245155747925519442342839020517552133297003854228664946924332144836308072990833703846013348943844047630897755637597895821200930937498083789604090432094962521033213969979170109919873893184221251796587182800074628727536553137585436784450274310411176163244396882728390049214738389686152249255259556988358301459106942877331188269083406752069042151976564258634861306473265198877326888186942149052803160732973524954908582412388423520361182794221037241710011112827861649828894159001626242187452041934948792313579874770803758140747251663050310733793869828550134935906080009035723203943747055632368394024546028279970789803829204381804897988958558528231415541084496901158300172334643925333727609260752152206453935203991108661645682373620851574558306697789397397835786745612916552546259968705446003964621641622231284451679619498170427061276298444586583787436315843804374400953047008276914640794082448834556359512320175870117622030089177444406899052023736703521958932507187180818091241305158061088929245482859417190929044313753661470270411755167094919511805158515231409706136353601602335818336242297523485507906029622888470645638797182516374166425595880527460550037317984830456454466322390929407278318820730395571241017863280810178417569773395061657228661455091833807281468613557298887437339548328030080834487311882477529786329415584846051918105781474042362316254511795080078120846342172622065393370486087246499840218708466634638063747719304828734453721124591742306885518133531704820797585698900528602909227340538074793901639025775054429755904987649999494228529911212556017085557855017088179608923439938485740034355846428639320978142783998674056)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302331124077332293866727604495741336456886938647922123853,3464767861488359280403259020074288688756874308860878879276873926747221,8578349728613418587822595957173036278695486323294569244487901181313221652539787072541410708595807,3464754695844962729356578874044125223762809469103765821690267452220512,307098446670588099741787236,3464741531808504096849786562093790105969626425669338580226182829483120,1047157852548793274089747323277560006571007456996962826719520235445349460252033392726165070964,15416493386689754300513593473180819,210376116743724018434483349,307090182313070274271421590,422945697032016868746914838648264924366205636860958948116628153509,24340010752750362258767647353644203,24795018356953785476301,232514205631678252636577251347628720312029010879015269469884186818410890831074,6302295194520634005374992889622020537424428698215736845606,3464723424026122416642442599338451329931813242311577990192353090086185,1633459053337307130632313672755459929154859,24340010752750362510993420037793069,1938410545323262848902126572510722506499374,257528356446190116398081327,275659882034625199570986289,1257898212318335824243342091590,2416730996874286876269943760199,6302295194520634087044755036029844386263735279797543544246,51628770128227467892558065750186093837338562738167850108102105,422939871096947761262135021265643778943330631838761135227553621477,15603942074025544621658583069664021619842087790476353629456928547388310871454036436458,15603942074025544621658583069688562500583280967229576780328393896933655545147309860351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1262288937480908347496109775586235761975459677164588889848024330437426683149572612376508025711349097246558792591606080037596741308889007330123948367530695259674367801102189598601572095612734079956879183180093194705808400873457409501157467404948324073152136915201981207269716439443558483796272738775217992977401194381240988346124392547431442499819230655772371652109738307485073307222345961947680220863646286879833633801221481105782400143162740943751709955207052510884390030455012421214897790979653171145402209648877020771582986506202541577916649602791610179458637123338511233703625874105678058395668016893315958214787221317265165364764745095524319315174068641304304732648810489375098274528522056734209574453685095855263093700932849733634348085633363555720074866180408762078747222237903068223567813167691958135351307936891025966698980351256447437783920331314542155548487436309130164596595054105024580510073888723458678367477371568599879363315402351931802165435660050886372731481699314184372179763360926121455877684028190401708167602171835263809807016367016281327328806626680626545978515096514536702842078889602071013793055118754137373886663787989866426712993116274306995540962427419028971039256444687907916654917044224784277271812212775635470569661971767371638132765241090032776076916034156950185431993368039225140586499458456472397857010251123982169826466402703405349289029045485504176002604986199928839146801446075704836561885281093975086074044679349391807383175900177984770925963348079238293942224126589888484369920946647094832107080311994119623514538738132118110107506936331060667931090288592723588656006961144657573717573184649237406622404579239576673565208214137701995923616010047706142079367625725657088523050198519228484735896065270392034861709095832430435242958781300908733679742827801349713741233554458901709454555464328210945619060993660408082389784282110173620614475182315819132729445997369208251858198069070667871624120428502203839235190087239678555507971810058342187416755342742509819650776344262686118100036298755981661283049444897311729394043292637648960118116138749391285293575402309665105844104351771535726370527651975692376290729778452557322593210386956074346974861560363130771712216785586506648094709775434935933519113554713173621858512136637485270268676896052503235563017120876225267056141625795522095633224163545650565178950498791011262183995262932576889319593931238946848455843934048052404752644988363934121033331596847431285558479059813857708864395160502863460249150198100712522375931337960244233241413694699127583590114478514133007594152643737650440861455426936999520789584645867281886904820788276875623722406912988989050923932871707429554001588364793621383682489999968450635210190429106112555484262757234283386537063067238240329390339644677867412530797817459209073517123577486701238953724710996121075985126224809774954063892149772979090671540569075333126791367616309604973128614318)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28383014289621995131478799174212150181701619430464597225869330587663476231,3783299521305122776650426033808,24339961177118580614634365438305937,6302295194520678737542459317566153836161354548307138356887,28383135662045174380408302915254894504410484645646868499386177549122315981,1257893376615039324939317618386,304674101705382902470846166,422939871096941774585963901573106350608885688361456289671108011757,93911516584763437589630339940706999072047089755893,328834907061401578908133111,51628402233513033905836408292210917922870034020418629380089592,37634672962157171812090,19797741476890780271250157168895739,1881881656486462648809960187646,307093872112330767941445376,3724005336778148101696511551233,199392961962955412395102782254962550530,25475964284228668315058909844973315,2139403409131369572242070611716,3723878398533872699523302991622,2981110748332759654290761328391,37191446432922193012489,10304702164991035066639934303807242,24339961226686310160317237124540171,276877220794718876200478479,297423793991242609478182672,3723878398533656513543022618385,31731822944967077963539,83086567541974538243880703814135228193,272040779520370227905406754,24339961177120203982164851285927715,2476164204180808097878546818852,3723878398533656460770491016997,10385831803403870842890248682514217,11240904201946239534567874542024647284098213676,19797969280834093634738913020618541,7356864657108652269365480748969000631875487073963955332912,85080734143412216007620714575462934321,28383351372884503975690106279782535065875692545708259206384378768803669811,31073919316944844212372974356309812,1792736672964331551774093551416,308304569089632041884657465,696982703249649497591336151901919766652730,279289906697023172663289660,279290349526967332749223741,2287946543324916370087401498435,3723878399419406447471489754948,3109856503562993133414639052614,2495990595001978371718526412616,322075131205575290516643948920732466597251744016677746246966985139907975128918,28383081742148425066038507078061098202491888514384592302064635244797405015,259947536305046874896705368,276872497851709278186153817,422939871268608216118839837893464111009272418097329165444670990171,422939871096941774585963901573771370254947249740743994191954487135,279290349400862145136535393,276872497725597485986129764,1047148401282196104657787197771724887051447837106080570718361886604028890265041091758242604924,85080734143412216007620734373381941120,19960000754931576289883107172820869,304682955638128525574449030,379621450331966111025309578,6302295197078708016291095312946280391558949563358544045971,51628770128227467714141225761078627014943129536394309433468832,769323143862382091369130772758753510083626393866250211,51628402233513033772031924471495049253233051838364459663271913,3464741531808504156713989708777739887145461804800666044751542299830259,127827493388899630717462141240323343524891108494850404300442927451331452355951905956341759]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 129414369640254775893493054216211858480147896053384372423703273811651974359181057178126972059133633251877589720853341890202596234312757499260319324166219481044715995862701635808209685656414487675074382728159857239332844228637225736187420280932721806982703386967788114353708616990650822317132299560997947567916450700290696650901058608665785697733878996211422425407700256021958081535136013251908929869412469025805935460572744660854821512988063683458496060817744009358839420981514036492477917809302565024202222293471754056099180233964849925145898533596538609432573437116045056419988793943637932198326820908209351066659406189374160662976968404329600514309893195060884718504118689775395821165748455503152230743304452834621279668890966694631853152459268832521527695797553871671137562591366239791098632388541261359141409899129290380764546914735187145100819574791944165964800115203939657092655717940294597154152720677437183320304686606862793774366842123315141112619501531436805825124123082815280556592933884258635663649885060689757211455794053276610266890523292211665690087208105586183754030121538738741622708679482617619192526271272927178877641221277728027274667244883252088290828214016552754216171635047782650266452621858244634146778316857328006770680971417308441513789217000602552403885542455867984586548132072552104945866607998290418496788271495104242759687530412759659039792371238306146394877271868133809208330785760664634038638489609475738832280154345776561934699176601171259448546635178797759540727799857291617253698647117698424659188670112354149269132656527436918149978814616404218593423682183398262890202040435826690986339225251153874623845928764351641245568286859218321118035060149977054033048340464782562719796205141277707386115933778108294202503745635898219719102710171122482342117114151104120959065866597962140345131151223179545219827730857258534244281281196868879174894752583225556202485061529737270393894809434359066971438334607419884058368743821384680641402922514994479026209370124030674323289288543022211482443709871861938392225507875396623891237802477897869807627140902791420522313050401980276724003347320924036378336026703446850180049913352368105695412160022618565982520808754453704159211206576713029000825709362248034554335977845122864967461381713791854893291947244311935841224667922200169298136311577312879698973079692861324800592554274025579438168869707717458324108134710299740169240012017076665742777088281194446390602157808050136001437361071602602010190559822496051433921514524630590362517057595699291331226617781704137428738202739066049779599756174705552775175108891469647257459338112739986660758338874124931305492389345469843949178817726249189270229688283594973860237118063728591967136378023439211356339811698083878197048486962082144930082673642535659832241104062800509934504173986293274891613799571065574827239112709613953730877303537834268309879858740866608646777797249007424240929283705123672918463025452975955607528103351176668521921871453430377577852546404915674469680638058508138800780697863133986220591336941004187003564)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769323143862382094692200762221043192343144044567111777,37488323869908682713187,236623192436021264718125644604373084265,3109858921119466405711731140718,257528208872237526721669343,696981374102832873534429055931778861934816,2426592200504716304403579644173,11463808176851005535387547827943282595659491720,20852545597965172550000144557713812,30107896884559181425049,275659882268902548737272218,34535439787401395218843,275661653156333624854227356,34535655960183509002653,304677201370999989695064478,3464723424026122416642442599403790861455004598016850364022177797384607,167502525477800362327216208232658151840,81960142552403024686629084883941370107026694995377147793025441,78746266463885044135545160699259044901982289007811562122422690,79750602741546913057758887006972271528558665878925807644486051,78143664697287922782216924914631108926036462885143014809184676,81357540785805903333300849099313434131080868872708600479787429,9637101284108571523436023676855623087746057338775595526566,9931340427954822184240826306068482451000855250234847144359,10029420142570239071175760515806102238752454554054597683624,9735180998723988410370957886593242875497656642595346065833,34535493830598265842090,380875801521399921005176098724922854565059932688275197002436872890252421310891,3464723424026122416642442599425571591393975843591509278680728295582124,6302376026889689644801584042889753208177096706724495534509,3464723424026122416642442599425579567735605272238302546278400988195246,3464723424026122416643904457912949925510504861484203328369387621493167,304677201316954595143362992,82161009807935398471071830145483847039851793019076549800536497,34977837320018503051698,422939871096938771562798168875190870908728064307078127027392784819,2495990595001978371716375030196,19797741476888418943878138688874933,422939871096938771562798168864557047110817046180612547630902421942,15416493386689754300491601089571255,1328614573373760725557338369930098065713593,163510703383652418382148109888631777722,2047279631194966055083777825391944638704061,1709747439026171532406990828078286173448640,15659694097567212688447393966238150,42076510501185363596299625727672615279759965899495237688969429553886341579,3109777922941762106782305298892,209388686470580628972832027737497082805214910816643624455810102160875766756208805401766399]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1201597334944096981291439589238766349685369376644360048834736676986430537029478212449112691622686111168436594718309713499849887997028969058575313306566231586555766850541961233657604442026621367095286850586828756258133482764625310678225813541427386252394403562930466292288724719689941597740459814071539951249932747320543579213882378604397712073308352996398892906406881836416023928481811636214472576998164203216487943142986005658284119652810597851387278756255265475634294523431823673173638169174131495805926342892397638048646065381690650927944461376147473396364743553927292699701421123192120362169261015510761825730855510281659704563222601295054506579250355101752632120609646625347157836480863780853737380429208224535218167279457884135487528971356209720387434251475137951818940893454454037899832515392118063596242404341708319044425617522563971302482164043073958836199434794590158866580914349525940717012993560837750686623090279974792373492360279939963812803683196490403206975500582959428857343920156694275342099191092527535708398316006124739349423380400127473951416958735982056025438139421313313104255995683528637404880015648858688201243343901331720823391773070488074122560706439878839377379875353619254020048942424005513411094001193274343469515164881286406384268723600310214419027310870848606028269532573957831687077870968700843172898614316478789070962366877203957831339473692809751883493283491691793515535656126011814789875832741363123493552792280621833686745074731313841165468101062745749613893326601578869655577083802589652162826387640496454896688571717254436483629338301492863425452241607042702485645326248082076632663925716688704202180971136421198958676591699820122579032262851333373740260816715541423062082106679001295984838885483121577750200613463296115489497850921206036267435655641897918350413672222787630110864231475786234175257791532483641012937137724390858995638754763844518289615227233951766448119682958051556447020719628269849267233193140392004609387633214324175511765326104913325101229098614316228361124042463631962718242727207357163431425552235412986191907842874723357368503723847849316196423448631956501431536636672025383867271684012398076243302165527494237222015350877581183913605730202540001655024819729657859730105570740140340242179239201743893058504822908224691476298913127960687166907623960540602403974602707161045473401640432349357004020489213215964554234304733971092139482254701037510560562234676517274137107248424492893396346556267764683299191093238365181151632587335333712881875577091023406095256765361378322638884363081739106781418887925835900998417445637784145526705513633965071176663710873866492971226155223543842545347074755778444082953985473949551331725953885851635930719162174760916348652719101201793401036512405966833119848659167996912410258476270216999429403121640988953883131896729937533627108308795329999221927373709608651702815478571908078210285569787722644007460555424635269401047453155554649658548417297606701164497650436472554739644025327217495414097353684)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302382007718337606597349292217815875779028814616669366947,422939871096938771562798168872533064083019777014356767716644367012,10004900213916384849442026963371749280642798988947636005541,9612581355454717301702290124421270129636401773668633848486,9735180998723988410370957886593294864325900903443322022567,9539021569493154636501089467118055288822702295803820944040,9931340427954822184240826306068534439829099511082823101097,78947133719417417919987908619906827867350350524057887926299306,422939871096938771562798168875191844632757348444023333789997607595,422939871096938771562798168875192818327100252663557174931177777836,422939871096938771562976618397576895203919050474037799127352781485,43733697987831625904573147427554064223936696138709127005430300493885647534,51628402233513033638036885849022134933626108456543427045534383,51628402233513033638036885847724229087301258314287888715623088,15603727121385873923566746678527070388964531378538615595048293939218701598095527520946,6302382007718337606597349291950414781482724188460619147955,769323143862382087380635459305672104247276837870676661,245252951054120384636087392799660190414,680645826161727554313344698854611398044367,6302295194520812542021627086244099432214663645958843575002,24340129601038763005572956227250907,77103905656923706592079835640368343774,310731423478581585657080543,20852832838750538544740472282589920,24339891873029890508270741239016162,31879811257309774588653,34093060229597429738222,31436548934596890372847,302267762221753456221334256,284125610047548080298371825,379611415068972046080715507,51628402233513034753368186298643698527588247014124668493146868,153552027870888401300794111,2129490217410944005755097623470,128285918037106216363040850162427177912,769323143862382082728093986082632143996535555275271131,422940876217905047518028825557173874952523053852688648716418460638,3783299521305122719464814521312,84415795537760665108909697530328296421,104510035373382395821664052612957919237990045494253,51628402233513034753335517197333806781887548608684056710130670,769323143862382091369130772758753510083626393866251248,34535655960184314309617,19311171596153290128352622249683956,3464741531808504165700763856615625131270821348729221849253282523294712,280504588423245939216591866,769324972166845244375028490218844723143482227457174525,298637885475724608382741503]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 53767862844611684920027551954867995622691300004040800650352078169211501621214005590077424171586934508791047496320546129323554936713234550973049536358632475055522728970964139911583448889407583996858628484992362576456549088593019915299974349743037961601068104962115238788496271609999132268146561385295596280564803915173737300157419045911593351251518349874059743011944003864373971645519359037529630673759152369821001933323695110788319971689589287315154281645578944023680225529662341876520766729535367103940089842494077033975629824558658155893114936610028370220486790031293456073318397367478467963636354553620738133726758976282000689830848890558243583200678699833241028973048960014530833077387351377098243871433429986337018459322646634373975916278470635782907749884441887338967843948861136770833455217279714246500146572290831978214973144501626240115360650334296101183858193727608008560161769259042265192250825974225347609159755525107864407653758316456122061113611302118781432622286914093514621687166268881017402917847880813064868550972357081165925932000344874385671898157497123384945793480745351620589684347224770124185432561020680145803289230261430596552698816318083691120498346355084601247306461087098637487950631003801675329367914656236856987380579559370606640412520470587513088133416948154073012882743676685478349891083379743991443283618205422155562052904832837011849331332204541204054234299113313451347171664910822444306578703115411058063118276588545792655800764521874419987195408218158452461815401703120844947388544800617215296804931432996059598506937575855078875642106298213720499674252584934870952721225506251216828831360601167541705693810309912605595813541951574899207223167306766444933435611836006960157044229576762037403397783613887564448625445644476469311957112688545292464104285411679533918850578664921081194192299004119928769495709633264867797560327658107206252474230856622235957836514538942025587073027924350864937782156178640654573219284201994847634263321231200742862156950295788748962441394546629726264894082945063508146911250686675892620706076634370902001860548056842007545658638796297851459732437388506046635475595612057512247649057066685990217105386848503357572258170300426153170252886542814199356637771285918593681731527671707209569028113879619061621143178591243344604330955467724955228069254824196639011731941616299909995804460843754717629700859237400308522277316377505489961935775725810802604067607838285583203869946027636126012943388857112757561841412570244881295191731954698168905970673766255347123869241786662568300697653425685820350667434992824012037337212013039287408639284074773606316290349592908069862269901976598856314083460292954999391074878610444764054669624394996837927559364189454355783149003747445378294695361976531852279546159537657479200554991899659879715867643160959215469708994264824431661545612400041781750703481242042420815406256016895076988894137999429795715880766074688672076750427021845616782922788931359492090103736515355096697837495428031584133182010345268393997991126261618463340815816816012720998893)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36454819997761696738304,6302307178834506264367937993750861273007799112152588397575,17525873885363507408488817056033800,422944290961228144688676161757632052751645407416464963702218992651,6302295194520634125163027001627661959056174686097351552012,93912497991788045997208376049176547675891530378254,24339961197672090489566136931363856,422939871587367286426692264428334593466721121816220334762034113553,422939871660986939880270941210078420208771849844376743650690247703,272037975254912675455839257,769323143862382080734252051813080854758903607125093411,3644650234838872595242509937701,3464723424026147017406389137009501147604387111722079743710954356386856,28383014289623200727411686805359013135459617465230035257879740180457761834,2327229241405270512687101346383557938432732439640604357526613279303487310210706478,10304662541230402149902887970319407,272037975092747905303882802,109983440222614745822390717655264874065014176001078,284080851924580913893284725451067453242257944208950786336899601985394377370679,15879459185294083261562702769874759899877092409,232513653060583381705980698444352602766994705752968047359319230862211173461051,1383075040393384319619364670592469574265920,769323143862382080734251804229909882525720775964929133,769323143862382080734251814133430196808762975157923263,51628868207942083354046505704020023721478790253070256564514240,297423793991242603572080065,35273525723131891068354,769324972166861586568622667867044138999384844153564611,422944090093972612314713291262739381365849856092173111000711998916,20041249238009428816297507058789829,1344945469503678433884978213725872716164550,10973240783144736665870225714674087766984666568,93911516584763439212223121532206213151383084248523,2545511821136540349701912440269,6302295194520634059827482594545894198650905963236152487374,422944090093972612314713291262739381435174498292154406395062955472,20609226007372703080261983323762129,321258459658803450081233640039439797595606,28383405269740775136579729077530586570379280905363492714055078673835797996,51629113407228621673109353843697521139459538864239701824318957,17243091187541192503666914229705170789759693604585928635157890833934078197656745029102,1161238334004016297079759798825494683326535024872400149526351191379038822453729006397070028287]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2719136156506674797466718055886491624819225863640829111772282373119030040183052313838050886288412918433116004387516515936305000278182886007333315662975916016942484667117962491122868870162277430585808431994112920258235892837688038568825902505744374394820164982410595912201177477765401099160581667834619251943445201999819754244695740647042372790751913319596398920704944374303533321358776491202904693593419973812544966338518747692703775771005159480581805470378705477987918754191183863164652231487593736314682986292336828562062758419304109374420973962336815643596684527244336826460527321238219717433906853679155739277710710638850327216220441695306003255055986546089686329022495137355810520732366190129057445081664048804664896581347231690271586139269820454141327678980870847239416819739924408807110347047315909297139510809491730273074715304794449072257869300322561096948782630699852758577711483836841755185224801288454822800951676120868299985306663614331254322688682685712004940075412508670680485790161433854992416884083000628846800187796381667431804126648781189561278380708714077377372750669163746361875843352413669052820708858113051902214014739081270601973549977886785417688568667430050888105551130092601142654393788813289947076794761959007702856303863546662372584848376219701426802667812297285471693704037090992601995660977114607903027138486339137953626428987964496775431303470649999898816156316892270465522975316601896447183761086859374679935047647090253208840723841939185545428410330842397414154108584725559583977244924442981566539583897341082550964279631289126648760119147189111814896970258904998866834892953511022185538505756687357088689627875316515290472596666109309575510868123897877278911062190553761224810570158807983080234895468066892697864005683504073484496887464196310567441682702223910077398064530214838473822479743043083329129898362016243853398862946760267845333126853223516495774528978430526266569136648974773654960843200340702812721489858489167899602172040219768886569799382485671443314017768551803853917087189043579198530455754755569763508769643337556104754696516543164372256481461689590633790274557740677076641108099390604982398555097515517587944691243616457344011645776910234041466461004717935885613013048494202907777978212471278731282669211511765363451200690941745454453784440987999460972737775356563446560204667167026389422324427700179350064860810879016826862942402149940696543523626788973031277886812812784931184371219768860740296502930539735501863155227187747778753037127843239523209155861389282866743811481212876951801014171277963843180118858276541199914848998583226477847810553853313134535763698673397103635452608738417092045243741400412807895435333966722372404822324422382134207781523208473139919860945966442213437648310175632526015930427134095533232997171629387573247972747710803004969842645120852582928580993281877851736838885970569822152882040540259369992483210214968285831887772563366109242022355390488853483484440180908259507457876680618515847206147336544063811094415323957892)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [167496845590928366066910446216868703879,51628500409012275540725945548805794108581288833556369133448843,6302295201828588337618523071164745546025866788305907396238,769323143862382078740085232563239500225628623021551247,2109704938332592719011907382928,232513653060583381705980698444352647412059857568193783827530429647606921473693,6302295202559339156271346377479262620640983296635244555936,249915310134600848526677863939746573988,51628500409012275496124455151744547825509852288259646121488180,28383014289621994837146865319222869450246917371773741454054484693513023285,28383014289622196366608108144999018188918871021502249738512795802094972749,275661653156300639505395656,6302382012835422254283374959575074610496267542116007587792,769333010425839670652227591423358023811772022561091538,24340129601038615233457583826251732,422942081519592793664644025465774552157082680186406635161702019030,51628917247799391151698399812102726957215563783847001351172055,422939871268608216118884450274891242497091763959668556050367688667,310727586555814253532688348,377257298732733789898189487484469371754205296545776612227918359723427131994086,3109858921414632362676747087847,769333010425736218164515406208042744397215602112933864,6302295194520634125158373973445962087875485816575269187561,93912810202216172316383294881350153892098129440749,2476175087612057426159769202670,51628524940925244203865185179734190025667003372686350363308016,1350395305665283495510594019418558080528372,3464731657976906500785456802517446741492366371166743681829498745434103,232516635046393968419563226664828840023406067827876261319012477536717151580155,25680462072491843956733,51628402233513034530328059230258195527734061683085395927412734,6302379014562984352908173865786321064658245326109184274431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 59555727535727030481289487674920180987831590270501035065082250127770178408125389950238775736754022787770738778268605386704513804650796452192180686000952663379642286573425595146837971699790217221282166639476573185205882445729126018221419974314095376808539743239764557262415879266822668344129439910890423207969406429929556344546085981095724377924481264009390928848112848941636885863970714611617718436987948461000576973000369201594839394688656741852695721350300849005937623686913205934522956708806469969841212058859077330415155728462027110629986549506956960363535684606605785514205326207750957040738295744770881131306489524727834940679316633787410873734946241443745291735456820142622740594123349906918121858398961063870352730010732245853559343977820285897728739420806277686468660255052126139978282944842644212243874748615439502329504509269590137285015926953077648513004660125954290603396348107534520008255609970923413759549267459719682104953416355449799528971837207230700150373054972297253046469109749262944357816100629902012904523252449986550254880153834052426516594934044970091477269670617535489036716353569906178377338632963082295101743524351873963875669952039004158156073473132800725084279805037847824092309790117605267168854824045904008788832905178862301780391711603896581846042219222293052097678751729700174848813947743445081350309353798852409139801919029708999251892473758846091428037754081492170307317578445769989555130584535743120063653153625827255682900668943347063105154321049732674996658073534499419769477512802523521496409575092052887386597853658525327654019197098394813659291924169260533380050940514249779455356832350168157596406362618445949482937030730591372004927253114908704165757903696255530875324842697385537200600921435466451460232139695025596130885962269171089552527430439401350055738012045765436912846518372156084479962340084123884312494303417585957140866963686048878047806201772654395973577200219544462239175302835350999378803448320910216210758406808090144216872749191373316912889639024485781226346237721117079206924587733406652317194688038712042375993447414307428361165272413439164195887824073373366306965104219154703774975466821711187942888860371744776912567806221968978308634813354744593783433738260856489830701714657667925528758679004692842885659457285191432485612944867632886557442210317264903052784195899114618661157272239077288167662888461060222772500548907455846876582060052932512006864321614995384658698593295116219032145092061199844677750877396102127915615357798703139848474959802349446084956421267097908103678134992924336078418781550128600701465467985217074145219696842721202515686600086364551636544443209373028416795724459870172440378562528561400487985204922688701448488716420440367255704228696973602909472779012472678917190591252427304183072017661607244919087229380267822725415532904233107503416832361995092538618390009358856574193728648321964493111302175622083395574409035269125014299209547416302844756422818808556)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51628402254468776381699761996203107763987637416380302506766352,310727586555814252727939090,310727143257467144896131091,93911516584763437346122609050665153402766571778171,422940675350697412937895293888277347003772423472601372579610407036,769323143862403874758499400173858652099712724109799550,51628402293386372865202849317261113297633279701254346687033472,2228535091959916952034807558278,20852545597973879701525685090267271,6302307178834506286147340002760930946724322229874339524744,93912497991783392887659313381294336815037045715084,11463808176851005535393593638605769373499437197,93911516584768756448724807600569637475005177966734,6302337113678067969076653036465825255202711321386052661391,6302352076165607950979239518521602905004649921805773353106,259947536287028077535211667,93911516584763437345894791806511371023648375550101,769323143862382078738056991602879646548119460345458838,93911516584763437345954222607772817822895561945239,769323143862382078737570134478941151425736289035268248,76737593908561306291117712737266580039416347351006528423768217,628634369298934221136836302743687904842253738120796234149432570010,63078620532359888949011032958037847114245989956973665668673691,628634369298934221136836302743687904842247689654829452262005715101,769323143862382078738056991602874333183238299966156958,272320717861415987795578282320345955262180702414310792146920514378053136068768,28383014289621994837155846978070391529792463082054905252384085650342588577,51628402233513033638075006780255327757828818296253318018937094,769323143862382094691145769870209977473894752988868874,30506011840789780536686222638887185,10884048715315380511765446646790961817621049631,467374922681456029005649284732132833586663540040945139733659562274,42186938395007951991217872831088978464503341847543969506539398111052607782,28485069869609223139624,2228525421439308221874971652393,51628402233515592515081543377838690393490559454122558728089938,422939871293128144407318650295136547890671584383182817970085081486,51628402254468776381694316148617599158556152640586812573004186,51628402233515592470436496837243517838686018734247528279486932,769323143862420208311137871253450371554834742367924693,769323143862382087380392040641180533560981107719975419,769323143862425652827953604056825841629158019416633855]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10347491990152598723921701512030033413337848343510353767494575057962316454586418767228623846675248154372668955321426984474131092217749649330897526768417782205472351971755589256916297754074078451725717253023161493100124031599287206647626326460233835487995986773833210579538300089445466946504719920640100485394544401588837664175854159062542372889469850959844114288082817035156752772628225215805254622253998205890632439474371677307100963208896375495119836783977679836664277565678835268764086523035932032057366531624646212470575786347211722872242743341767386711025851165119653242243536433126783780606170681509745667331070217325027388852369074945124822022157956144608330663554977646659253557319336060693537507140588144127731661896987416364726943420658271117656020595394761579404684107377827839011203174516572708090005327943299227587418453171381792017666554425687950905440961434169020179983789708388539212133250002202400789714291275981583926457462027609466082047235921090700387628341419924755478226698785459096472063551942132827888098567894124898748235608883661906796140858675595539465251950540852207775052497381598658073473141794285463746174529296775068389989995434100786661707098568656537194500824132238433442220821140785157619979619233938980272864008249968347434083124012553649403238150014288753545345936657124147777400723032049768340745290815494844896372036452964105084580594539868615330007957944942414752831307084113861560371477484849966682617928308228749715536844009066522725904653736240275872403702981082569047646684146557673704032045553893799089955673499001229408898060227611793000580456752293514265079015395054414342057119217870217262624200693181611302546608718051268433445209787530060105063124689679953834474330363410646004363532353619266825128118021223108905965161932665730449146653525768644413430093966141633089550724669917931656125937912267606552040035412797867268311802045930625121138690611035739552743354368995101201613051310103758685497518221901486861762626790626279578279470328115436998728850676953752336250634724444279086058214157932885248001177717029912846669260682709525848072064839900597960681904476701505825560983581412827547958469285812866362274001667848038730172056524676693985991849038432381742701225366636148755767668682502646438889695956662072309926153713337827727050202315459461572763573975863279952783831992721447432008772882413863120084868917560845602906149810315179172270383485761225783828620175914109379485539810947403488186443109743685702860926446558767295337409269003742649842493430510060474620971500195310920019402447466838428543388688636311863304105175390769986139911343705715618000281231800505286228378480503002016024756749089141502629459606372131886855483511301705329242713992561388439103557613425167491324834790796177398781362091217733293507875253993505118162490885399668968170847751919182871394709464653066422037843480187271934456828011911833665362586740363216630221110664032211784055212161585384994361041536550315641722117586711245931084952606834195374398167697902406999590435182172932897548515166870387887006492426570)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1399390646588257511643987771965732738741026]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 291 s17 12800 (Replay.Compact.unpack 291 12800 15770635746320697695586327082695422588072904398058215925084845028527358664792902446223315652231356680569632537478025289645065911196941808201816411513163895824360140154797212838688446538887162114939372539014125067746198307946092857109421233552033476226308309028624801644485222254501548742160350106235454032821570727863219864668437324096080633207106101414734667822218858791226951955556827400010401814978044795353923518425510018416353423533025531614750103499423556803214694070612873319994534180870243126211248913412668652685538422939168778229755348144964943845599716854785948788731413168739837170206394231539842343907975986767976457625088834792370608020882037526172709799660600243697361749649282558893082026963200588905211522973385828955325431522238692823543372495144227560848623445957674672901777006851574400575632585659102036520706149905361820262310990578568754731089287145279183415577206345445321048931612453655577378408226193933538455203409518526465774517253815776360613707137934817443487104045289904728971226843084926637579769338220607573015844954054617010452764332083528693102019488157146250250087855419868313078919664731577977071530883621427136980727028139711611419244799869346761250750736301971785411408045456470297175321077165445805713467339278067279906269758007415331913441069840028914451898547712955967307871499734010280306624193956165645717471985314801987140648980484455269286925806282524537046202406723783345452971622335796820130283121494514341663196132971053907818892879407696377550947630996599272245441708417679279416042035930493994001868372308316045488912531919486330553986328019162976721094485)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194009713041901478371453526574160969433116387143317035417600 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13090
  rw [show get s18 13090 = 231584178528552284194009713041901478371453526574160969433116387143317035417600 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have bit8 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194009713041901478371453526574160969433116387143317035417600 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=113 ∨ i=121 ∨ i=156 ∨ i=183 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194009713041901478371453526574160969433116387143317035417600 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194009713041901478371453526574160969433116387143317035417600 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194009713041901478371453526574160969433116387143317035417600 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=113 ∨ i.val=121 ∨ i.val=156 ∨ i.val=183 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
