import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 13745036271621)) (.fork (leaf 40133852209157) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 112710479093893))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 117108525670547))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108525670533) (leaf 7822230218758660702340)))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462601))) (.fork (.fork (leaf 119309428007061) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407194820755)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736230924)) (.fork (leaf 103914386186381) (leaf 121508719730837))))) (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 122608365592719))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528744465) (leaf 106113677910173)))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893785) (leaf 123705863938201))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23642117529603)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019452690563)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 30239724199971) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204361715875))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 1433647))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026184060967) (.fork (leaf 61026049810471) (leaf 61026049777679))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695672337))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 132503030849681))) (.fork (.fork (leaf 132504104607889) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 9150418326558640242840)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))) (.fork (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 68723570860077) (leaf 68723570810925)) (.fork (leaf 139101174472861) (leaf 1564735))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551768223) (leaf 9371806279240076607646))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 106115691421881)) (.fork (leaf 106115691421873) (leaf 106115691389105))) (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 42336097181701) (leaf 55531042054213))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 55531042021381) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 4899528711))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132506252353681))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769369))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909905995) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))))) (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 56631493189671) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 1925227))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084363) (.fork (leaf 61030076801099) (leaf 61030076604459))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 138004750229707)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 139104396091597) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 62129856946225) (leaf 70926084202601))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202577)) (.fork (leaf 70926084202545) (leaf 111225898279995991999184944))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107185)) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 132506789224625)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))))) (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863)))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775325369) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 116061638510494949099438144))))) (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3457285)) (.fork (leaf 3482023) (leaf 3490053))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3326221) (leaf 3211535)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3457297) (leaf 3178773))) (.fork (.fork (leaf 3277077) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385))))) (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3490077)) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (.fork (leaf 3260711) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3440943))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3424585))) (.fork (.fork (leaf 3457353) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3342673))) (.fork (.fork (leaf 3195219) (leaf 3277139)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3359067))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3195235)) (.fork (leaf 3342691) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3309929))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3391859)))) (.fork (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3178881) (leaf 67))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 195) (.fork (leaf 1138823) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12214919222) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (leaf 12214951990))))) (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 16912572540)) (.fork (leaf 92368640737296) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 100065759117336) (leaf 102264782405656))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92369580261406) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 100067235512366) (leaf 102266258800686)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266795671606) (leaf 116560447045686))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 27] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 41, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 1 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 3 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩⟩,⟨⟨(m.bitC 35 3 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 5 (by decide))⟩⟩,⟨⟨(m.bitC 40 1 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 48 1 (by decide))⟩,⟨(m.bitC 48 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 63 0 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,151736094461966,81369497767951,310099059052560,327691245096977,327692318838802,362878838411283,433247582588948,433251877556245,50583172648984,59379265671193,59379802542106,332092513292315,340889143185436,85771840229405,94568470122526,367281180872735,376077810765856,27651248161,19596021794,27651706915,23354118180,27649085477,57720213543,62015639592,57718050857,62013018154,230919187501100,230921334984749,230917037920302,459649822396463,477244156055602,512428528144435,512430675628084,477242006474805,512426378563638,28725579831,398961164933269543421546553,58794086458,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,204529834561601,169343313154114,239718501879875,204529832726596,459650896138309,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,450852653797451,521227842523212,486039173369933,21745864783,25503961169,29798928467,21206896725,408630210234900743977504854,208931102888023,195736424386648,208930563919961,490440443531354,477245765029979,490439904563292,208932176760925,204533591281758,208931639627871,208931637792864,200133397287009,490441517404258,490440978436195,427975384820241810414702692,244119770468453,230925091967078,244119233466471,226525971714152,244119231500393,525629111111786,512434432610411,543222907768940,244120844341358,244120307208303,244120305373296,525630184984689,552018464051314,521231599505523,552019000922228,525629646016629,31947657334,33021399159,31410196600,31409672313,31408623738,33021464699,31947067516,31946543229,31945494654,33020809343,33020285056,33019236481,26576785539,22281818244,3664450022650534889795930886277,66311590022,67385331847,65774129288,65773605001,67385397386,66311000203,66310475916,67384742029,67384217742,67383169167,60941766800,274910391472273,266113224183954,266113223659667,266113222611092,274909317206165,274909316681878,274909315633303,257312835670168,257312834621593,257308539654298,556419732115611,547622564827292,547622564303005,556418657849502,556418657325215,538822176313504,279308438048929,266113761120418,266113760596131,266113759547556,279307900653733,279307900129446,279307899080871,261711418069160,261707123101865,560817778692266,547623101763755,547623101239468,560817241297069,560817240772782,279309511921839,274910928015536,274910927491249,274910926442674,279308974526643,279308974002356,279308972953781,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,560818315169979,560818314645692,379611858025047785011482814,3723878398533908715133967536320,290175846595386507745562818,33946116849130403926213,295012731564574974149791943,309522645737434884140306632,3367337155829698736959615799497,311907879299243541086212299,23909610725211147210956,2416152782,4026765520,6174249169,10469216466,36780085460,38390698198,40538181848,44833149146,3490025692,4026896606,7248122080,37853958370,38390829284,41612054758,45907022056,120960507810025,129756600832234,116561923903723,116561923379436,129757137703149,120959970414830,129756063437039,129756062912752,391706724463775439332184305,31289353326164871090418,33650536567599693697267,394124871286943072905269492,33945864629959086248181,191337842970870,200133935993079,186939257491704,472847183614201,481643276636410,226526510551291,235322603573500,222127925072125,508035851194622,516831944216831,503637265715456,508035312226561,101210296579,110874169604,37635807919851809476870,111947714823,110337102088,111947911433,102821105930,110876397835,3060334074553449714211733901580,114094936333,29856974723800339790458176694391054,473913975381508598435877135,494455678061052546466844945,2525699944067294602927847411987,24339961177120204072243441976840469,2367220645020199975997378334998,4100197654363700845708936089879,2060145022143449308805405741336,113021456666,82956423451,2981099858849717077200128315676,301056917940763964056211745,24989077512599129068293972283920674,696978715322273208257674721511243397075237,5709682305685905030576451060872606052309700902,291385511383846930658562344,36750364204313750999338,20771653705709708026163038458679595,461828554846805749273661741,85080409585223917500413821525277937966,278084965896596592349352240,3268312835528038054057002471730,126291426936989628764777006963582243125,3050355591687630447788254073144,102823137594,84567363900,116242747710,102286266687,113023684928,102284235073,110874038594,309521760167592166357209411,1709784646780773366659653855012440492937541,113021522246,83086161844304760700203810415336296777,478750269027835068952154442,484784271504135513069195598,3723878398533872666537954611535,3070237586602510439716137668944,233350578013686282263007569,37783490022612003590484,309522350427347337080607061,2535609512110016986025940717913,2198811231504886504404969623898,113022505307,2535609513438380717716632736092,37783417958417406103903,3783299521305122794240196153696,2535592580064073812629827588455,470287788290532664729211243,105505984876,20771653705709708188292620749050223,1938474340153056681989179226570437772317041,8600633083084023788327799076557171,470277161668759962972721524,67797605706495997883648211980384342392,84567036282,3119739471842978618173023195515,3070244840157428127491185906044,680645826161727554313344698854611398824320,1992894264339822927009259099388007521128836,2416744297419774144189433155977,309522645683402684265075082,20771653687573164220604610439745932,81753850605307540441347916236635574670,85080896402656397139494066357909393810,105505788307,3723877189608053071708579172757,309521760077484981921517975,309521760077451992008266136,170161387157184808187556202357419348381,102823268766,461828407236833154376339871,111948763552,301056475002715806500065698,4120019211105230444883934450083,309522645611327497235796389,309522645665370692764242342,3050424501049752422387882791337,37783526058004213338539,102286004653,1393962083591499482674106430390532521005491,111950074292,102284038581,3773381483992414502928971338166,3783299521305122734857978089912,3723877189608053071707773866427,25475964356764217491936660864537021,25151445801896717317554086385226174,3525797111177821447951515521471,4169529558678970041954773569985,83493556674,9817300338970708342938067867996613,114095002054,102820975048,3080149578991026791500423827913,299846219936483630902153675,3723878399419406515654096589260,10385831768338971542009828030419406,1881880445346907620353327534543,32616672055589132177875,34536232493505190302165,297430878405763610013012438,3050428136091370625695795515863,3773381483992360453135567819224,2535609513438380695726400180697,10304078169458791172989369094705626,25151356650877568910254172615152091,3763492480381408740881655828956,302266581756288516842918365,3050406367162458202950262493663,309522645611314291016176096,309522645593277903078920675,555392668548685884668290331002590109766117,33650104160455031427559,3525793483219698919142050632168,2476152119350389026202514788841,101212262890,25151356598886822673028004585443819,3070237586602492414317411733997,3723878398533908730519077163503,30830530399284500837764638853992944,25151356598886822673028006196384241,4159629665732441675994727584242,24989077542822864908519858592584179,70456386216624323759461067773664432631,372358007887384040822149625,115170382330,461828554846790351815905788,342131024789609270453867007]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 43506145785506478366226168848689825306950346113272423274747923571648204101929613747067903379964282620902533031778530558753054129798542356800952747033519475221019504430745364332977443984011362492819369001906446807547271139709361393995033685311864893252084948549862202747751465789999166982154041082634456238243228688812890592339338209782478991897596692511343064956231998391884706424161381343960252438549580557145061592355455781448807077216356005152442192205169295910746870498557332251864541822063241211941662617763466804900394385959633169947769373730358148654192941706297719397093649077054674989537064497617483500377348139649436861403030611845226243332129598457792283195484338122511110949325490230262246864196296551585640267020900084520136539148350916853325255592340112244946385608559206616689303660512246665295319812602327971004026456442464953479920660898664838536282021359404914707637109352171884073495298368430747576900613578961932431601124511069718162936998916913561038630790409961986309997495159797106473907025060915579897315824773491345295575922410344394527148777283172398967014509652009542904641458160806826927641637692925473299267158518900995030015961825124767719645382805149155162052636935970644989479671295053689723722567857114039233852317181986185240853806985134033481073905023506499764051054520946665847789269655250828027985109047879815272411486931572465824206282068583778687453061834984473465853823017259911329443405318209219210553747292594992046374874691712166957057063728395577640413807341376079851049361855158117696550767813742471851485672895053515261793414586098066066035296331661967797024107064469564161898041525867714858339129228990081838765885126414776743129570078346792965551881363397407665307576245885023137322726237115584823341714484783616328081684499459332535616466159244102356516737522328323758611267397305673491529743468225787012483604959306126734823528510522459193064113419051384066690245420696892541372331171460464231651032480505612239206483364427064739625035539900365428574849616370271926552213377695789194356529255364591760575142864186495071936366713504003974090755674597888358240706028550810331418593209395120397520931797496430550044146485088156828939504911514937588121528281034968727343493186351602746303363347716132380350556079257685500945588632391414705456116935540910696287574261950955841488152328925222181718379102863195463011945167427781916532392353685739598874844381026947721327587042336055712582518513971834857848045967099929446139469285841755913949083807871500250937196960807651537609849172461945696158220243084875026266420790091610996314114666455092654237145235417704947374647119006769571218229598944433428113683048093082913963401317280246702104850957865482417560915515668037013274432700123012513778013336825619094830595707424135122761838231362488025737153548385315777240377128759816352398392848149499175907427511527721967177198814878922395929803768834039978740765802594310593151294122740796395095621042408518852153512914605643452464258432901849551167849681662311332244640178743110623056778709430139562315188723850478298733878419449805894856764725878192070189938089941321013952439290676195897378992008565265490720698884313694111558717807295738183127361961852633851707636724733361827380785554222818145802496543335455398206503402225180527438431856707539570334845054626362831714052254781272716533340741240524963477046601626516932140095486306510639402279565971563887667970946103930211356728025620301337895598483954478789388184764548847849737361831692835811894958899363540843675947543838056637585073445308781646860170057859538683501180559273326047290562713155926249470938783356843636431989965427179515699246618067709423199438571056698943802741277221917432963750500032301875566923234980330689439686321987757434060780000758353056303670324974332488718788436917993720912206343576997679997269743029282983602130618651236685789464325338266610847993947483405245206491970464461663983851472463517342136028020306171613257715026637868873440817388296229631059624945246254879562401231429363788781901658395209875380966016237879828363459724831440875449002741507938908702714951402653373371058794436510335145505584863603323183279727262671951658987675767813909229119707717159628640859730368426206985218461999172969827296923062148326960658213413648075404120711370836146920169717280026397249770447866784880331971362818)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [59818018515166774244110451217749119488,30992789678531565930422283925426689,4129908215306549972306515071494,479948568225676996370371080,479958604479581744309408266,70457359891139638563532955323616924174,115168023055,696982703006230821012279327862065770959377,116242682390,85080734143412216007620653001469497880,3080135061992547499192057729561,3773381483992360453135567295002,25475914766627096899847914417197595,1938453072505124126963317885607733932200477,1257893376615039338133994246692,24502240263406274219370601326875173,3783299521304960605267365433895,114097164840,115168154153,2535602259293131190784249074219,3723877189608053071699988222508,2535573237251032055952574288429,116242879024,3763492480676610742045980365366,3080101211478870072072065389111,22068380834827200363113491885986360,3783299521305122776637540635197,3783299521305122741453168022078,3119763659953011050723554497087,115169989184,3773381488715303467134850044482,680641837828544599656069614922436250604101,696981374102783336583550534367036677165638,85080734083956028483959120700346536522,77103986340849304360926141043612717645,2535607095586705459660727423566,22717170333585490824875045145940560,111947453009,374776154674522877107835475,3723878398533818651929728488025,114094019162,109799772763,24339961177119318538449306784010845,4549820300882864046527025410208304708802712158,461828554846790343225610847,25151356598887265412911167240442464,309522645737434884140307042,3070273863969513885511768937061,2505862675569808703868814103142,309522350535497500080345703,163514598081719703039442570109407990378,307104349844871064906371692,34831632655246777520750,3050424501049698372594478256753,374784861591768861665694324,3624823851101936661010415194741,680645824944624516937202231289189549871742,10385851611652834860714722671235717,489630011036498777707057800,5149859945552664878946520334322370382028654624297144653827790552109711,9612955464063916838501131592525276676139279777032563298969,3723878399124258614864468775580,3783299521305122770042350178973,454574999821002989960434336,37192743583977506771619,696981374102783361978372380764608531010213,2228553227175809090343743525542,114096771760,4576057476125528754,127895220419994674564521869248765150071068923040435,85080409535713575534448343484636205748,26861378024972473799350,83086161844304760257265753474571834041,4540129834176254651,32321614270791040504509,3763492480381300700669818606271,256314707179050564649095872,4090308651047825020622488965825,3793203037191682791817545257668,270826244341085788651360965,3763492480676610709047746138822,436437274973455094019986119,459410703171527897864082121,680637185043761743939122031412482794525386,33060384698677232177868,3773396000105323967916474634957,1911609144309572045044376441550,374785156793719442012574416,2466254643221563339705142219473,2515763782460643896209788113619,2377097571032919162774279688916,2377133843235266624495679705813,301058983453581488350827222,308312538371269263399064279,278084522940468074709783256,2218658173032152630233998299865,2387030109256473972392024347354,2466258271770738309985568297691,2515764992124405432539136922332,170161387157173928150219454293667484381,2278072040624234737382498505439,170161387008599358048277781373330395872,11419337388781563633290292646589328093164606177,170161387157173929478096797224603488994,2466254643222374020623417742052,3763492480381408751883483222758,32174472690159508329191,33945288098829449794280,26861594246142497985257,34535655966783267246826,27451890065298370401003,34535655962384952005356,29517817271173190390509,31584104809011551474414,29517817253581004346095,30108185121534821667568,31584104822205691007729,309522645737445879256584946,33945288085635041661683,36159672105764133966582,340930363327552033328272119,442485446296811935570006776,442483380261475680100225785,336094069753274360757031674,319167042423477278177628923,319167042423459685991584508,324003335781555780356018941,355439244338615427194229502,423138205676134613663027967,406213243949297436000260865,372364058473490014717514498,454574999821002981101966083,379621450313938522672108292,374785746963422407639732997,2971186666981249111185874326278,1198400920284492276967687262983,3070244848864345375677988147976,1267801729533547841065361478409,1257819624170995367112986006282,3763491271455336935668464653067,3723878398533908715125376586508,3763492480381408787059264885517,3109856503562975099229216084750,9979718091468205620281728056234767,236630168396478300677392952305434891024,67796956609947007405797159546214552337,696981374102595161235098419262847787504402,493256788495342665231176467,493257378863210619048629012,483583611051007752809288469,493257379079431785848836886,4278468282136083506145896502039,4090296556919147956344774660889,4090301392622498481251604566811,4209078345839049337029869605661,4209121874843481996410426233631,4248692427096181505826641580833,4129915477421837873158001595171,113023030052,4169507793586349827613654258470,105503953703,475112864947218479671546665,475123491568991181428036395,475121130313705348586345261,475123491785212348228244271,106578547504,107652289329,107654648626,484794307758040261008233268,484794898125908214825685814,108727866167,489619974782594029768020793,109799379770,109799248699,109798921020,282920816586794549789332285,282920816586794547641848638,282920816586794543883752255,282920816586794551936815936,282920816586794546031235905,282920816586794546568106818,282920816586801150348759875,282920816586794544420623172,2317687329479129066854140875589,2317687329479345239639475884870,2495970040015913428738102268743,30255578934535570723656,34682797512225863111497,4863988760683451212,25680894517037350785871,24795270626727871910738,25680894486251025208149,423138205676125801732084566,1267804147680352996499180032856,295012731564541987458782041,494465713594297782285439835,295012731564574964215747420,1723415658132555312354313900896,24795342688717003559781,3723878398533530386369204687718,3070237586602510439716138193767,2060145022143449308805405610856,3819512132756706156,2416735833167861145145346495341,2525695107773648276458404778862,2416739461273719756116578145135,4576066273292424049,30831778316589461103425851427263348,85080734133505068915752721102109676407,37192960029468036305785,249913038346299138246847887147439756156,3070293205454462146271476519805,167502525477800362327216208234809529216,155537688445777277236064237862169875330,295011698492852656843920260,3070244848421623515705372251014,287752387290192760381084551,63810651965122397204138449283530167179,308309292086678227889591180,1361287664964085383856515655645141333709710,268409573888093128766493583,411048357058066173695497105,208709403989753979929430320979849417618,2535573240645593299669373326228,2535534551182082530044854178709,85080409565402373451361176314947867557,77103986340849304360926145442464535462,1257869190129599562512445379496,167497819305010603394005205443912569770,279811905220486822755186768686405522348,253227345304788505297110627480798630829,2387036148572477422148150039470,83084944444126711705341313534976758704,443691420259010822885675953,277153449228916991009379161167478526899,2416730996874286876257057117108,291384330143556117121471415,2535534551182082510253644616632,304682365432396758633714617,10385851615280202687426567234556860,24989077562165678022353925388538816,10385831797359241744817104956593090,680636517184281176642360187802761217315780,299849025048558531348534214,2218658173474874488003027538887,3921925832277013384419533460425,339717010757789053105083339,275659880251032605258060748,37783490024808610927566,309522350535433726526886863,9898816217095866442381053704082386,95841588179,3060328028448395935792596390868,2387020434897609319245845631957,3109858921414632362678089487319,3050424501049698372588841571289,20690543862242339103217288863814629,22392978635996709780170508754621415,309522645611320897482626025,291384773153545293903959019,4107742508908418028,18662045389796671148174191923303405,2535609513438380746313332134894,85080734133499023252970383310096602096,2535609509748491449034037269489,37045314008291889779699,2347405144715234018562703365108,295012731672674566862410741,309522645467177112707240950,144902403650779691568502618205111718903,36455018197933184127993,11419293828651806578139780986464524385821922300,32764840562511371801598,24989077512599129068293971209982975]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 481219395954711545457780820106169665001484471010613787167716246752949826753782243591294090434451621274908811748288147401721866420612864054060384441499646017095719997345946452869828915351611430295601280598909543155844107410015082161672456166067207707044962013791937298426397549229444604401387567764856948899737923755042665508692946595333741626558363587564207106332452700415444526852062995282616714574685879244241980201152870634640848056623248150968106248225546525233057059691359576619468761934657421957100227989530252029443693469530559622119557139546204138494561342896339286946700173271836546589226805636760926865822781225876911040079740483698266384465521241857225224003959545052264417074962145671536836126891132115009750305920064295373265855314767099936955135369022889051583082823385380901506441243240710327003433758876495593701809937362737891794334428158459520968891712675466207470479648205793853808797387321800442824671088202686241854587875123389067277607656345931040172747229034804700353989555381294896797016793901717129998439828386073128236818797589148203099420915108966451843156469211473245898185682828014513184298302265258428840261565388135723349761292359216437216814521787102499815429853492177492402088150913019768358935892408325224104686660567618812265752047276750978957624893306847948946101575695105839509680311935521796214661213831709139545601675249830658656184785181870627586058255188511364416009577776741711961819422826419519162343106550102608101171971637465994848420673325167538222966141297194002333570141431669834044229047729965181258184008194819459500447674966390160331353144444945939032790964877895969568959502711049947295007232283622987924401757921977961602328141881548960076384588203982556422244572645865078855944501213699528487542974944598602835305741158493731160330170303543702447730012782230255304400427254800444777610389040545231384109349322163340550361588324708426600104794421549352562469204840578757640798222359791797604955686738318532057587282778318131566962032811646894238402570434115355310323848564378968120204373021051660267057598490296174246778807981321184164738352528581619605580119051707248468471159406018485195609990678959702416601565419108710139966180673081408803732052295651663920709622908978191406164079224449599096836650349263595127001578338846095968374235064645010574701768422447658991507689280155550581167678042291104245536335615433606172680928930489549461761549710845510190114120425782701848408218491618893191347475112422753231563335401884514182466501165132075739079577316530204952709712877630050863033816140017821546292826223530655864154448592031878563663673935924242835698916603095147773921823787034937935341624848538470384168196947061860953361141775818259684829745524190681221387888609179578117614801375701137136242759392217931972250742030198434625599916880191407976963612491212525614300205795007561687584714515873707165449634846153377595207852548743671166005619806172406007783429277905934159254214030015419956599723006289090757319367472269955498737738176400178588885679544524466766010271395017002000336122425300033363440116925618599467008801942975550170198113589295450203086706156526963470635218592740945052573178247246059035116801842041796727738333084633572081350666570312373299946059711109886847883795744783703936506623387872667931688335723353425688568017170686760951670401800372845692813506237937699292193420209240512720389780499563116482097281431237687380705788727526243781485778330052829484356741322803257251781667691825715743283513089135201753860549803028543015971297424361011158532205892065993325012155324250694362200793151498795389644180027686563425366517178140489043352788567634933897592132002505884308258489231825760713033927473967257848413371846239593989484123702659507042920110885104259244689527863156227059916609545223865134019149880998642856253015197744941352984965982820253208197724073497821520167064437622395470798083119255142072075833103357943017364453016128437616129459647268830351947392473216657153540273452987212434938457963253489876991215121)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535592586705766480249178592256,309518217906306051203830788,309522645467170511610942469,309522645467163914541175814,309522645683378491520422920,3109856503562993133419739550729,3783299521305176813237878625290,67797605706495997293460516603259196437,37192905966481298560023,58490900147502390790198005455315538971,2535592586705766442870347633695,309518217906306064357266465,1393965405119936693077053500644861850948644,2357324384901914691888170341414,3050424501049752422387882267687,10437973914334190325992995539699099234257343535,19311171596153290128352630305920050,279812392097367020205815428716748772412,35421784130496021435455,29856964820279730287453196325000257,301058541308287839143498819,2515764992124459475734665368644,11329998275099413043622835685104440811803907143,1393962083753946968706122509052152420504654,2535602259293131190786664993874,2535573237251068093545686471763,2535573237251032038360120005716,170161387157184803759653009348942369879,85080734143402544010713867017989526620,461828407020607583086941277,3050424501049698372593137063008,3050424501049698372587767829603,18243686561005654557808087485114705637470835816,85080734083981415483268999769270228074,309521760167550372834743404,3119751561396466806824578520174,555407955725550533873889756378362844353648,30992779768966032109407788947412082,85080571794990405781694210867874370679,1393956101173092447338212323479291717489788,2466267943767591037377671599230,1393949454384046702456116168666933955400831,261155133526676654541411457,3783414369257986177419018441865,3783433726238289540885537297546,2535609513438380730910772794523,696982703330798934589699265315005591983260,32617663014660034663581,170161387176977338606549291504319599778,24339485792427016597706669793252516,309520579431856254428026022,2227012519653604516969650643044061765899431,299849025120701881922098344,3466348180898894686956422927531,85080896432393560500852723380489983150,309522645683402684265075887,3050435381382074904257051628720,3050435381382074908655903446193,10385851615279612319558610195354806,369472147035321,229723357652873638582654143,2515764992124333273786539578560,3070233959825051595825124316353,1663987281658921707677504771267,44214974365898902536844484252674918008472383722693,2535609513438380704522493203654,74445287386268799915788224592718533831,2416735833167915194939288622281,44214974365894249751705042562472903095274088568012,305895130138592277502956749,2535609513438380717724418381006,309520579395827449620632783,3050406367162404153156858975440,3050387024349290319090063021265,411063852395152285389952211,23041728506159402168703226862933205,7601558050696443016214319091137970288889610540590601213147,10304612959555172107361790160671964,3819512132757787869,2535592584787088910602568504544,155537363828188413600471696454991484130,2466271568626570575564973413605,302264220284781517201020134,20203587744205210467511671060600042,2535573241236087292592080786667,29856974740725743968868964479964397,2248773312146818621128288048869790425093367,30992779768966032055331598674662648,4413800345921787133,3351078359224915199,3070237586602492420919582201088,269618647533881749098730753,374785747035484401603122434,74445774203715786664649797383481398537,3723878398533872664338930373903,459410703171492704633394449,2505882025615091074130676815123,3070196483124643542324197758229,3060342537476944929570284115222,10385792160306032874741118528525597,27585225986602111447124855753577759,34387757689040325973280,37783417923231691838754,34388009943404070901027,33832128924828120125821589575046436,13630789516704225927292148277974311,2535602256193681843239114413353,2535573241531037015198573434154,4090301392622498481252409873721,3109856503120181183866148918586,253908023169185270478725872963636598076,233348511491954676949620030,3723878398533818590357076350274,251485055405562098671293764,85080734083975374691255843334925358410,247857539806734889492550988,37192960029470452225358,35422018535405181605200,2307798318193863359834839323991,51652612997558112589144,35421856179289668883801,37635411574486292731226,309522645467177113512547675,1663987280330666062377869645148,19960278086147424687330798748308829,442483380261466868974720350,276876482798848542256010591,459410555597586292834473312,272040630973543352835118433,272040041236183747312162146,309522645521233511772427619,459410703171527889005483366,308311652801468337530279272,20771653702080126085675614175761773,251485055405562098671162734,411053227052551430178739569,1393962083591499466954381300473822895674738,1267801730861713414372449490291,1238086335987229865071686882676,170161792736032894879019378615631746421,2525696320241621097392370750838,170161873895369779399574727617863226743,3050430545678742395942117086584,1109328479248702872074074789241,155537931874327154052174940522367161722,165508034338067274143306388834926990715,3050424504739029172934121657724,10385792154261403704605976006792573,10142403270453049909069244167624062,7789386226204146541703005213365631,10142205132339686487468421257008512,9087618921352024811390322480584065,25070296340730316931745904729920898,10142205168611741242949953351456131,85080896363065285472934564519535351172,277154422972770233947747054236986676613,70456386216586847059251190246918002054,59819560017913150879960194246011721097,83085512351595613066579389929799947658,15612209523925131172426983630989572082039035275,150908519295942633622635095421118501153317639132556,4961077789709088819756410569849516814822457746616255908024007530780045,696981374102595161235098419262841076454803,696982703573979861394791368157268372231572,2436534410725430145565474985365,2228535090779325331316591236503,4090308651047897095822405211544,309522350283243140362933657,372373504827760416759911835,2535602256193645803446979040668,2535607095586705494857716995485,2535609513881102575485661975966,18012899311112706976300097765578166,17083421740314368055436590083911391997027128770,1143454774121497694153476592961520997231281315300218317,374791651651070986844607986,6277775265867092141093303024980159653605168775979414066677,2228539926335264039821157897720,281713808976379604833342970,9724077810849355291300445584440702304708204029,81486522473141547356456083911152681972371373168127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 177255763943726236090570355059069414849742529270505981417390271876681431911462407992570503615106717750979993678068957299995307557745002376098029542888789242118745972095995713512448670108139861847867201206926602249409122632390689853279697722118393112372897769264442600001226540552583732038403307591059052092167985409204246810996948708677218350743714442160788694493808457423511380107521814131800114606390899449219807701115417471269385818718848826041412103988488864960173777871955410551283742579645422787676887515174459173264671167739179727270897586959141349844982416409232186999854730272352219650627346026765166879633034387439233240402831403880293393466592941947890953896747423099274203097514719973475198052030341938214361323393864246252504099494312708990075598950751396596829291054458985820897478201382002939058444385996044572750012943483505178590971225701866869365442803315797997862181971877494502096809752751285131632085040227378631693269470697491837601629327354575170636514041210686156892670007320352974925819571406432002412078944559219859622473676580661964376681118651222042852256776566813222480569130167833041367913722879529476450803645527762715687621756077599645819345048670063568796874908360444583541135171447937612081738032855833135923087797041942746896512286559208471442168214655975498796355505982661488945414813520575811208404017196509437086612364891350670422307668650382258149829189326927543182861749824255027146365370188107823813868554603659653955127172337935588056579379742249195843112837319000042594533551933679310339007756827262384132739543611169920459262374133773807567108133273796206694588926647797249336406033694377384451191131995160311051973253260280177473092504012406636606728718452972202014029729201825281403428325475358232764392125119181168539039871951264403122153504636680099762045106515035453517380750193369118518979916333314112410117466407127933746822959342892205925586660339394284242505909033550110977154408566559115883837139443452059551214559202692288392750847570680989351530676472247849136300628871302273227284140411494343362393852548741356301713956274641694480738900599869136195229929539680015219413299819516736426525242885337573703144602080173867674484152205292697958860882740239013457951701800985825078631903775867403371426081909745252427026651017294268668068712513422714394760577832063050908360423617791673690529411989724459529453486297525888969160349121510525488550511066325854175063529586038137432124462077035443977415358123818994715245557756001853522834065123641331878093720351839756482460153088791997181272352306857457471555518286629374225810614209354991315798080169882495028866146971993819576287822287260924189901554350901451255781206917807686186327327086814975894063793616799627144372007795472614435284845165469508233966666109545264914940302479010227449148315969510084495751413902240523307054892445228889844545244395598019576734196858993889021798274288527141670657304009963064546784258763877767393676884271132015408378829655626068891527731595094936339136658564580317012029717574221037143224238759745778284515024622983512008395260692248787295983302521306324765897380697479946405834515137157270157972904487131201320613944961856320577877362700146272632627653691877247162669937136054631904726780697510520576617740838906484771476875909600658197450887913133274346018514319138046059044900703124136454285634587196411581186546464014438618115934993000216956450125449801581831780316649898905395112471379882467056881904949007903972144541933616740566501417847554183686266578868227038751855373780599500150562659484434828725855917068519149031903027369073641803718299251011015389174829788217178520567992796375157526)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [631639182581701491216328069953291956655680,3783433712218764044866278069849,93546141175432707568243003354566030143916392322651,1677063049808832362911214730312141564548700,3070244840157428127491186431581,37340497948865331533410,305895277099907959672280676,170161711725256063757795003500927915621,309521759915322405422929510,430393531643407235837728360,1267796893830737750308275656297,249915472354366362556273959669354403436,372367009952535204732900974,374785747035486605189781104,10385851610443466391306522017338996,461828554846755158048347766,31288920899224704030328,3783299521305050719057461843580,37340209683300512241278,3783298310312817347042902775426,299849025319003227543574147,3763488852275622205095306237572,2535573241530982873046192789125,309522645611292308568741511,309522350535486500937537161,3763492480381246611295070230154,379621450331966117467985550,309522350283243135798515343,160191284663678515975019082395018630802,309522645737434879845340820,20203696714369596246749858442811033,116070898748993955215152795,291385954105731089848112798,309522645665377289028507301,473913974660849086315435692,494463942418609938515957421,10385851605610567035968202602878639,696982703330798950301011905231397888136881,304684285785520993186748082,85080734143383198392956350007671035579,279811905220486822755186775288039216829,170161873994436420517592073447528208063,20771713132875189750676890151982785,309521760167611957567559364,309522645521213707139389125,309522350535468914121021127,309522350535444721643165384,309522350535468915193943753,2535607087174017274570175190730,3050387024349290323488914839243,459410260377623521054332621,309522350427345129734837967,2535592584786602453677386995408,7133802972878182098,261155133526676654537742035,309522350283199155333404372,2505894110002770324186908071638,20528116209849090617688168699533016,3367314186239072009213235205849,3723878398533872686337485444829,3109815400085126236027799541470,45749042318667342386912,3783299521305122741461758973666,295010370147117773816501989,19797969284462789789188843414656742,305892768648958714129422057,2535609505025620477231066158826,1393961414839543386097941599321532872496880,914746799889189085788320324952079732971250,3892286588954501474704605452019,3852672507697369305907833476852,3971514751468765812298149402357,4011128832725897981094921377526,4040839403409636916887861597943,3921997159638240410497545672440,3852672517438259115103194715898,3892286598695391283899966691067,4050742913983030149891693352700,3931900670211633643501377427197,32129000735384866431295449568909054,18243686595566799392792119281109381603924317951,7493605794662014926089875229474320819128342272,914749458669699214114196137807873013061377,502894314320985675898584382754634147465663934210643716,111664239264854285348731183386030511881,13630888582133171227764627208378122,4961077797744146908828128238136719171461201780364873085856147348526859,914749459643373729428114477731924622382860,7493731023891333137299940461641261956857009933,61387797015943117941497542820394228473341380007696,30505942512520507732433790361704209,7493709241166497477164406695743588637710948114,461842574390338143584491283,1383056430633753787703862456080774500456214,372361697218184384223155991,642511599809138600658772494793726065514264,2535607091896906265157354624794,3070215825937757376390993778470,31879288760580645820204,111663427324661520451253970002671441710,296219591114641966700992304,37192960000856573122357,37193104151254522697527,93547479519631654614088041470334988557776313259836,28558900509164714169720502517012286,2535602251470738818253036754752,2535609513290428392381191329608,914734833104827846384630898353179348571978,2535609513438434760912161183563,203121969962993007713326924,220049294332211507429119821,2535534551182082530045391181646,304682955638128525574444879,2416730996874286876269943592784,374789290035334453407749978,927947588687232069459068608325215063041869210066982761,2535573237251068093547833956202,760343313363881105729555964793687907135930089726023531,460619629027140528873641837,76735950926670308411697885165700934310487121417098577856894830,2535573237251068084749593450353,156867727846897155285295531647311288181,3050424501049752415786249099126,30992789678531565876379096182626167,4107749086650341241,270831410996936424983107450,309521760167611957566510971,204718312676478827893492979559597643645,1393958760278249887178221021078019966637951,3783299521305122723869572929409,3763492480381156550302202992523,2535592584787088897419703752590,220049293773765153635178383,2248733440337309546491374829143192973842323,2535602251470702789456017790869,1393966071032097902831402616069931463350172,309522645521220304209156007,1208828531886932939515949964020377338517417,5068980105551163916710958584445893808728258145215434567505510863673258,921953237446683983492639817489986156980167635290494891,309522350517430324744296364,309522645665370691153434541,2317695794468515452723488102318,308307963849053923833485231,20771653705709708188312407660304304,2535609513881066546688106076081,301054999191141112865396658,461828407164722774384023475,454574852247034997724977076,1267796893239991584389442705333,20771693324627258318161771301443510,170161874024156646520579459808666851255,15416433952269241792575318232864696,10385851615280202633383372511418297,2227012523872751763698230002549306710759354,10385831787685474004658636735682491,7302192384999163925776390898784188,10142413177598518121249085675247549,1187021217144696690832573923881921128175550,71786750255154611560057517348058437567,1050908269402537828443061185261500811155392,927939548242356215727046945215600531051867568395655105,18421373885451976025779508284618478049950406594,927939548242378005763448175676059061773350761506052035,2466261898843615275038140536773,1257898212762012445133373872071,4090226434055945436083524835273,154872425163154432493524769242571085771,10304702135972683325216325318252495,10385792179651207171816620146726865,85080734004689179900673186410368112596,6228618651748394971066305800974889509174456477618271033302,155536227834943719758981676160710350811,93546855022530216277450441905949010832509315061724,37488107906035926079457,170161873865671311404612835625621788647,914738824439837111184107400937478769809387,309522645611318701143824365,286550102550648480237819886,1267801731894731082500184086513,51427927419573839715972545001485629968350206137166129614034931,307103759873319880445728757,25070296340731054747410672606910455,7493665687683042392767060768374501249753749496,502931885031620164713224185,309522350535431527503632378,309522350427358332196886524,309522645665322302977316862,17038460866539461556807138773021183730405578751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23295408113117385141696880551965029791645586983704968709847814248041414052784944368473103949367256428973306195673897918332298796500303178226955821869742850855588880971086614655392091223217152248069416143632256268149129788283511490653413727973465293616034883081325860175073469146409301948952109107195440156022018127611133496832980618413282108199692773570562771040950605568868429989594035941960761722669173989333090599007682843288684679007107370980282198513611102853876989001959075081880572474860903318061076857025434645685659835874664370973129560454248468624716244211710305722904771079000454769132619526306392168106020076540657432753908796270670440348888365286281195298777759704302520112772385735589928512566206546128213511112699013368793182997366011333257360375577836748923631978433507154120552665660935248786133317052502732228102425057362767798352312172202712792583125692702949957858358412539681028228989090072248702764585369186261469923438910849935903320342443084479055154197223195531290670923242219014842591489259025455538200185414586140401930183377940559643951631804342206451764952759207377600009231775689473245915448851843266641195932983150613899838878950843345031493084739717125311542652345052746281235631289060076158096180254254725966936644244317999787705185509265944116543333285235347659623167473961003389167144521879848108063171955209002758772287607853453903111762059388540151232242598805997475708205343372690933716292792266157750309960605704307626559821181630308910536380256510823441486704334427338009750518894197864697798061337746358869935972391034116564146396952850610929990321914189742170038412841652472566473468133236849164631182184872146802979771377563600392481051007270411912282263119455168268473879246433538780874358511267050533326540349277057616270339296775451149330535140464114568255514258866025185180070709278289629325366952952491955581610520689613427017850634919634939469096580209906757400888667221473899594223355706673196701597729633509888656684675570061761762412838601196956744092482786494041828001868045577412524934624320975207354760020182840185625251400171753392154163307543635291673474283197781090600278664482438756098753606573246636715168804171110018091114760845782781412992645599961168496608977727626792136503422829313449109484071506871255880616239317424134079942987596743890261848193616327138011689125322123105077312951168918456718877413185257187685824336537389680045005972308198974821690746703025804181639752803749455503782064801802671846073512528496071492037791414963223924439505570006180196393623637263393855709620753549067834918429525316371756236298194593643010330458958930927810137667906611844510470552369524388551131531484128662208919547285532366617019376109871872719677265668047926637370881538522191650615690039792787900230789160336666101071887690342837915340922408365188992215166592427421233544880527907975048663378553683903857723756960507124930882952979189186701350356589233223486497194555193119103639196034495128975988820000340863866346427895064407430096506175027585812454223452902128356282161251597616962796447931957165643374517020355047155667925692319460310897178170203789123278373607543315714735525560605224815829534515570952222627777805533082060819851830145916478594016156888071259314148080189755527667305009215335235855776859767261183650905183945172047944727639344256497148899589093857592475155784390996367260676225993053111588933448858094461039038678539063804212339597829868606440300568158474428879581431852937200347203125447263594454629041260564364533710919162853828357620999337890242711976038401200430449910633154640193231504923371504838073092190663431478754299795178368130965368703423880101994141769042822932286276957794024517256101164874444312677664183725324548756823238730877598299066395937996619407031537549959626769892507729)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [170161711725247604228897073851945719810,82962296266054513417852209656301926385972104088198353982199820,20771653687570064482984909050484751,2198846292567264617496987768848,37486918601672763349010,299840464750343664581220371,22717259503954093552173531802114069,168830454864452385740336607405479991319,299846662856510779992315929,151545622566535788097112253236117772314,10142205128712466288752366194169883,170161873905285388971945809926000220189,217632033277260507711707166,1285060426521840917223159052494453521684515,3723878398533872721526152501286,1546354742123969439025365065422965484165159,760343313542417741064746467602783309647282656718887009,336095397918854265183115384,1350356088408964166089430329476352530716807,309521760131525973862291593,170161387157170296649817633798845896842,25477222166718015128097689085319311,1383073043468622887177580922844172785031321,379621155166037741365794970,2515764992124387316982068025502,14005859002586172122778184852766362666238482596,81756933848534357692519516704634181800,203120790380165410545997993,15254075620891415865506705872918699,2525695111463303382172450363642,270826244305052601908140283,139216506197295410277005617969200617221144828418304,7493540445160713799436724301084631473301100960,1238062155109366094078000535970,20203617475326897377956381836188071,1911609144309572045044108007848,1257898212318335824243342088618,2535592584786602444881293973931,85080896363065285325252525538802047405,3666829212792547363259518014783770263332330484598268846115151522503090,85080896402679372190807408674972670393,1257883703437594990024479644093,29856974723800339592255804840253886,307104350853677382245063104,991017908940453151090696271043806633400792,3783299521305122776650426030554,2535607087174017294361921755612,20771574402584346555100339992009185,11419032457229701772613752427513709954059213283,20447154954256502023191889649474021,169495231408926526897746081412807924199,11419370061206917406922475192846950264739207656,276470479704024040957923245810368416122169615853789527402600405496,943002534922142402131483232944856399211875106788250678045383444929353588011900044981342012613810955950591]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2557370105617015376345407651748180444800442058536768934333066515341350260814344017914240749145789275665279489768295246363473928863251644626179071754690244233273731471260482877675642649024246832903355921163579068987445997630459053772773551855811113397498210987603187494117570139405183718874644101304174854624933161467771056824928395123738443939610166833856222632857234974252274366410569600965853045968036772619451044180160926536021711263477821849394253880980009873632853302402653595841418337795786007428584011212037049745187224709664395155578030556343689502910164706294371250806078015907838541491330859519524236113243526918325357688243331589632900595389502025509023924837848196865851265084808518688021282145135631275030643703212287625817154519943310161645420010104474986284492622076714365015832114532285935835456641508658064641549506612412017685211694230795033930841439661160483284949428136139995098357720826925061703375893130295440528633114884791576245314802574678829722496270674286991683989922618903453224973668758123873259563456373915217193397249702769944267618591126352424774545656291918008184781661502457296002656966486873065778218134381285401370825196256897416114881435499635662259871162003136689600438327579804243068310542509930605187737327278030692903683381832906440267316012378695230038742100518308719218736004644318265539597927692715073761054813221667027737765756786477988341402322867335349575970901125289087214167907703163642515666101098942266274745804586615839968637949109695851292547889014328720740981361253932534356931950472415891566992332713377041957013004926336952574434967914482996424195818910677340381161007211183374373005406609263539210612905736574917430002430666312738111804216457459191021914785016260276612377578155067311438028711934099424880120022493397819798156994142001297093076722452857966959728450711804285792631199409734396516809159252299785483939535479485711915685233379559724805006662383540740467452330873327339189924561011860975106555762647519966882607168659522602169669382192128957851693065873590537156911559837714547262298054939542987441779592598994108152687165950130519784060299199556554724939775964999505037774604621259285522768589132600649987215597743792309474206522951593353613245510793283046747768500801478713138161576782140870240422083380780968899540625392734995109798653829122500786117263954021715909910988764824404664558993044809190013818018683189460752351864938287517864130691348475719683033152679889963437604648919011408358517706831693062315628480506744188400942749190551680314796142865074335558556265172992851930190740012757996730031196598787830854677992463786028469818213147116566428133986504242992020444285873079125834872780876252383035812380570699185858289220679160718497174400946898574689025651122994487102128829618445536997521672545591574025974162870889337408742194826648591393239039502922386989632348759660466147565976988374869469492887776159032174755392388228310467303588585709896206104334203391362997295206184876633300300424424802555322179554999652864931956479725914761848275023370220881238)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [77104392404992857814493172601720216088,45610191050385989692058046552194182584493819533351435460475768771148257819,170161711121074831305069108358485908022,1393964742047599999691052687415622478600761,25475964284228668315058909844970042,76738991254134389039796247067680256345210323833075318873889354,25476925075622780022012931720256077,618743462390627966974150782576576597837231607112241242645133990480,37488324114027913452121,11419370061206917406922475192774872848890337891,93547434923551875728039973032189835701319552473870,2535602258554342583554009766672,25477222181232208531357077693963029,766339853645196723994150206545298787401968489447299901,309522350157098365767031614,2535609513880724202739897113408,309522350373271147880815426,2535609513881066520301169187730,766335834515694064011125146412008817623664435632806908,224884995971350961524579325,20771713137714434443707389334821886,85080896392752881105360061215301934079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 596331817165555849051176498740374172974794862576031619340542472977865304394898746774922715773261877053277712346249653426544046176021546405350918447559036075810438818571640882425602395776185952506378836415645987261088875379817486421992649509043266497543087486646804321001697076664341646443208373579763772367819432253578687987643202174566747277425724378824837609133121631872116000265034117177146962566948887065653190220444285529868922003684794764593071958742821404912387620197157407610858593662091710966574265749928018353410204117927277870557329380449805687344327193401378505049321686738163638799196297193172712565809225693460233172449034738059023541695606156485281039804077907574474561851893377678724244332891473698912462756898368962085367696826046292835069782662349531763623452286074719943840193851109472437873456355051176616050458491235647642068037200936240988788600755438391556819158113940215475059622683622179131758630981668568482498829751658407589481040846760908297818800719598654578531681577055167942247099368952428773951819969291376727939066573215996626879017601663078835350518987961515310193001016012917829375118327736101124292910132996025957164090383378804679188452148855164459739309998167067023346725037941034399620847407583021807043997588421249906544256863576410162487850000812352428524313693414000539765341442530201704466969774418893089896797238506281362013085071267509750840982189840089609116376507440305605169804424010018024406901215300704960920717274507311026571948019343237489397763319022372936746180367409853253106599114293461745716681223167560694920242154025565914838499902203330218613520394614014456854573399154767615495106923205831196906411301148254419991701190446335853393011638785049041849330779825191229847809031752421742885992833655667228771647678146575057969206268922936003663699697248139979087352220925076763758108873169758276045577790943768990946878715368462751021215496258065806759506033359257959473003691636217672923138712714065845370371964544495459397009704922589260648010793747463108619815907171781994443230563940050528362815090404324159537581847442483343657610657176074342002897357130960610863461267153991843130390591147206154242405165209437120479563381679163813486538837123155048310436363516269291393105877768992113662520592670851723976393103793436119032175713641058667397881046120893155145789675035901457871265393980356643288271643287014238520247502974473000257290300497558009077311637915867389809895704772366329010230394241434671437933727374240120750358575173327540444437683377284730193382997840328053748854335420352996332350232644836479138910242749939600524469035915834176993803651360458120957794568328511032765136850113324044062560780560701114379648627041254313117335160871799739346649644939481660695930053874193291351281786087516368415175916143944280780676489080085237260351152216035826641111490610371836841152751774671466388556964927809002056295202300569321634048877786579876)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10385851610442729025953329240054784,93544713889625717894896654976911875618584288042039,2525701150631336408585294060600,29856974723799454148540266781776954,1393966071843523073851821939763477570919503,3109856503562993133414639049809,85080896402675740247755807804422822997,2535573241531235180188105874519,2535607095586705448666953325660,309518217960358054099688542,31584104822205691108447,3733763783337403930815824927840,20771693316163154681712055216020579,3773396000990821726650061560932,2535534550886862547480253865061,11329998275099413043622835685104423192236891238,1257898209957062497617536916586,309522645737366702875647083,2337507670653596796545680415854,2535592580064181927607917911151,528176726389724575761953505603520090119283,379621450331966111025306743,233348511491945879510555768,34156647478486546852604745595624569,2416739461273719718724055964794,295010370147117773814406269,2535609513880147704604198345854,2535602251470738844640778951807,24502240263407897550874485151177860,3050435389646270299072333749381,1257849846726135837503725018253,3050406370851734953498916985998,3050406367162404157555710794895,85080409535713575534448354480558087312,3109852876785516261938224766098,85080896432366957934715197171088923797,304684285785520988619185304,290177175950145438522711193,217631442927400348351372442,34535655960183508999323,30107680711777067637916,475132640253235043298843810,484804046810152076696493219,489639750088610593395317924,494475453367069110094142629,479968343531693559997668518,37192905966481294400680,111662453838325186633113115182850809004,35422018535405177445549,160191284663678515975019053803954937006,111662454155253553611341235466000833711,10127233430914857594952662311560293748287610362328900574385,2495990595001978371716375026866,15253956775020424180203468629646515,111661966931741680466873888959128280247,304684285785520993182588088,309521760167550375250664633,36602159508052907957435,1377629857260109572332387646184914372795580,1125538955943208975303062141538645805332286817480514757,3119760032732722245079463238854,13630888574881387629948059094621386,13630789516704225927292148277976267,111663752279013594183406598375925226700,78749331284332803279887822553819789746561553914744459527691469,493266528664461552213302478,473923715550627485418003663,479968344648700631291534544,493266528736527943417994451,478759418901152393321520340,470296938163849989098577109,475132641442308505797401814,3921997160081160453030136782039,914746801106202983025056790250848923655384,13630829135621776633729820454427865,7493709241166497348372700624797383565489872091,111664969342447779731961811060960959709,111663752278976117483106659851211021534,113273870635053248503171842552918625729975255440607,73925819959404273462714663008334890717800978544313960988024033,13630829150130953333196330930281698,111664239264854285348659116995899563235,54640013170131256628923386555181253034020986955165455727762663,111662454066129125075743457971095608552,111664320344970261942849468713617595625,70709393678574596820704609122428107478815542609571539228695787,18599736259657557118039846693925094977050549485,4119731183410049280263054953145054281516055917312542219515,528176724523742892225999826558589919173887,309522350157142350796561667,424357756946427689255050500,208713946784002256839533280177427553542,13630789516704226035391739112529160,3921997160671600378576918289674,34805288373654612761776108930768139,3109834742898240070094595464461,30586943388243852857990029369285902,13630789468342470758209713135033615,345607657952213680777751642566505413172001290882783200994527570869178402938135,942905324919530599753175105313943119585617623387479333,5675490061373825474817620084051852417999588013951152683909603973176614,766318296183813880994993397570862086364496773793455399,2535609509748545437240830893353,3783298311641217184497502231850,939912169923088813148446252159958453989534508134243628,1312286338945485643501701921198131320724785,1393961414839325473588488335907675859852595,170161305522378597850157267566852316468,3050356800613450082207563685174,2099763938070932324591596903735,295012731564574978445974840,10385792165142769621223325504937273,309522350427393520863943994,914746135599779068007037225595784605015356,424357755829420617961184573,111663752140343758044618678271417130303,2535592586705766480248910159171,1393946130583821155288763442581584533560647,4576211425201855839,138852825840568511909471358200112966496261800107438,30992789678531565426005931521187253,19554560545250427179378010209132018,766338759659878379159614840659194593848811565605985787,11419370059213156414124453720531669148153159167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 164693696930214280670275873017875047318841268131341929904058739474573508020857387607767123251265946439692456819860495649781257527128770587041860603550094250772983068949741696586101379247647497480596061494811107101306478212238061963773861990403025567264992725663027805192793139171598147187469131041000269320747846389551886457214106026853573956890031056860415687107277669836589670220821078184172238510853047083757203394979541591651693141551411745142856439046961674756350392245135406992756489813450468905886894507934070124945381440934531994290097190974738544465683053966098469333728666491626098117283606935658051109899907492723633361791361483217993051258137750837281245905604303049035414851768373677359146809351045889501689721305436283326100690535458785930498799437626889703979114583752951663104461474663785876895727804034037261595648117114662403097496331181972912668770403176449378060102670057750695634217548348145328484611895359331744123028595763044300514251812962681612393546313810252301205569215148970337919569437510167487708193077876231315993997728325006639463062142342590286225036528800885059890421813629799731453911117961795639992766016903860476366449112677074345914001288391625389365482767068780603963595750058228358630379990449234294788642505244839725833503828400073039894629345590704290847559127444464585582436479567577198227937933177111758275814608864981411594973040129418318899940046445303026022703072840641989146373446019460592678434509009235696094885939881102062686331046920948859523193265558716702832783015837426268359689226399379479366959406245411910159839828976418831419139474107243093206900007630865015585405338913388547744426537395543158691718952129203260600941197838826636519548030741689762736418937025724621051248890483671711553765282904912833625375181423267591049278372483136643622110451777611532454427867217137096208282109441956290470377081180068943891080599393414632427252219018927602709549520448613261527475818001644112160389786712132626823040423887430624253824334053768136851950660421581558361381887627458800102897221083219997633375458960156573834922165166631827380089434154871251874890131292902676404356199068619358884182800047870551090401080025460063512034686169409669579747004033736083483157220227129707639886184541185289343493554051918556161180598935764809049887998963754678412509569875125212890917966159585498992086634590144379975508316660612807176827296215335389604212191785459917103271977878565113643724421368036064544361612734621331261330864553988086994224237561344715642800186809600899188900906069622284574827609423019629841864933294575944166089358629300508905778575217945533985576292146784560722291656370994688383103960507592732796521233571250600508350474502366203733990544580381259824389446604875290739657396114949798224810837212522600710078209102846224806269748967026798921529159639229787299272520245536832160882528980675176418040110468312136352529315210340923401557311538817358655112454653043124703454281140982813944963480558663054300325476967322322736001429685344419654745944022102025963589813115421474629436676048793701363425678754972845103153715973426074931132624318598846553531617912069939984094186694754177172237541626867659823483974277752808957264925700036998844148291808835079657415793661502904816430123928241568898178541189668103085639209346419351121271673143283006567524030124514395477328083109435386254021762449902461072242256314209572318437953701963917893801775622274482842737393212117741748572)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [270824178864266266725850625,270826244899602522196090370,3783299521305050683868794789379,167500902350179098157818234926008016392,64474454409112588224182001187087490569,1677077012950285245508937429056385939938827,309522350283243137140694540,2495965203722267102268659867152,2466261898843615275029819039249,37783489987423336537618,170161711596476450339786347791351291411,461828406966557793710743062,3070233959382329738054484139543,9168649467737186072363105460231708,10385851606819492837555239128571421,3451190793140617566383616195552267072972409543254115540249133901422111,137394892082911251868049577824541670222937360997922,1236234549672223827508869911079136830041354990489050660,111663752308741080087730329781950094885,1393962083753352669225348157814283902819882,680641837260637130753822843051913214598706,3050430545678850488929169841716,153552027870888401300790837,29856974740725743986933940524129847,9023836641491417616955254836820492286915566454601953713724,914746799889129648951284613637611675950654,342141060322854506272464448,3763488851832612033385630965313,927939548242378005763448037006222480137406120456920642,309522350373323933029899843,93547211562161029392378130639611159832523335933508,2080014540567569833150925644613477519564359,2535602256193519669671258529354,309521759915375184396983884,1393956765706000319089577135077272340143701,85080734083981415483323042964798676566,19554560545250427179406597511454295,463037331867347935726837336,927939547974747280655433513662479370962976230299737691,309518217960325056939204188,93547479525063540761856210660678228572654531780191,2535609513880147702404637826656,309522645683327904588471905,3060848108214370529749725522381198150299200717140459734896304268483110401645747824,14050111999966381715236237859570050078838496887,30505942512520507678364206554193528,170161792696418813031591399460154121851,36602375933722696130173,11419364616689695580229923230816554825546997377,19311171596153290128352622249680516,11419337390776704127111054375274216567612382855,224887063502045025833328265,309521760077478384851754635,33945864616756353703566,309520579377813059704200848,850117508121090896478778133973230560469362655174925971,5136291128030812678924279782311459804526845125500341234287531768192660,36750364191111018454678,443700568943254684756483735,305893801954967172131593887,914740815685553606272272013307300743880352,13630789516704226035391736695987873,309521760077504773130821282,1677075682668208464557948565369922405441192,189996541044590118231792659051426766867027875951147287954568118011884812667624748663742130,3050435381382128947448821456658,34536232493505190305555,44215242056519685328851458433137442761523709419288,304682366927719370751418138,914746799888872134452489465996376258289435,914749459643482672988455623413740319547164,20771693319792293485995137892097824,766340221563206829940380081576651560413579825017790243,20771653705711035615192017739718440,309522350283216752083869481,305892768648958714129424176,301058098604442265301819185,305893211515041625350086450,170161387157184810844229622547298393910,309522645683385090199985976,85080896392775852466333774888106893116,2505873561363520493802665287485,13630888574881092229810505693503294,2535592584787124941598879162175,7493507765422902514799670151600979930830217024,2317700629729882789376825761601,20771693319790522598564061775142724,170161711675719120701431542746545659718,282921554762881441159454535,20771693319792292909490402170773320,2466254644403037800099063537481,3109815400085126236027799707467,20771693301655011324289409445273421,20771693325834561184654066829238103,111662453996804482875762162576744947545,301056475002731203686309723,85080896432399606901702925328810680157,680641837828534723941344348956077952311137,2505862675569754654075947458403,17201464286145606377764962173067110,295013469470373315278413672,162185370066125327062785783724791570284,2466271571725911845522662104943,13630957900730742111050651386781553,51426750319311284741005196598480656625071951751231641711026083,421300193063335584440626321299540723544387307893605923849113968548,20203726411631174452468219689312167,85080896402675740247773828800002203562,2773112635984218767575747272620,442485446296811936375316397,301056917940763953852588000,51428270734490298992627408564916338200297849584124761971367907,210377887072715337828147172,25476509113261584855068110914592742,25476925075623961496402958776442855,1393966071518964907317964451085212062064624,51426750319311284741005196598480666528592266034273840904019953,28558900489821458297861330671673331,20528155833606477321803831685947380,2466258271918582579717083504629,3783299521304600310704133349366,2535607094258197599580034998263,170161387176995478250344712985709387768,2387037363106611702114427346937,170161387176995479578258060524408545274,20771653702081897495618814194491390,111667971386652287905763574027521925119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1380318337239381070714096694466035353016055675461932473020904951814376626067268277935835780226039269592686559123812199036970178957721701355493879322388126985610375182938046191006039141909437139675217367057273772585971836101920366764292259366784947203359195166765712186569984117629320364532506723135774171931975766152041567043455069613840680087114098702719277938713018334845554505323235361940538995110559386861847350959401902668636140789992213258154758809899977483640742472283596120012871131266524131008445791373243466763783526722702068434553480893870986675820263432811156301726008133582185620190428590804419759927636392642281860716912836883777513630344672416209829089053157855404718738720497483361186624231417763789202132924550458758258875375949440362472254850480645035627461190936948138700450101421601869854869033514081957224355765778530082086970413446209805326708884581537116084192954320792491305380953875726044475957341001223986039577235641072290920198921157209129869361885080914991885358805608290907803522079819404776433792496526712488092128554318142392198579260467792569757818717063851724426774137889096346411763907653947108043804874845765061605874068012465822570865824322111062960693329755548424443909682077844679548703651118661618992412484084437873237080610846755184708719245485542751088120144687169199327551135174464229820509582455084908741820218355529671743499198600353619859559988234481837027881075542135879650036699544370582789546877547533996271404844703172922100734362197823142204974537746042586305353517478399029480208671291455505697004130505227192790731748416072298666605903625768092648911171021623262632407410989250279222913801383357746091185534202217713374712891887771143399042460242295655441876519881270528965128582501655740719087229348886321512709266154250052374359526176493049318121529452370823917606723159923989686807045199418123725526010766674745696283664837426449443043945822521281973479816628869250277671811021032918113670329051928977427772980650190610741243655243750527315629799397318134007534825191548470121405537948089939335252003010041396289711445300695784148102277005347825658646137976383885156618937314422859306166938929546616665507104158580754478113859496012465163405779078348430107384883893497317175186873371685181922629915397257531236609864767184961563279944144253927663943498435904440448241496562129612980763262467067065738185421806650487164258466526471369484061759121848706680123343247205851288134719983860629880742922483951281923905441232991014864291755674542816900030995584581352347199021052204189016279135101138064607486028314590452416880920245228997358716235644683230824962840514777116599181666744075054277257494160697823330742997494390693762195347335822334387825041951024901484025639145453015507065205595285913079120389151071273585400491815153246800574504698266929113724691069293624243282152775694326737273209331810735257460072079170318203142829929970236452152427035525727143565271447765576526529446335045289224707734887499137103600313785762593407042502740455643195359734444834230378327914160901084452099049123894553692406651373369379086963541517523440661317493680428130172808071393302994182431635249268874392194848647321221335614331295288881265880299647038891713151113713143720037400993949224798369991507034064235920176132760512694851515571332967983181417671453976388682322709552553215971769564580135134562644703323458568098445099729332521433563326)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19554471391804572695708851207872526,1393962083753946955408824675698272642539535,24989077542822864908524257444405264,2535592584787124941607737532433,291386101679666075253612563,1393956766030548583309242237212172351709208,151550166658251634968401382553807134748,17526121473371511968435389931462686,282921849910707452722290720,7870416797987228882221728076177441,26566338247969645961251,20771653709336484908462598176120868,33507709397909322960942432741171237,301056475146855187855188006,19148892559436278196847410905620521,502896873064084296130216545992181108421783234670764092,30830500685095894941901859529302077,111662859486517259666521594127876530239,20528284579370858365524940661465156,170161711725250025770551749556055580743,71786750255154611412483564758382321740,46493614582774378289705943728552775010911486075637106413927961088148414556,2270475617633979135543969536739852451356778,83086567591561058623177678062009884780,2466267943767645179538373353581,51428246232511442560462275578620366203731119435925453605707887,146231631567330400150506112723549855856,25475914766627096899858909533479058,11419353720341902069098750692596142141219283099,691534861416281069104358243268405186961565,170161711576683920953522628248590360735,20771653705711036353817545027100836,168829156750672032531934756180455465125,20771653702077174318369252555628711,170161387127459741758401333890135629995,9318638540931597531098306001391984717091457945559113015477,210377887631161691622088974,25476548737015134762633750585286927,42187652739787612981151192020068027531220257986044694067618427688144642337,6277847119135284946582970523507147504118070891826935767332,51428246223549516259867202042666058653399984606300341181620530,3451282952444728234380419884594667546086031957713020915392325031829817,6277847119135151076777564890948113304840510374758403285315,15165835351570311516604396534223914986965180742,3451291181574698083957986041997996326209668490050149047177085212434854,51428246223549516259867202042666058653399836527944593239712219,51428246223549516259867202042666058661863941083128642168693229,15543196621295204768077362527985771666513659736276341284021824424217125727724199223807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4821632893549813984905111169839259819366941252000100668637801998893661616975805262494770727589693495361753003782320410567213108914700503781041500846952934918580694559960846912392365945633306225646936890325372724148767201773253896292463245991134681593892862748480366932035624781751587532485066916656924168239967441142531242775739636813787037765673269772090039542672068866482875110528622604391906266199518410049571349191033066778328939011512706269787743978847007129794197481686411913034940454265634981759723347875286306490265864558656079324932197104545740458849409532161148480214305304329774464297325918645239394250587181780877409164246905093790730006909328494849518951248692988765051585954972947607691565806299932138063365269804627844303062141729768784839137631093663023068031142085782155313871868235667652631396593690823679611584591847721632784949833915991789645467392792978036510155577177472211618241282033826249022957762257277566471715836465549536765407921378287409545113899111723410698797697915735104413172349981875605059433324674203793724519866847151893586355722565205633757590925221178394233030394437606375665260633712757523634534703992975871725001787664505911060292583767547489770714293077737666087918501411566243648630976038020073138143517720567278046095760707850253134928854442332325195378105224511446710076866285103564951415205758294038221158607283841945203328310487551567550713102661440873390817057548617377820499122597254783169613754998893095225138557995665490524598060576824223956484224027292818472043822818336888911899855403305172333514739642830268594540715371392807769057144410589741715824194016662018180519399368019792825126882245545288317894003082466295092303043232280336381662478432617307901203660149867289129682431618088832351447075364358432058556838551467913749396780681421527359809810940000232272550668056543334034509049899653637119403831222097140681612403563153406550845396607322109157133266028005821584898885591043122759629566110967116797943795689128141498386992146683996449819214804430000899438057034653226870129717967731307864553210646412450047988758792434555757166157730445882498624951767491975595323856927255853456689836303420205563155765114416530279165685705702899172632869548430655432976125034316987764501385815292406894937601663320290923911068114820337212174371374673478330420568413493567717082814979880262497986532039881249570981673042396733356817771337751936196910991671548398281507778837061416771308725558809299085396247239712172090388426198550230155825840550447673477569333522187494655754977587653321684362238201999158046574493449815483580004111573793318085539708957071971345805222673533003364181074387798220985867727052493488516237386482858623965025709554848707450100123456726381344007566441768379741217642021555266852713208791925633938242540059387258914029750354404281040969033002724107244528705586800215327443242754105360960432005643096344502882259270443390654432954333984324080278144216258921196435808061917)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766338759660052608384100934292502756740131522857935401,680643163324260101222610276660983555007019,7601680777009263527600502527661880221238337168785766785581,19554540751509311605326355931341358,1383056422114210692681132578857584654164527,2208751026087516304783260132021,1137460422880987713165921343456498331666974373763490556,20771693319792293269822355778315036,2290135962250793933010437046163371435627835699205956140649674589326440610762335141,766338759659987274169652114107517788815504623361336233,20771653705711035777321604325057450,20771693325836922007563548044305323,20771653702077174318369252555629484,3451282952443796360347552492828987181842252105058368149742805727847349,204718312498084897657529979871951627190,51428246232524231012021137147465162593435780951078788543030199,754357002568148968510988219275569501794491464200496075,7493878036508153796149401880334625066718602188,1897362868478518866659400851261965352295388617105603836857583599461733533509493734,51428123599943464403563029957249559718791458198419191480198124,766338759660117942598549754477487724664758422354535408,10142353740759858429859604718560243,1383075040069004451516948769074765649355772,28272909946428218130401773620998530547883419790612105505867612907602453503]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1246344074802197708147054121341288934831087060743645418421741861187321149860344868805292133910632228912230696894254965084392111043885076181553184335251140951409304108380740610097544706727917537950545164072392707454310059682918052467543828999786222592829711694845136705077323195627780608989541533131809867826349134297881334379019001319594348635816727984690994945904338446742606007609493090350293905983650459496565683584781328498897234566502881887969281096670024562739167314271103623828726379047164956436877969989592132045514581079179191435213493620666113730143171242734658833182961428632345503609175992637070661249661357500945774817900126321556919661094398120867026301091443573078494748925733318185471379373500138515280595104283847102849417786709065981996198559131059473595006687174596706790925769774217296791023969418567112720119348022353572020715562344449417237191941815245716637245206574096565926724507861045181891504448178450403026600067230142289344064812588852758656029122255617322154939932147405763930153514967773606462192406527754592595753798166183011965603331660312816539091156433336873331429395488817875748071853008600274807233513959832126694736921375749901042927094360706113900822324732618951751391582207823003391873663573966663830661186124157696241119346568975698576251279645441270373620351496294430463270284764000038793034063309520051532131877090602706466022520435236803504985885669869999972187814670372252536425117814546878545973726080010792021206922219717930258559103578201260487368650228384294960911655144289843412945586941084508414948137127989275538239022370961638625244009738519121667941630722074680298274890551773915294454209413542513891183191310840966737977587812624568467247967864628771726170073527963906872342865736441617941823087696454538248576889958773708288967664728906220466684480944973269754824800766838048234053613439262970530775716490427737744366137202920385864325640984468699916861980764973025995054181800959398592659046054195659864841917153880332589666360652637188300553701115909437716701012954928083344743200878251959423308582809061706336328810472705855202364524802471184975745046231306493717994158626426183053062772719692314200743811719853091792347733015288417117690767137195964105925656960047961019914096517439509875307158416898367436935954225578706251065595799297761789810484060594961955649053686059676391354052249986791602560077763173069019607232949419217171039240935099839734744090075588786456050612824955666353348345633440676416416408695572327291229932417848432499854403590903953727952532516804320290293361131541899256289224127324072310690209921181235962336720346114954227211149293086900366785276225046724665432609587125987833278465180191558596017351412328666969950518216194149353942659630653845348180519314414413839121755335308821745259230583453087470584665375528912789536565952790564158923667119185054612933195979768936279476958893767973385450340323997801741472696619587734352)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2416744297419774144188091245962,51428123617914089205266061880798868020813909993449707065845134,139587412920971526744002568364074438639161967617426,82962296266054513417922992376711206276967438695475988973528475,170161387176978552846058154226431042973,93547211611202237038203314670318573720843568031134,7493747368080311049067254950776807108836631967,914764083017616094856842591297707904378272,61388778450205602554958028522312249198171047339425,286549955661304589926704546,281713662087026933195384227,288967954928450468375176612,20771544757311301860260134815802789,20771544757314844211583039353136550,233348806928121008575751591,308311357329288577345136040,281713809678923537602323881,305893211514931659154924970,281713514026615199984002475,272039155990646373058094508,766338758946254532806634949647653179800684654490822061,272039155396120644710311342,233348806801969641474500015,18256080225828098485423860411016624,18499627597392076362058237536118193,1393951448226040374994222245899210830652850,170161873647755172370453945397728781747,170159439808151766927122387170843960756,299847253152285948957173173,37192671561571064391095,170161873746790374627678517866699957688,170156843303142575463073604252879562169,2495990593821332564853233460666,11419370061206673899126298285594565474402969019,1393964740505938745001002804637340838143420,170159439540719242774252022788863043005,20771693272636364074648447434892734,170159439540714407070973564272164218303,170156843362579413384408802442473645504,305893211316773275550623169,158193791400499454787929629666105894338,20771693301655306472194576718505411,18986494609136768790096069317109188,766340221563206821964687578399090461022318379293484485,170159439827960020171019030526900315590,1393953442635971234255861551938457771976135,286549217611318491344020936,20771693319785208909381933630498249,170161711487544977485625080258952963530,11419353714359808091438235205595405107770697163,20771693319788160748745886604207564,20771693325829838007455079504029133,18824344281917985924757045023876558,170156843362579414417588633142142707151,93547479541405069985246607395560339201451189609936,6277865082450348116203332821818595520120627451765313512916,421287938615798040213408234215508657565225493066462499563868792280,51428270740483188062368790401685696189411507082211241483314667,6277865082087426061099579506546287080450398904770373101052,11419353688436697642324125836330419640006354430,44215688136765849815076436095530265111074031052287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4000941814651896438265682840811468619403650836109776170739684940407736813390360201682318471627220348910416962232726251738828064267602306711076730450240041331071273493157200183604243058413882793658563249115321390495919228414845793826353589389823743710590140925891745027238377564527541683126294280176837715302109736946262477387710782546445445522066033771591049593470190319337264994653554112265469469618309738037002220868147827292024758990936201990283385635038550813914930659952132998016003578104844018073657872228810778694585673458577231426325287256644851301523179458323419729458291467368764732676874803099747058774034404297115154281687691667092725412377097931926043123501040726131020901301738290207040844152492424258776956787331298655007502756919532896890380966704527192918613451519215323858536644954922338584211147167430029961651321399365972486495003139850181034570471561567618454224299116999709385100410354187369698875104506687557115866609058518634764551138151907789104787194088539324030636645206821897632310169261716136391852418161280267473365438720354794370722846694352522754130580085517377342979985151395058390490835643100234084881287538698677593509747372313687739313155741167104761604861512752745755201550549723406812310569120879083072967838979183875401598072783268988970307058354029083432421208379192644263743426423599695574481886472788402654176380566776126669206696918155444445368569944541794700298797744528715724010473379336953360491584862676708671427773343631856903919734845564848558575615356014344426482298642568992125654340686417917086553289456977702727313114417582968071467498247647241219901897085292451038186116470644216378338989872456253476036221493487060629270152755246903673927549313974342254736872208358456656497077036812346811181988057300731557278204745064455431786829862999518803718552624371461349647876655550777367621802453541380327003584950280323604160706936337451572104588296427417411370873326987704648554916323996278820192799920039964769383747239735293667879018499393981677219326703924227926482278088798338835480204258695453069676857332612036623891685731203327672757284142673140602710321083959576169323031896087243390565940762564977006343530836517693849078270581145830034247797394937857270371785930071802278336527191779637154008856880780013009356334989465223361790287319572457371564138758439194729085081084589933446925828227634735012561800336540424694092510635287694973568508366845440631416387324523744576603365846885911114329684313497717945590792094959138772246531638574557432100450795539038405414147353054405552634345019316789753924447542657867506241148011811134289552828072432198832594816125202245591724685204096960019985906468796982135819912299211290293498840018569494546475991295609892992372687005814630230928380020916196875404379654159689280891979371073764045326989210828659402516329646202497998163904581904990454817809335708145237974633627139315856831349935934443372547905893948276251337973995526297749662764487418546356965517711853875781679311041581804245245254402272910027518387305412356228222015216706764146783984605150694464876415242351179083584409252)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [281713514260802380607268475,170161711735163216900429266714010855046,93547479220144619405681013099233804054293919311685,20122497664254781168909841828423495,3525793483219680904740319930185,170161711527160275048301463432374527818,2831217933944534472931341455904812344705034574911759982544751271033302871567378253,180778901966335336432766123492327696206,170161387176995477659796679057640826705,6277847121327403423878909231029709832291383422180511721298,3109858921414632362676747085651,20771653705709264727760941622765398,168167220575609784149130023910134523735,2535602256783455137083115710297,372367600248352166950610778,2535607090125460282161438664539,11419353709704913482343217798172637033112282976,170159439808148143839174487611815503714,20771693282308508501328429214607203,111664239264781741091790301547787855722,211387935727633346704304898490981496435070202822262536414515523219849356567363749398325116,51426750319311284741037869687230978409325119279095480380041086,1245214015731974011324108312612143057262182946686805890,921953237045232431042060906748132123279849141477910405,20771653708127116943552111371888519,421287938615798044598582228477796175129191378019919991601645234056,496976125099779946045591363203683495048440238467587415914712278924,914749457533696081619175343019698848376718,3931900672130293233937608681360,24989077542822864854470062235625361,13630878600025299305589505871980434,170156843342756656720187727864816478099,33507808469375222360948313726887830,4119731184140800104371030197559704205180564569692687869862,15543189192505776740865359359464233394796000665270958897741813984535578521743397791672,20771693301656044432029529727576004,51426750319311284741005196598480597189434544394210097751140330,421287938615798044598314559623785048775370681092541249143251937273,187012601611230396716454218322617477428716457954348265512652017021607025416449474137565183]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 42570974614057919897994109539043689181621618824604347911022396572239964642139437444750591063940683908826564681026747953446873646820011191430754254087046098037724700042192169877601463874110092118406929676078148879928797468513734199863596922083312077392609391177939326805843066124431054609351757352180748553207931910347199587250832039617987856492585098818589335759284019169141019528608389318713596251856817659826187844129046824841266098058486239841724657997063805741762062734678438387664637506476784764165163571314272240732192783660184338190292586655901789770697804731660852144252100721949414443775234215322443757766043709315813941602384476877687328803396693490970885127874898092766895590786560011993132581621957010025620766451870538379259801202258405338378149709990211236019118685913820552747226815311666993707093090315623492901940731230803957700932568350425842214114612912901526816882720508721522635170781543902309892460025185759466756027275667160349172984928759270679981081902737314253508733485325087044040217695038220938255850760828281003022556150152502258452779477244753751953342973386178717645128776630772394811574949424486397535542332929902701466854871036485076374202072873540280691009887601190078415442577091174702520001738837266901059781816954722182072996563586105649730315167453800016439966822038412209579574019609765686569781249775436157204161901360563508748484473540541251308482818966254409245038931068244436895993784484802140478863343596835200916932321650995891971789681870793782712987756129030230983117667187212175870882394575122227434825906256166897142885376085025770113084575190576366499031269622501259969261417347412720731925453357003718569264403954515558766327506862261929297737713393274363558316738531984656851179979154331285997742487757529210852697629104713393054365576100111434237275206482427506574507464709506274075037275691876754418003562390273763121748169089889048365157617488713940143420748944512343993710394150630398879664294261625601314573270295750376615692282652024732951218352715330128246757679246727466361850341719778739028014104673621991063187451891026078903766298129931484155467737597294159981685560560422390170153248653203865181213072140789624299803440653949637503476005124108985236297839895834841156804151497955597791484611231843554158324686924780472967545979101513729606400901577613892210237691642310800170057058637260704624842305720667316012382398199654426485816901838587282087788223238680527989484574476276619793464496210352367282613583587110302828964327810008794287692560164247533869768083819726316050241701006089791828117818495022872415348895807184388798161891306510437396140922620847323331359595270779960698462928617227060301632601383538329117473321128800188890981272540491235249013672314027701922747212792553804681565506723985664502904788985903809903283851965885458970662339407729296863899401358987548873686672988376032091777824459476920474383415777373966596282482490283071543002577640951295007246872647256951990463247200861187006010293006961400612720)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51426750319311284741005195266331855129357248245441693482231830,2080038451824710703395553803012014609475610,1393964742534268861229138208295707974314012,189996297810744137419523017145005490778261097391255058565822083675026084352642289995229218,6277772272711560459663137019896188606929797470631333472291,5136291128030812678928664688647774396704649646939186248169803918616634,25074897579719122502743375460241124238432442291476998659699984971149993019523646171220,914742812935180271199678609555346847574102,3451190793140617581349392961820701656371933868681485432389196732737648,2535607092487310100336609601651,11419359156883836872418170002459021978306357364,1393950783936590749180295699236970195855477,3451289531047282301121366777179047965019172745370806233390497995696281,170161711675723960389657103137477240989,6277679482337803313110985912900491326443250602774256429259,284991109864645601714156280746100161234787933375803882094590162110657839016157,19125370347565870587741423850991529802473965870840855233516899856577060163194246801637,82964454214352710778166904003025419847739081109866034555529583,6277679482337803313110985912900453849742842549269840538009,6277679482337803313110985912900429666061361916047671962088,573442466280224200906896262966835237883445854261649944721997634120829804885396046330755303028884006775295]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 53561423576492098684330729568609471994222511653355960026234282303232050140665931253194439908270137972085632673682412359731868066857195843262196699435229416086571388898332954034263236412926783512548109032264381498208624328526214242237832954752350488079131458479351801065195128386319384617812461254610664062535031168930564066426242700215531876278575656044159489717698207383778603189602007422866621757100770507700275731783902733220941739984361533357118517018787751531526469425706832753389771982311428124174348326448063973191009788773557821398868906719564519667424543655677839801362541697068700105800383119182582448522378315862089883742888292365616142424891959766623075376498951805941560166043248584266921074718522812780639053783836186798969350695499407638773896974583625956555228595252041217865360278329749319866475824216868922266622168403839444323365450340703837814073957897861755030829205807378620615538448985150035932793081297658742113949840156357226188074722533911298895864276029640115454487509296668031390819463802947383725510222093003475344210830123259101688088743357456382006027264160664611500880572801069745294155216322059186357341982345117817621850043904565110250832215468413128517037118023323317208132513563134962602027926918614647477419543820519607502546683265431089425512982463939984946927840791359409575215502934194962893250000720007244929944417071380469269864143712105257926944448950162210009597510918216777062454334651599831668938996475357455942363542995865519058862919698837908447481508660430319392476178529081767024892052950204247951625655051476480230044800417942467541466273811335776375955179874548554382895302511179333709096763436577371899209943210663067892299264402474863760841238256699691570334515204797055699456183676685929607766843799203148535477886681762380337271485606260052643328760955247965598730947021292086654034413147168360684993499618297888325248108739347724953342488003970664617269512299438749417988642825813977632880601123611119526484500208578330130658902468762226080198964469788230830958848309567672245145363799342977723252408755100995128235723096653174913389646483173579995029567825712040911241842768948828527227549537386878459088488342532736158467730087464183950855182582782770201517166268207368196247666395230596494949553979715904848742721402889084227738880010259989464831025840114386670094190927893856293492987524316652409261396664598567352551506252050728101891624015087398782025842396289895692394166478597391818658668558133101250781495788235253592827969319169844327789911064401960896364515514324535119101205463883340426532567480389554893431999488274754302362499625389763486746654906666743171099199973701229910419860742210787210480997869264268690965283809687218628768412424073713355866245336688605788399838455884479342703912616226519174951859122959558101628109304170407136330160)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766318296183813880994993397570853230666333497544944173,766339853645196723994150206545298785636557435518069328,1747931053441057665849966451162366527594287079917699236041552329576289359505213171838139279989,18821502205640116166998352919929859877346420355591786779409698317622202827252716317308,2297546655961928243041791127921125474468615090764098327847434494143498609195297529,28272154977407939226414227143235182523818020141815753902891680835451497471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 181852837592925951768514511455691156750237409722844543441994619960825090755322680602034887726519288915413942891617388750549466771103798752501947234082719801539607694941094121372167570757754406196394345447825693407755779918571320369899498577456156753706161191706783543107284019037879328916790772105653804961487914533228250183945552426728324848644609421469865327921411251812150866853593939085471029324075916862530419056655669884568342944384612848508673433695815874265436921404931520527183365150959081613418838608906850987351699804076873584466703462017330533138219411356335274934436359495634157118445712632028959086253087786013836634648926602376512597612807456572506380178974107551708411378219196642195936431033242004329989456294098312723008886308278676635194467016775334699415519779895243675607220860164395216525313169798152990747878169351949211201667777119299577706457365440285015609565591355812717677509708489454596551897747745515024486996644411100258591196447496591502577493479122327956159608345249424973766561299881151474653594830621120760983844958544381640465213976025434052534953725969614027085147281355956589813059143545200868142491118478865732172541183895015006241845421412862354215646976985855449380273528640088561601326162972615320083547710501016220863664368226957649064355393215143734054219863681505447713720627412635083061651305972339330182504095918658343301100083599567993159796461280997974812207515732538839820574979518652576597277700278882379250715324322860341032585587482031529648115325562158517862697162607015747860048812152252880702844602632911870089448685443754504955239699540833902682438120604679727720966432026767040431698141266399834483771703911704471796986825116559675496367295630611093809902401613090035905666709098562445975403868851240089239067038418605701098557694436321716056488375319847626129237890514022088487299695643288358024347514243673895604030580302182187682849728944196819039954779023417569372221375064193460868903058934856209034305405258302995586226205034984298241102235374553903878353988366331807636417724103334809986119525139203647659334650992973387577472163525561442149066200529922784297660638127974179328780198202399616516087823469155690959550713936590429175971667158843848103869723666993728594408189782490906723851689253973553862494077802705226756047349907068298251251618077960414148607314294754331740607920467067945857485310005320348882910377411048246192407348830238689654759274285026944488412514718611656212728499673402533987692427325810479260694210857224401504527675003977008184326772315215953903363105124512413843943680771861349432941710532364450161601895307900515548964020578643085293431591418032621124511416448745752781110832397561693667294970567512486821389436590297021916752866019305055758162183416088034278545104)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [170159764376221824788152881170965867979,421296175129659847767191776908220715861870286720425619487099989455,766329623133735407673722780749047493518188835727748560,51427755732176929784183708687682802547909123584970867376139729,28272963881132700361132476497594962444846540425553710551234853712958860754,766340221295494410478202876826549782659041347826363859,421292559249266218405126957883157613455110522367523067252710845908,11419032457229701891466876531214672819381022165,6277847120231277195880732042376946207754171157438562315734,2535602256783293007496530374103,2535607092486643523608340868568,372367600248345565317443033,372361697308260779380485594,4090296557361977900505666104795,3109852876490368361157455424988,3763488853160561473494902549981,8763031037006178150937935151017438,7493741923562440254588405690174241542358969823,138850149277464320454824381535162690516031568489952,152003664029781983803677643153738128294788669287905,37045295853128239033826,36454927985175495454179,37045007622752087322084,37340731988683743571429,36750364120730999991782,36454639754799343742439,233350872963457267803631080,288967363623833796896632297,288967953919644155602284010,272041222350241805456649707,272041222278184211418721772,288959099356295622716304877,2535588957566367664831682850286,20771663611646397740450655239417327,20771663611648759500152842365447664,20771663611648758923692090062024177,170160494612305497223157470698293964274,2278081713507107674048165064179,766318296183813880994993377650168557506043916580040180,766318296183813880994993377679182186880980258678091253,766318296183813880994993377640496265361280758516002294,766318296183813880994993377650168557542085907738537463,766318296183813880994993377684018480455249134082698744,766318296183813880994993377727540400365290127663312377,766318296183813880994993377638077528278335959960366586,766318296183813880994993377691271149785095186000948731,766318296183813880994993377691277348647737280332836348,766318296183813880994993377645331968639739275751566845,766318296183813880994993377638077233040343397581958654,421287938615798044598314559626443991633947413414738197682932461055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 898215058818987696788964126271006184587173000816200056980568652434334981901600830808886331625278977030032932791774204168890355726692290962580041873056039526354631692306146040431690445072152503543824500167023637006546142280618916505862479935860789819477003606862771346569282533393403055231381498050811663924779696246239796407953663797286988331208781410327645776680699748691114410359494459116387835150376907580590302563891177816787167750956317370532367958863660815078954071484925897119428233120806090086260859361219118286393217045475595721490034793567709987372899428086639102110278910898434621220240669183087545241892254662783725762679956332901657706523540590384396555367034899339302949585764711684143358999007365935795680909883987056911284369479252563689912901522440228276008048816719420841985174644609973147228067688284370554776210449727280458762668964734998864462188909833896788987548469906269749218798770477243012921331033399156574260469844073628023663573999698245547096891840488200026437347706287872561255395799368228901061367065606195525250118926172533225917443432440898263854522250735680053025855791139814221588479974948144407051970719183442922500508412965038206127100527184526419841567709435843431560795785940657928182806538125903417527261048998753467273918808219567458488183886113932573542013342873065440830986173130044625700254999322219607595766194169165416043884267143238391483861099155937865317770794346893055744617742575191696681600606640646770938686649785299590581252050530627529743933627557312489519387863188661097685380630034130954768251590257434949351119049511129029670579885413794231972810245037214168592859353178506808834955293802853579636261823588389384016054882694418506122551624342110163791506797576560881790520121757744026719319486030696140280139934572049997960126161912908116580947314753356449606551907537744207634383453617753197414346115535601373449681423409373662748478685639106703345342917908907715568346884263344999289363623312619802023318683086776113448589969585875516053899288153416156114292452740381247865050951102923617447326286449998530022966559228753439937167951482414058774828897808746930573603864668969984162282406979399778705512141941702215708031963517838673312569036394204397950899945332717347307758613447496153832994692047768497227061812753927057733151888526460462599790763288330194828230345701943671780476521174283130476085937086550072443765237741570998096317251989064362991735231354216153161166875234485604108282467036255457852279541209247817663625531381306997708515811504658276981498817322221927645995470684367744562323507733472052662223366039417025716236408852122930194236581221141466986612865421678291483322908033933411921185718960203845209471030718438159531670572321073552773179909483327304314416250543113693496645815016326285686184643056133873610496924874333201304474688507485262269003939897112215694008038967862449400645955867021387138033309895945320829888367586780355363709738221014607650133159381175368)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [62275126894518210980564142063970335432736979193286969564900864,421287938615798044598314559625778484595963360139523178331860774402,76737569292849123460441800895040858351518290865805060067307014,1897312203365792466065697527893818840347057226544541621852247657355145022805257737,231605493574925838142785342759379493899860809854667826336214984818730614763025,516739857749178008521401328518271956025476445271025352924000955922,1393948789769840799804838346162281798446621,496993803061323536015541698327585291428805028158605748292970655268,11419228485796239732693068794483383505580731954,170161711487513546447494855833288978004,170161468098606767321922552867943886446,170159764376227863809296548362083118717,20771663610439833104077460887318142,2535607092486733595600888278678,3451286241042503948345234393374823075344344326187602950032381124554418,15659753533198126341120238745300659,1393964740505710964033774294666759399288516,51428221631767593365427980025579782119232497890971508530228949,111667889831108095023452941634102243032,11419032457229701891466876532421655113044864958,102812666535747285068836737142814938019412059642851567837300150471606806459465965776975606664378691526,231605493574925838142785342759744780378465884172390540529025615934946630217687,11419032457229701891466876532295554323478491132,151991253585691529619404781543118571485500188771534897570831020139756384759807]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7290776439965533410152230161628059636605274102314804130092472092655208210995990904263517190735689261070618890472067933966508423932213018574324015649717909871166634245865608736420961437201473801534449822383055898526056027564833026351688196935623975925836832989655791373226588196813024007585570934104076766382668475907633788516318409193297075126519463465609797095133457209991071375295503502421668226481524030345277530134587501088202322996971816275278113339329142080887533644463596287420516540204982198937249102774545409441267946102587363993263111768591059176805779193030025595871650553568244193982103496979311344980500193019891127749333297124667103478197645588294162684683401370462976468417853692766322203764254122111238462276248549416943866206844533105064914394086212457500917690677693694927580617552748123886424851076314358807926558387176354845241877422041002745913715331544714813512600451363252701226156433943705286505590438092490080087476033707455556659697140873989751028396377233500162328234396677085112997559112500686126577232546963013268778933078352308582970368065858913507811261299792913105636170767350835555140106922842079759181061539455426824779231829092461301075644971749015768639470806834517532411822896579346595723013240961455437871945846179777438122337947064399903057821368302085126654906597488163941867635952305719776508763558439452205108907842957942819306690038259158905963871209050652841655390990925931960483991304952867498306737000324810160524511682936044283867537642602682886536782601517903115440075996749412299993067246030087260882083089590152871789621918709528612283510754386671905817179824327940901309396839849333513589064363143100591609946502373351462698232432899331087163614088324627271781839168789453699559902445033955963023088856850890199893572618188871759080555331801716250287710392957249106944949757296188273792037902369594037530098732379699960511379563928655710043625839454807035565079543128748624395024077218279333541733106204354416422127769663606793982247769407719825408874998972708480241538764385461600012980249831525140466761499784390782903965448913089393787208587201374885216480208939734656274613181265984839780364434572836706545334462117287448525064981544383571847441037432659342898309882256683510230114959445050819876641927014395828279608354607668719028400663189435164516769763888232208063883059664987099236885468215597088608101376394651973313502400893739042163455823877853790284256458185570222455755211642384042568295144974880399104041526474510729735458196014207349649874491708657976617286554495271596998227202683964294115534204770536784838856801900582234766972244814308092790594561392901048725801028434239530621280717207034689255071183547766135908466343912944830670916113720635516112471602447598643257375634755340368298895385540082481069023459196691686724232691419660606363769403487516869790207448851837377831559553724219269611863691653147147584639540312141343888732310736093187640956511510767010478670799290826748723026550237172382166332772426257333544473170800076848609002551463626448576915421315479243585646606773847111510)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393924860501672594173202701564291115659439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 176 s16 12288 (Replay.Compact.unpack 176 12288 1422130828014927950400801504035413557116236537654273293121794074624726684394524017856740798567865400483892052563799264388043066030915608816373908850242670105373047692166952624348852955083356592049607063333018757167778734514326956158226898991247504839422080724743494493521779077646980296212912388340857117392267007753830889333191646527508263869132357913713994372312155553448808380328802127086811862512077705836770511721096455703617292437225146155452277869448347163921955208089285906263135661055609228757478772530850124002656608328495271315186495680796209548309807954369167826896865253269547756103597314141888737713999189544840787427342175283612386372004653391281230306391381061415237582647218978903619720494714811260712092242005503606239775961588315805437353472165277012860692917571062032269116908964687319021302135010084510207286304548907183155990108361028480718830051082103994389391546158113690382513961270404400337964239247114105369496818868729928)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436230931046108122573545799381848045984789985349130728243200 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12463
  rw [show get s17 12463 = 115792089237316195436230931046108122573545799381848045984789985349130728243200 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436230931046108122573545799381848045984789985349130728243200 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436230931046108122573545799381848045984789985349130728243200 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436230931046108122573545799381848045984789985349130728243200 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436230931046108122573545799381848045984789985349130728243200 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
