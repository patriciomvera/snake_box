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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 37933755179011) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 84122371432581) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 112710479126669) (.fork (leaf 7527046280383705464964) (leaf 7600770206283894702214)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 114908697059469))) (.fork (leaf 114910844559501) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 12645793161219) (leaf 83023128322179))) (.fork (leaf 85222285795459) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (.fork (leaf 46732801122323) (leaf 29138736029701))) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 7822230218758660702340) (leaf 1237015))) (.fork (leaf 17044108140563) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 87421443301523))) (.fork (leaf 118208171548823) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 119309428007061) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (leaf 1286173) (.fork (leaf 121508719730837) (leaf 6936696433977169445004)))) (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 18144022437905)))) (.fork (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53328528744465))) (.fork (leaf 88521357631641) (.fork (leaf 106113677910173) (leaf 123705863954589)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 123705863938201)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 21442960056323) (leaf 87650737709102135901454371))))) (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 98417767637123) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528357404707)))) (.fork (.fork (leaf 55528894275619) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528894275589) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)))))))
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 30239724199971))) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 8486322024707362447494)))) (.fork (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 58827026571307))) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 90673421238059478307651620))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 97318524510351)))) (.fork (.fork (leaf 131403519221931) (.fork (leaf 131403519221927) (leaf 131403519221903))) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715618958) (leaf 1450033))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 132504104607889)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225610002467))))) (.fork (.fork (.fork (leaf 63225610002451) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 1515577) (leaf 31339772813337))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))) (.fork (leaf 136902151184537) (.fork (leaf 9150418326558640242840) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 106115557187741) (leaf 139101174472891))) (.fork (leaf 139100906021021) (.fork (leaf 139101174472861) (leaf 34638307647519)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 106115691389105) (.fork (leaf 106115557171377) (leaf 106115288670369))) (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))))) (.fork (.fork (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711))) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 128106595147913)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))) (.fork (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 53331750363153))) (.fork (leaf 62128917192721) (.fork (leaf 123709085556937) (leaf 132506252353741)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855378520966094717072)))) (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (leaf 122609976631495) (.fork (leaf 122609976533143) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))))
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 52233044189259) (leaf 51133398278219))))) (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (leaf 138003676356811) (.fork (leaf 122610245001371) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517)))) (.fork (.fork (leaf 139103053766813) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911)))) (.fork (.fork (leaf 69825498701915) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418591) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))) (.fork (.fork (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 56631493189671)))) (.fork (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 135805726941383))) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 8855486620552901755048))) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (leaf 139104127590605) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 62129856929839))) (.fork (leaf 69826572574767) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 1974385))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107185) (leaf 132507192074417))) (.fork (leaf 132506789224625) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))) (.fork (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315731) (leaf 16846315699)))))))
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775325369) (leaf 136904835801273)))) (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))) (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023743073) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 3162371)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))) (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3178765) (.fork (leaf 3178773) (leaf 3490073))) (.fork (leaf 3408159) (.fork (leaf 3359011) (leaf 3211559)))) (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3375413))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))))) (.fork (.fork (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031))) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3506487)))) (.fork (.fork (leaf 3522871) (.fork (leaf 3227973) (leaf 3162439))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))))) (.fork (.fork (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))) (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3359063))) (.fork (leaf 3178841) (.fork (leaf 3178845) (leaf 3318163)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3309929))) (.fork (leaf 3457387) (.fork (leaf 3244399) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3391859) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 67) (leaf 195))) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 15033491552)))) (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 16912572540) (leaf 92368640737296)))))))
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 100065759117336)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 92369580261406) (leaf 100066161770526))))) (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 138549069316126))) (.fork (leaf 139648580960286) (.fork (leaf 95668786282536) (leaf 100066832859176)))) (.fork (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩,⟨(m.upC 7 1 [5, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [9, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)),⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 36, 60] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 42 0 (by decide))⟩⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,151736094461966,310099059052560,327691245096977,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648986,332092513292315,340889143185436,85771840229405,376077273894942,393671070552095,19596021792,23354118177,27649085474,57720213540,62015639589,57718050854,62013018151,160547220000809,230921334984746,459649822396459,512426380529708,477244156055597,512428528144430,512426378563631,398961164933269543421546545,58794086450,63089053747,55033827380,63089512501,63086891062,34536232497912903700536,204530908565561,204529834561594,239718501879867,459650896138300,521224621297725,486039175204926,450852653797439,521227842523200,486039173369921,521223545458754,25503961156,29798928454,32174977212080062009415,208931102888008,195736424386633,477245766996042,490440443531339,477245765029964,490439906529357,490439904563278,208932176760911,204533593116752,490441517404241,486042931925074,490440980271187,552014705430612,490440978436181,244119770468438,230925091967063,226525971714136,244119231500377,525629111111770,543222907768923,543220758188124,525630184984669,521231599505502,525629646016607,516831405510752,552017925083233,31947657314,33021399139,31410196580,33021464678,31947067495,31946543208,31945494633,33020809322,33020285035,33019236460,26577834093,26576785518,22281818223,3664450022650534889795930886256,66311590001,67385331826,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,274910391472256,266113224183937,266113223659650,266113222611075,274909317206148,274909316681861,274909315633286,257312835670151,257312834621576,257308539654281,556419732115594,547622564827275,547622564302988,556418657849485,556418657325198,538822176313487,279308438048912,266113761120401,266113760596114,266113759547539,279307900129428,279307899080853,261711418069142,261707123101847,560817778692248,547623101763737,547623101239450,560817241297051,560817240772764,279309511921821,274910928015518,274910927491231,279308974526624,279308974002337,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,552017925607593,552013630640298,3723878398533908715133967536300,290175846595386507745562798,2476109802223759500190707257519,311907879299243541086212279,23909610725211147210936,6174249145,10469216442,36780085436,38390698174,40538181824,44833149122,37853958342,38390829256,41612054730,45907022028,120960507809997,116561923903694,116561923379407,120959970414800,120959969890513,411265404080338,411265403556051,391706724319651455163306196,31289353326164871090389,33650536567599693697238,394124871286943072905269463,33945864629959086248152,191337842970841,200133935993050,472847183614171,481643276636380,468448598135005,226526510551262,235322603573471,222127925072096,508035851194593,516831944216802,503637265715427,516832481087716,516831405248741,2525699939344351588937154498790,2525699939344351588937154597095,101210296553,37635807919851809476843,2079965361398734984301899256045,111947714798,110876397807,114094936304,473913975381508598435877105,494455678061052546466844915,2525699944067294602927847411957,3723878398829110705291095970038,113021456631,82956423416,2981099858849717077200128315641,301056917940763964056211707,696978715322273208257674721511243397075198,291385511383846930658562304,20771653705709708026163038458679555,85080409585223917500413821525277937924,278084965896596592349352198,291386101679666085457367304,116242747659,102286266636,113023684877,110874038542,101210362127,113021522192,478750269027835068952154385,3723878398533872666537954611474,3070237586602510439716137668884,37783490022612003590424,2535609512110016986025940717852,267197401387339808018534685,37783417958417406103840,2535592580064073812629827588392,470287788290532664729211178,8600633083084023788327799076557101,470277161668759962972721454,67797605706495997883648211980384342322,680645826161727554313344698854611398824246,309521760077484981921517879,309521760077451992008266040,102823268665,461828407236833154376339771,10304702164991478401066422056653118,111948763455,309522645611327497235796289,309522645665370692764242242,10304702166201142054406405964435782,37783526058004213338440,3773395998924588214412358717771,111950074188,102284038477,2535609505025620494823520702800,83493556561,9817300338970708342938067867996500,3723878399419406515654096589141,2535609513438380752900200042839,34536232493505190302041,3773381483992360453135567819099,309522645665335495506235743,24339961177118580650671964993720672,309522645611292299977789794,3763492480381408740881655828835,302266581756288516842918244,2535609513438380717717438042469,309522645593277903078920551,555392668548685884668290331002590109765993,33650104160455031427435,75729922594317519256485578309858745209281148339661022053994879,101212262784,3070237586602492414317411733891,3723878398533908730519077163397,4159629665732441675994727584134,24989077542822864908519858592584071,70456386216624323759461067773664432523,372358007887384040822149517,115170382222,461828554846790351815905680,3783298311641415349487571767697,1938453072505124126963317885601132298506643,30506011840789780536677421177147797,479948568225676996370370967,479958604479581744309408153,70457359891139638563532955323616924060,115168022941,30830520495764186410572067213316511,116242682274,85080734143412216007620653001469497764,3080135061992547499192057729445,3773381483992360453135567294886,3060338910847023991884305273255,1938453072505124126963317885607733932200360,30830530399284500837764636974944682,2535607095586705433272448356779,3783299521304960605267365433773,114097164718,101209379247,2535573237251032055952574288304,3723878398533908688737902825906,309522350517419321306485172,3070244839271966393151471260087,2535602251470738844641315819961,3763492480676610742045980365242,28558900509164714133691705498046910,3783299521305122776637540635073,3783299521305122741453168021954,115169989059,3773381488715303467134850044357,5709671416650001142840271284790201343992959432,3733773447659456241663342318025,30506011840789780536677421714018763,3060318349957280364977865232844,2535607095586705459660727423437,302259497341767517109326286,3763604910925408868345191469519,22717170333585490824875045145940432,3723878398533818651929728487891,302259202175810550217937365,372366714822651027402133974,309522645737434884140306903,30506011840787714231125196656087512,96915919322,571731539559820266956078559138598772412891,309522350535497500080345564,34831632655246777520606,3050424501049698372594478256608,111949287905,2535573241236033231813224600034,680645824944624516937202231289189549871595,696981372074324490308988527741520248082929,10385851611652834860714722671235576,30830530401702795198825277953577465,489630011036498777707057659,3723878399124258614864468775422,3783299521305122770042350178815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 18290997493703323956145807554344616390289613413301395086306600942568138446716121439733643842923219522343374889961537285625736123921577009757935419099856911537233945705914619946881072880253790821378845052553683009922353426363865418865912122281507838034196512102343574220324863260684445056417846299857457599514973491487793933124889417525706429439617705267106021502316260601624332116342367393643758572080842666708881456808065603095878225172151016912513576922345214075726785283211987642155483656756061464063169245889637585732479256834425933477013841231893855195703167004072775669321595632850295944214157753650642973348893151197398659078751301625977843201944869481481096061792306716907659684911532982371798582158858170837305485650548493809410337692416608864418509036885960263692156307703871440301011260614796868740693902304700750333323214171668015059807094350216125444368689729377757090776603083054871836224728448632067306261167970765182890308771362301436951880301479852527426930992135030206949977348301900910047628540508631046089416073726223158047528153940138379137250982191563489237066972033388394980696636343780694410080348755333084075710131914684020775249824637179898819541373833049402940527074719790633576285833273686557734875227742381056722994630529636169819473303482113823912214883567239077278143008038391052887242781258404484927942333882613292956525391808645755120351582248646873132631356847041675487185576245606763729149707018003196458823090408193664671215542642500020064323408212994622232459889479622644900933737154650599895199979689358849767276207247546305131851263911354992008511549605568337009131802219803634620064027858256825398375355072905299255185213542444702464431500445684895355996893129874350391754431826214370495564023413014931325783938362857216097336001722498637909426027542840243401927666300630817233420477399410090654501219387904526165010878427563753857377586477974955127179821630543586752867607473074042923213111537226482610267186396956476868484761663305035894482320697086948034571682061910145489738841208580993084845544980086358244930320691646310867613054167320512367132782201501015271999656557882312300833754196736195692316449600897643061243862258039710373229227827260201290549193244617057966613939786842424366910986577759157979444140743280209066363063622284339326149133614607308861965226220488340005952840066228164932741673281352161949024832751081567024780872337620585618083786671190589933840602065349979350401479712064839193175417446735357646749991165950101870546472986200663726144868524389284865442493898793948652420734103724299128899095172044266793478713694812102969386685798557934600533234721563589968571147824783625368563095140444476067426549421050739849948282608781159977283547556981286014857179856882800581821340550564490214570722309528799419779786285396671258247329768743023758562529195546005195205356844042957658789066043729186660075939851024974313820749378733712358326238936146498391705056353494876349556930301690012413342862674283242939708844167586837502635574961575590357898414772838704245870682034914995436569763542366149029861729696543585739939302068975332285361564531611377948963757938057165161358358274091345252677512306742746006606609911882592464198272097175075406637512196884436632427430679966802029134916904362734404581852134045870976278567816347299112253999909739690293048033572535859441873321274903916845914088671994855807279973711489820010302045167132905379800058773216298665493483886376262678410337473176721402577433092371375168747156297595274439502535801011300312649348840964860017691815831341559649353664620226435977283253440161281414605049375225270424128554749514651845778540444325403856514009247283194673982112861666855266602439662182329600495191601307299338175037179775430471477101525152859343767718336413760103072084266049643752457692335716537148763609478393955915120472365583826784264031295418340898945424655021701781162638269500641278334977264259037803460434360249845683912720600366593209139202288149658855042580779385162083439713122718739462742889938452049112694241598775528886589372972899103662519354324294427698919459922421330412650540395202770282890391709970492238057556778018659468639288198971974236807598285217706756929758250536929984543003192535303531176759656450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32470161148251430588929,29856974723800339718409370964759044,37192743583977506771462,3783299521304906568672933286407,114096771592,29856974733472189105270564448539147,2476109802223759500190170059276,2476113429001218344082526769678,3793203041324257920268679123471,32321614270791040504337,270826244341085788651360791,470287197922664710911758875,459410703171527897864081949,30507259758095331026126583596061216,1911606726310358863196350616098,374785156793719442012574244,2377097571032919162774279688743,2377133843235266624495679705640,308312538371269263399064105,278084522940468074709783082,2218658173032152630233998299691,2387030109256473972392024347180,2515764992124405432539136922158,170161387157173928150219454293667484207,3763492480381408751883483222578,33945288098829449794099,34535439789602838221364,29517817271173190390325,31584104809011551474230,29517817253581004345911,30108185121534821667384,31584104822205691007545,309522350517419322648662586,355439244338615427194229308,308303831273901288814711358,253902021312832249476518463,454574999821002981101965888,374785746963422407639732801,1257898213499540007081870234178,1198400920284492276967687262787,1257898213499503969488221246020,3763491271455336935668464652869,3723878398533908715125376586310,3763492480381408787059264885319,3723878398533872686328894493256,67796956609947007405797159546214552137,696981374102595161235098419262847787504202,493256788495342665231176267,493257378863210619048628812,4090296556919147956344774660688,4129915477421837873158001594964,113023029845,475112864947218479671546455,475123491568991181428036185,282920816586794549789332059,282920816586794547641848412,282920816586794543883752029,282920816586794551936815710,282920816586794546031235679,282920816586794546568106592,282920816586801150348759649,30255578934535570723426,34682797512225863111267,25680894517037350785638,24795270626727871910505,25680894486251025207916,37339633152164432024174,295012731564541987458781812,24795342688717003559545,3723878398533530386369204687482,3070237586602510439716138193531,3819512132756705919,2416735833167861145145346495104,2416739461273719756116578144897,2387034944959824488510545728131,2317670402008789161868189241988,85080734133505068915752721102109676167,37192960029468036305545,249913038346299138246847887147439755916,155537688445777277236064237862169875086,295011698492852656843920016,2179007819572222628763344966289,696978715322273227600782983254887592301203,308309292086678227889590932,2476109802223759500195002421909,264782796933714012697236120,308303831273901288814613145,34978161647371867460250,2060145019929785945975989375643,2535573240645593299669373325984,277154422952952319775224271699651990180,2535534551182082530044854178470,309522645611320888891642537,2535573237251068093545686012587,279811905220486822755186768686405522093,1393961414839543386097941599321532872430256,295009337021325854985065137,2218658173032206673429526745778,2416730996874286876257057116851,291384330143556117121471158,2535534551182082510253644616375,304682365432396758633714360,299849025048558531348533948,2218658173474874488003027538621,37192005138780329480895,309522349868841601067815618,277153449228916991009307096971806905030,275659880251032605258060487,286549955535124646797251273,37783490024808610927307,309522350535433726526886604,305890702469599640033039053,95841587918,3060328028448395935792596390607,317309547632615659758158690172641915485339541842367189,4040787420632753455921579234018,380168002392596665094567311982422365111180523290694379,4107742508908417774,2535609509748491449034037269235,297430878459809005101585140,295012731672674566862410485,1328615238961551985237876870321291205546743,2297893588806168727225953850104,36455018197933184127740,34831632655242214118142,277154422952952319775224271699652514560,309522645611320887280112385,2179001774795568621825156584194,276876482834883922386096903,309522645683378491520422664,3783299521305176813237878625033,28042438110221288936203,680641837260320210849177688211651086848782,2535609511666448367955760550672,227305653569578170133058321,309522645467177111901934354,2228556849082877147605302121236,3733781917667420008022474756886,10142403264407387126731452154549015,2476152119645536931389383807768,37192905966481298559772,5665069925587676673362733793092482113867027250,3783299521305176784648696468275,1393965406093581490570422784974870319207227,2535573237251068091348810634045,309518217906306064357266239,1393965405119936693077053500644861850948418,24339961226686310250395827815453508,2535573237251068091346663150405,3763604910925408868330158854982,9367738265731277411833979673708073549715410738048250155848,35421784130496021435210,301058541308287839143498572,2515764992124459475734665368398,309522645232919560387007314,461828407020607583086941011,3763492480676610735434146157396,3050356800613450082206221505365,3050424501049698372593137062743,2218658173032098587038469854040,3050424501049698372587767829339,18243686561005654557808087485114705637470835552,80427868191265314913304215336900891493,309521760167550372834743143,3763488853161210035830299431785,555407955725550533873889756378362844353387,3070244848864273304883368334188,2278081712621087464774601806701,1393949454384046702456116168666933955400558,261155133526676654541411184,696982703330798934589699265315005591982961,32617663014660034663282,374785156793719442013098868,2227012519653604516969650643044061765899125,10142413177601617588666006243119993,299849025120701881922098043,295009779797257610433041277,374183153098463745821511475211967241250153042697917313,85080896432393560500852723380489982850,309522645683402684265075587,3050435381382074904257051628420,3050435381382074908655903445893,10385851615279612319558610195354506,309522350535497504375313291,170161711735163211439886776132865102734,305895129976429699126924175,1663987281658921707677504770961,44214974365898902536844484252674918008472383722387,2535609513438380704522493203348,74445287386268799915788224592718533525,2416735833167915194939288621974,2535609513438380717724418380695,309520579395827449620632473,3050406367162404153156858975130,3050387024349290319090063020955,2535609512847994848568916415388,1938474340153056681988588876679491552416670,10304612959555172107361790160671647,479958309151519384916857760,2535592584787088910602568504227,155537363828188413600471696454991483813,302264220284781517201019814,2476144861367676229619079418792,2476113429296366249257584202665,36159095574643086365612,36601619197035313533873,166172485720110228386743467371007906740,17687925161664587275744380991050678,74445774203715786664649797383481398200,3723878398533872664338930373562,309522350427347330101253052,2505882025615091074130676814782,3070196483124643542324197757888,24989077542822274594695097619354562,10385792160306032874741118528525255,19554610058014967276708547072889800,2069166696128345225447508863867476994954185,33507511276721658901699567054590922,2535609513438380711118757663691,1355847134777367443422545482879348780569548,13630789516704225927292148277973966,1274166737914488045995417130778059708044240,2317695794468569520117130728402,696981374021623979145520266242244528083928,30506011840789780536712614140744665,24339961177119318538453712347698140,4209140012420629508509377401823,3723878398533818590357076349921,3723878398533872664346716017635,205375867702510262222590531748359705576,247857539806734889492550634,1862054061462415769924861596652,5709682301696517132684382637595283649372754930,35422018535405181604852,3050406367162404153155515978741,83084944741267384262372136243547476987,309522350157142350796526588,37635411574486292730877,309522645467177113512547326,20284796636178777834591766963295231]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 100148375362016989908586305631685690243799129838041112481259543709100745096552412392941981212227420290514630627022565673930756661504955174355266698868774995911265716205342560684484331545878242380276149937166886017026522139594764475807564528472917663961564544735189758009749988684872925416857168293908101195140228071084576511825709167011425168264205931754600979525672299970013913135694123882781431722656876123555224644095259809918203882187735160472404835055025040026297865567827675717302277268158799504987782802191575735316187782441130439420959087192672508368480377458485063840471822215543974387717838317246398251020903077297133740859982337649364962574248031049901770585516460452975895259184244389598086565931966113882513060451398982436378548548204298578980748741919754901813618921395182974288759214781583787988205352200071108986756451749341526058994690020618070269641443559560857133102149929782503041895982409418582128271002383588941450414107479447814302366959481038310352765382616129951042979118472219722480644313417375187480035624465184753949149507837598394332237687416762057442791230953406791625021956001134018246194449447327858673588861011752404382584299692580822997896758198266212254615488258614564449528203853510048308325981940879854207902831394930287073836013087908993405144345822509838652813680705031500102862258953245798785134887332871165873089358186190064437776891372227160454683827832393566141290466083937735526633801783443531093704808244776545885818185109832578902353032309187228287253246915082484450316214437165118770899827141266639196441315516851161918671736967204811195765180984884018015111509823030999698004268212190846242815149460938396019662192582171364839001460899998157173346201660919913842278545300737230671944642562240196179292635148933736513980918107699734431058119578492058307912946860885700095936107663098998483449325616237150851423612298832389156705902161261398093156108650135243763637427513016417975296682147748312305796215317601297163023470112135663884968967999941813049817237830061576120343872042326885194208616866407456174253692561548087120129211494794150652879296942260137717592710322764633372299019039736552336615020529783041294881165257262440812546160633655042594766026978792240995015994543796714700266909844564643144178750245741395744473929682104445563815241137344560941701814663940920906709629837572236328355956709482103837068011008480684270819026555325346144873959138449646274576774002306546704370097056588004244234491542983926815390242162493887676465880781196574905205817288255258699911977730500787613707845053158019105560888079076444771859396727695541134230830171109458437909954153212893328744554029524693427359342988918120354437802231919602013183325904685060915755977544833384527490416172035704828378788790818027076837778094860300307499902773162933486993601590556380487490574077630949966563178045760779147618540026490315462972086845679620567550842166594092749769466426687673398596790525626235773311775870766212926693255514929057165389957173969365536435202120497780608382576850224640906282706699955000152883070468579744583608359630158457567061783409732230713563932969581754909132932324293005404640230336511624856193494022036519112758730103737466723355223856320045050869709595192248687426120021049521482178107355828555019481081412982302592482948072175123952351401552114957370899186979106525823183041762830776766919605249987222232542027315508509982479319123337667687139002915067268814344789531399130723153618071201976244453050822212178814245718387360671875877050378606600420926464598768362453686600125675103267238187784728453505471710979834711697056442379528770783324784638314365197486395574625736427196303897751746719761818679254724788367228636094913797992015460948869915797468390716670036106091075190688207304659190453185731021158898907871302960647899067153445308994566914042243716124125619793483673534647348566443580269490673004887125121554617275858459247342042010826293379738)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2387032527107626828292907340801,276876482798848542256010243,459410555597586292834472964,2535607091896852204378498438149,272041074776381591135360006,272040630973543352835118087,309522645611327484350403592,309522645521233511772427273,513811036672437910421017610,454574999820965605759783948,411053227052551430178739215,1238086335987229865071686882320,170161792736032894879019378615631746065,3723878398533908750318340183060,1238086335986941628096317264920,33832327020622881016240913838642202,33832128924828120053757393903424539,25070296340730316931745904729920540,10142205168611741242949953351455773,236630168396478300087043061359214990367,2169128477774349893546155840552,309522350283243140362933293,372373504827760416759911471,2228561688032782552100571255856,2535602256193645803446979040305,1393964742534457030535913208827897305109555,2535607095586705494857716995124,1677063049808832362911214730312141564548150,3070244840157428127491186431031,305895277099907959672280121,430393531643407235837727803,155537363630074483623923312809081050173,309522350085058365258306623,2416740668871193653455987446848,31288920899224704029762,265992165457110434103039046,309522645611292308568740939,309522350535486500937536589,3763492480381246611295070229582,3763488851832612105955277444175,309522350283243135798514771,1197934844983480790348695737090046016689241,249913038346299138246847882733287085146,5709682301696517132684382194459074923416294492,20203696714369596246749858442810463,291385954105731089848112226,227305653569578170133156969,304684285785520993186747498,85080734143383198392956350007671034988,279811905220486822755186775288039216238,3842681952546502449131768648815,10385792160302638583755159471166578,309521760167611957567558774,1951220803582507877129393443959,3050387024349290323488914838649,309513494963272268764451963,1257898213499792219662293144703,309522350427345129734837377,126290777820636013886199177167057982597,696982703574227486886433140666165929940102,261155133526676654537741447,309522350283199155333403784,170161711735163211439886776133401973899,461828554846766162560095373,2535607095586795531653274834062,4090275999424091667344141685904,3723878398533872686337485444243,295010370147117773816501397,305892768649057673128711319,2535609505025620477231066158232,1393961414839543386097941599321532872496283,1393961414839523571803462895584387024262300,914746799889189085788320324952079732970653,914746799240092536797842239712468429575326,75731075045930027171175509669228894928801967824826248154256543,3892286588954501474704605451424,4040839403409636916887861597345,3921997159638240410497545671842,3852672517438259115103194715299,4050742913983030149891693352100,3931900670211633643501377426597,4119665323395141866926994967670210981923143610673255355558,502896506573474346670940203944431533044548187401163944,61388733837823509916709563585936353421202846586054,18243686595566799392792119281109381603924317383,61388733837823510241228125707876979307671086896328,7493605794662014926089875229474320819128341705,914749458669699214114196137807873013060810,4119722197000607715013058807292499498480263718474851947727,914749459643373729428114477731924622382288,2466267943766762339862671660264,3525799527258447132141183702249,7493709241166497477164406695743588637710947563,1383056430633753787703862456080774500455662,372361697218184384223155439,4040782583748739252703300097265,3070215825937757376390993777908,1285058431381535286321715261055730434970871,309522645611279106643563768,37192960000856573121786,37193104151254522696956,31436620943808122164478,33102556415706206766835301604398338,203121969962993007713326339,220049294332211507429119236,233350430457776687796884748,28559841361730819590242289916089613,4169533176896058677164711744783,30992789678531565876379096182625552,1393958760278249887178221021078019966637330,3783299521305122723869572928788,3763492480381156550302202991902,11419293827322010605549227276090357240441345314,2535592584787088897419703751971,28484637436072520848683,37635303532075701671214,921953237446683983492639817489986156980167635290494262,309522645665370691153433911,20771653705709708188312407660303672,2535609513881066546688106075449,2535592584786602458078922708282,2535609513290716706329354671419,1267796893239991584389442704700,3723869934872273547237672097085,10142205125085246017967721440154942,10385851615280202633383372511417663,2227012523872751763698230002549306710758720,71786750255154611560057517348058436930,2466261898843615275038140536133,10304702135972683325216325318251847,61388733816029486156356954265499422029081680745801,1693415217237803623514300417198781477164363,93546855022530216277450441905949010832509315061075,31584104809011551573332,32026826666780580812117,37488252056408374023524,37488252021224001934695,51427927419573839715972545001485629968350206137166129614034281,2179007819572727036320462280043,1393966070707579352802705331609810727343470,2377097571032865119578751243631,25070296340731054747410672606909809,7493665687683042392767060768374501249753748850,155536227834967902260213001824129783156,309522350535431527503631733,309522350427358332196885879,2198846292567264617496987768184,170161873835935358592225137734024697214,299846662856510779992315265,170161873905285388971945809926000219523,217632033277260507711706500,1285060426521840917223159052494453521683849,3723878398533872721526152500619,286547594045645037872878988,2535534551182010454859167208845,2535573241235889101223127455118,309521760131525973862290834,147559724025512351499067132704340120980,696982703574227486887171208517129172653464,92815345738931340760986435399607329938581224691100,15416493386689754300513593473176991,308304569143664237196776865,81756933848534357692519516704634181029,147561914545556587245638548175702136236,20203617475326897377956381836187056,1393924860582802218079371382320021177111985,2535592584786602444881293972914,61387797015938465480965807025547766553805410407860,1393964742534457034162542931567615919003067,2535607095438212689176398960060,2535607087174017294361921754564,37783526007417282205126,10437859560849875397141091247223123542281557448,85080409535713575534448358878604596683,4119731183410049198585318980225650814966278724356340389334,76740610311775209225770364081886170601430212764613495932753367,10750249688639146553718824698355012744261146072,170161873905240657831284439499534669285,309522350535479910310221286,11330156148837457094285046129665929024265000429,760353909696782995623494455907834765293559507450074609,309522350427382513131165170,11419370057882630324262248054115569312860476917,85080409535702692103018822832827569656,2535602251470684737673576093178,2179031998826989091852338894331,37488324114027913451005,7493834482360409272043053588147297546044446207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3707620223219353261445175134838048367776744793468964298038166542712300324459426868897332024393645839228349131046034627732164629984695544031962763631376524641860388931096651957803379074348254144125368203840383388156824105784418924229839915047048867432416546358423189625286182278322363638163176450699666548681960574373076755400721502984004563455769988904451126248142562491090537355579420571779614073157458735856750250156461498957962648843210081202044898096632784319007781022174959264467988588807510112920762547288482620990991915990384190126357677127990643518922163949702346997692177638132592182701363827686034632058362322588308217612053103842763165514725592326879581600222883046145836274896118721517727475447741517122212833955030321375518940300600806771968118356789978162342802031323305625458246026442937222326850588275427571745818155003066307079434635551248501093577324688442554379889203174501213494265221073028263882072050567088511629735789907258476897664622198322316162919727200340700802496663887004218472379147657455033823176019322735176341755403384234761188062075484886749623251918381286143390350832750454908682711495541948560900786474363722944592543557207931235336975652769560066855513255175062730765754627227973262831755494922118597432701834966969473847291954634523491827698752677374297391722775644102551379376131786325825637818862890947053264600605200767179912518242211930675958834432486366494094701486207446616576620410674028506244359144271187370983564079645743452837235332385731494765740965566198481988752268873025500975013423061251515678691334048983610112427595321142361494949138523099322275078607393704977081749420160762210797253207938625969393351944413377476386010099242211202921730425272556290513205309742001301517738082120096039505044846873814106092462893071777553379952307413732772486017831433291618191408383221152469250683539192309415040191456654765350420394023607652040036881757183079269481345536799313609597304320503970696020901792267907686219365274220764209244402297504923738757227820396271896597278259562265828789808432659007267006927432511657055515705577357121256905330393612636495637513567942223402467236020812973771253552656551294195545036199705952621260704093072016021067959942436779473654751339332167838242964218481666700342483389857856709750851038402934409833595922381807670778405330696354561266637619179435878863495459484552007595416145871075991935818766424364903563858568966784959847960445173934257793498333234685814758959592167834268077254863785964851920976981158338191411325911260538645369063720885185108647350452478704167344451346599144058361901724759017946918433599917427553698561103539066495101857894620836128269437684027822527754500200379395943557922575003483231470113354071042547608214117551203310003247035134556544906337411244769930981966532339476963971679069400913998502346252346790375313032070776636868710691357432763985470428711168847362451444072425902519170663169477192208316955540899555371703486265283493539736219469794004321452388873563896113706836472390322976482103530959437373096047244331811044970864246160127515027541383999777999359547444105697765287430589906465224673945694290633983503737253921597398013232933365488348193654368728542506858282760059829900887393228801622800537547530044298778076922050027432115741480508384878568387597234434018599447701465404386595723150097819414626761326134821660177128722258306614945410988179646822407826834334642000911539998217299413336128484003242062367489891916851531194705392091192829232112856024774004382917507224631616647783409781445544891084515090425840755643726577037842578542733678100755252999549200767703507420694163377754151708811524652611698105772028108064846857995596870529546823195801992834711591443218537164820462145174450170365694779360734433685618700267077906637022595104513722160)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [170161873905246702460382512645408200304,766339853645202168512020941560714201395687397738682133,309522350157098365767030550,2535607088944868643863924447002,309522350373271147880814365,3723877189607710771740029982524,302259497341767516307953605,93544713895070235765631670392325869337492579424210,166173297392874088971662289904080099284,156867484299469968617625568094744483798,1110807937543766907211241732101860962342871,10225313145530185295268273125464844929575709548187312396259,7493540445160713680594480529688125082985175012,74445287366444833145047757908405852133,2535592584787088871020418602982,2535607095438789152135241963495,309522645665370679878850537,170161711735166838512799811759334758380,2535607095586705448666953324525,309518217960358054099687407,2535573237251014023961610459121,20771693316163154681712055216019442,11419293820008335585367133978158305989868394483,24989077542822274558659703529969652,696982703330798934589404045295049274857462,1557258402944038161592417555971553962432504,20284727257128865654763462301915131,2505855422015377411451396954108,22717259503954093588206726867982333,309522645611285704519555071]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 807784554441957118803020807040442650322822836205644058307114072394305239624650525833262208429641774165418296667115867612880386095565843855546618922252680911620509246745599759937518314006512231964279489849164156893026372066674958459060056346011267263136189662649948109190357778334871318941725146187800106393377205282579534718207471453795803523500835528078787411159147613633123418320341997519354357365242172079818740326395415739817817470894222317723563837987579810310072022131967212924673547475052773350928758669129864026147155186685477287207857616053324660616872729970235909455605969409313060775110415649007276969907777929959423389441565886515264977622131085193063457045516803371116785055515468952701564364410362072508948626083559328419505712450059080907630398150570650567723474029040478695323489597366854627221559513916223630837895703205862664003879573780061206899656702131016334934823512383688581730611064975390795978523336240645732751539161335943119763990211295492943926115562026160814080496149077537494533194444008380568920457523062037471058412129698419365091136593663400271653062850780418481095906575116836536108278273312061719746024178902967231141823095465227199454111597018079382491831748347358235243943764787359953713202410193036101757750704059393191795834407043401676209377287553214584994740709026990118877003939345458017831957666995317603151652396791309992908632685480303255091385429107139250020555291599523975343756197596046379910019175385967098526851241012087155298140616730961083376651295840521098472857067156493427204494638284041335922074190238094262191847062835634250523004606990532210362838669867371313025270127874940105812207425782423089297991167110806644150964974116989811074105625656042796705676546816557805065850798548271719336533027577743231865130564265942129545888350597699426949666474760266481125363413182857795640643847632266780102078240735457440459235074157023263843327583885161312112495091438358996636004457262825381505474032466404038229769300370036365207975418152791826862965164011145540250146951753161933622595549762298420372403208807153827527555427633558068826617966277486117269312615757655481246262713333427960822640657454692972726801340472736410772695749366458552959971666156203964205550607154565449204233024616534007302421672298475313756963751835082385323446736125714303970922586432940688885916882726964179850021562174767620947527954587386527361357528529405207928881679034235125262428163061887176938856135820716608167367636183300573099970323441614597481253856287151658226274189820711195431132537416968149921923891435400806394777399700817455097656867931071530834669984791977188365915334177316157341672670038395811578334166268004492090923654748902493880277589475276327800356505164512623389657252396510911337652163643725343509288039183896018925259292493857357454215361191181958003039822888513389692373544995595540682206828887245798439205899440859532189049907324176717075733015929687973780197389930505107146609015039722694)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309522645665328900048001024,10884043258167166261410153625189545310506031111,1257898209957062497617536915464,20771713123199060358900426298791947,2060145019929785963570591340556,295012731564574960190134288,33832327020622881016240913838118929,3773440730949900552486545692691,2337507670653596796545680414742,4120010747443595235205391849495,85080896155065975120181635654026565658,85080409565408413800796561580231366689,34156647478486546852604745595623458,295010370147117773814405157,2535602251470738844640778950694,10304702135973716342882254030084138,3723878398533530386368936187953,2535609509748077056282514593842,1257849846726135837503725017140,2535609513438434796097339103286,290177175950145438522710072,290168320431994189867554873,33650104151658129168442,217631442927400348351371323,34535439787401395214396,30107680711777067636797,494475453367069110094141509,479968343531693559997667398,37192960029468032145479,37192905966481294399563,271852114730560518029569092108069673037,166172485720110228386743445378624297039,34978161645170424453202,15416493386689754300491601089566805,20284727257128865654763457466505303,304684285785520993182586968,309521760167550375250663513,1393966071437864954076120879139223011334235,7601680779567872821753531470835184705769344668973558667401,13630789516704225927292148277975181,111663752279013594183406598375925225614,111663427582171182657481267800852011151,1128480956642777132558457697450082917389798696614336656,493266528736527943417993363,478759418901152393321519252,61387797048615543051446435951649986379897501194391,914763418403618185467746558785002298153113,914746801106202983025056790250848923654299,13630829135621776633729820454426780,61388644531378264786304480955914910678091122743456,13630829150130953333196330930280609,914763418078861924352334076277101100046499,4040839405623516472290869254308,61388778439313906410117708442398072206493681457318,111664320344970261942849468713617594535,111662454066114617965908082420999133353,18599736259657557118039846693925094977050548395,4119731183410049280263054953145054281516055917312542218426,914763418403618190304187743048457195067581,111663752338455275187744868016048707774,3451222059133400078620390374950450048615256253914420275117941857720537,5675490061373849994746273938273586151552022418898090583735558910810333,766318296228415371392054643853933522909793496805415138,2535609509748545437240830892272,6277844108440083149693769628679221122502496333009821899058,2228561688032782552100571355443,3050356800613450082207563684150,2099763938070932324591596902711,309522350427393520863942970,1393946130583821155288763442581584533559614,270824178864266266725849408,270826244899602522196089153,3783299521305050683868794788163,64474454409112588224182001187087489348,1677077012950285245508937429056385939937606,421287938640317968867262455951900990390900801940944908246974077258,309522350283243137140693323,26861197825991664900431,2466261898843615275029819038032,309522350517430316153346385,37783489987423336536402,265992165457110434102778195,309522350283216747520432468,276876482852898336198138197,2971207224918288568648252922200,137394892082911251868049577824541670222937360996699,2156281643761312293907824984062335365945697,3070244840157428127490381027690,2535602251470738842441755695467,93547211562161029392378130639611159832523335932268,23204037341696174039784774274161006,691536856231860154286297341609638661757296,3783298312084155221644640491889,309521759915375184396982644,1393956765706000319089577135077272340142461,14929656102436279525083733486213504,1361257753601830578986822043360527366166914,16994082604698738451984910333466970234805000616,309522350427382514473343402,85080409535702688561225941883231541677,1137460423014841195652739585847650241062290316059744688,2476144861367694263810945620401,277154422952948685914143639314405398962,499301269460948690666625459,20771653708129330714983746105252278,166172485977607801334936724269398661560,1361286997753582499129567998439486859254203,2109652950389792153916683852220,309521760077478384851753406,33945864616756353702337,308312538155138272394713540,309520579377813059704199622,36750364191111018453448,305893801954967172131592653,309521760077504773130820046,1677075682668208464557948565369922405439956,36454243479822439193047,34536232493505190304216,914749459643482672988455623413740319545817,20771693319792293485995137892096477,766340221563206829940380081576651560413579825017788896,20771653705711035615192017739717093,1393964742453297709366395416939119840074215,309522350283216752083868136,32912270382318639192553,305892768648958714129422831,301058098604442265301817840,2317690958323325808568800909809,10527225905097234493697298493610341609019546099,170161387157184810844229622547298392565,2535592584787124941598879160822,2317700629729882789376825760247,20771693319790522598564061775141370,170161711675719120701431542746545658364,282921554762881441159453181,20771693319792292909490402170771966,2466254644403037800099063536127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1622118237183592450201956787894994939456264346851850195431691151368055726042906780464926322380978985242833070390840946448830496102927265513577580609006985710290093636470010106761725936069570912883401274797203158453009843427518522667763620918326894359888049661479709705463519880851333658756208895089822644689088064317700492371168735510069340454957496214205206280287888350933319487911863787768726725388206966525123041775792833508688631760488811909319675908862330090936024134162794594979459802335450315665692737787079262143737002525348488592644185971514995740943487805270783790630348315377781387384080941236385511400718993842296369973486941210973202648729651663989925548080452212551131726503821663680406530571436508670684601921205553079449402516086308241901637838135378697699148101049007804905876944230374445116983903555331298823887785296838817122038519827924390395655911146724238671526589144427098950357414885904697543772797693817202247352093398439401255193484170210906566633683110912403778922147613604284829108140581691426726921841555860623333699003167501916190645012465505585799432564661859796032469809667963499641982880453008270528585756416125946140755885094893105286373494316824546099135912992659182809399537157535700903773902825223910121173983932211357886309876916249986453999152357071828889996930151442062277480305983150367301149855204077325331607385114968478205333270730026303441841589013698222661710126301443421302424392806835933632746580633013786738767980882107654926252431706144528989601863770786211675793661048468723034739084470054260949147608479084199773779598286537490611217338588318421404563923182838219229020424840907651902117503300141379498261104931870323172064168270373105994165274430978408928608493269673345054162946395701214292454120117299465168619253172855281346882996841138330680965232282388323450471831943338751275432695751492907581180365001369068361895008807025617762479076102388896836633380870620745001188255918371860410109438337231205894687036966120913276534250824710863414600292982977883156011766463012002811769554749174322084952748997417569236390680720891993632138726509037273317347161974029575838270782100844492828339537851273343001313215290721333290415628438077173459519616435261885592241558698262103216337447968277601922060989405593559726984977865895510839629586026017427212785223626374120324469641298188358809935695171757999336275964797786371181925579553413869996612810896138729716945022305440776176967356066263509854240162993868563962058132382235636340948336686305973472405996667046577470716189772608215939794490031423420748366978464690655369081674356857174286917907592207707479564326722196531820243235374944222047262928517452927550140944625811153684460160617625453869589682243522522263269832412873261308334405729360731654552179148835693975066514249462303649712356147749778772682387957851617875520424236681984848211086353293598565576079363754092181059325926515427408837950253541992837756175368554408156448705267849750802999719953365832300428738898082222765879495120276554005782762271042079422472693779752841848917964120538753324158268538538868913654353644708668936510512939788337584209156646016298850406957319030620749460463905216089773624945530093177391222575913721884295184592248804764636796596982445830395554562545710519907894029854942443367892439612721919622605355352751380332612140486054735829475574719574487865105981252435323943649582848322931023352579911521170575966150044569701565563203297118277410273521050668246994315225260152456211092884337016204541826316940289825795204425650330251860159655231402820192)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20771693301655011324289409445272066,301056475002731203686308356,13630957900730742111050651386780181,5675490061373849994750658844609900743973255543414456854878209579424280,20203726411631174452468219689310747,210377887072715337828145692,1393966071518964907317964451085212062063141,170161387176995479578258060524408543784,914762087633971100167206270869406571829810,255111833098654743228488255,270832296386511996796017216,2278081712621862116900958640706,2535592584787124941607737530947,291386101679666075253611077,170161873905243075830731841512727288398,11419337386788614214197956812252551509120064082,169496124023136533399024130918479829590,6277856101524927877939964213614106524920538429904450230873,302259497341767511475591771,1388514241758398520565484958865581285841503,282921849910707452722289249,7870416797987228882221728076175970,111663752378065727601112561519025068645,33507709397909322960942432741169766,30830500685095894941901859529300594,1361286996617747753074191723257927493229171,3050424504739119251528302041718,203123447504174285474503288,19148892559436278196847377619524217,76333676833485448137501685701662079710787820131040857995221636,17664259225692670311680809616591220108913023622,10385792183277394244725372342639239,205376111180572908448973145806877760143,2270475617633979135543969536739852451355289,146231631567330400150506112723549854363,9318638540931597531098306001391984717091457945559113013975,210377887631161691622087436,9318638542759589723884304807033061824523723366010975296279,28485141916205460659050,766338759660052608384182063930917363421827311863077858,2169128477774836288903786929123,84416120145513713441944645904632880100,167500902607653696791162609038919506922,3763492480381408793662777596908,170161711725256068037890063340198435821,1383056422114210692681132578857584654162926,20771653702080126247805205861374961,2535602258554702891317820922870,170160737813003072806054942884930788347,309513494963274468324973566,309520579323646692295220223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 289281276300569957940923968175247314678639985124253033752631951915523392165877267387137639173477221033675682119480382226428387450340900312906626334094558899157051583613772450767416974884851282026571240585988922553136656854988391907398215521804065249459795881324207942167776881443177081511504631372176204208675929949359062385075591228895605819265920999712922488375875895128106559982004375492832787803158019081929385913749870296578367386400590514619746773599632880508694296058222429821454255168191987001759327029963274527604646614755170359582396453853794294731815453825654312347895998843489074635389199770314946394420853538871193238365761808017739402126099932952261311746872701058350585966017993591557155785586122175810177988449488175343233440171807271796901397869679394059464631816276296533685661238276034445999149753178646989093967030380285190934687379775326841481175221303442145574011342114472675198513956173897791759194352030629175828471248792226230402902343130855312291417068413775542865880837895669794280586766483002114285905749641837507941587452418309971695358348262018581724220136419278784505344072392707808045291577464483952636075307407273697663204572865717242232818574048914989113442958383820288072292396453894385380686753628941989438663207901733369352512196403632451821153184546201210114475496494880559242245786016749193315007001682211794469849015348057225520752617388451309051562035757792663524485035611140089078116478748137197508744583488858128183583753537259796387558690833455091839699886233574920136676880313293366364116081094688105994061376498621057385364072958272807664519348471413000745945157187334491890525338383801574438962667549046736554914637799412728846630656749405993436268851134826944792294923500126603716974399966744302324726642929741909930097737220760131670026725119195215480364830115353660277381902797519792945006366954209700562458209237775234981250279537334676847563082000229408700885098551197047886999261551556074267133192012775216974058831023292913831522113677334110837245257474140781584966290089461151203983706080293973877531591883542271272401753548679857902347556332041961628014425163564269181639981924727480834630505426514776690428388911679976087715651257085061921970263375445889697850283693085720799950634109264113089519946630825767365455347413223484094947658838053495119883985001259853730932454184567243184596492174751444073848015169662079047934433738511550863526294384141447272907983350854180010026368833823308434575190076784612250649895491605641323627428621322288996070239790401057233563449361252309202318835704106036498590211993655334233528725658594737565334377583249705254344397811961546993270559531709169858247601762610256445382190780548003675647913802542131424235193240039574807198282981608203361778766456131651328964748952212006065256927697023914117271991921174909787566850449273874401993927163412888965087110793683601005938025513038719498805650543381893381706503582491589065190025419014362365710523287857072577929240698926854577465731573444024242172152502650143970784943190866578109380557062148967931883108422489062933196419866282151768428561115141344)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2208751026087516304783260130356,25151356591633120091309050243619967,282921259470781905940782279,77103986350752824675209187641657498847,51025776036784477815857594610058708657475027642427162597006690,93547211611202901652201207128255025624373708201348,10304702158946406833266715662982534,165508683385070857609307970518685851015,257525994920628925035191689,914764083017616094856842591297707904376202,272039156062703967096020363,286549955661304589926702476,214005550966275606895304077,2367224277700580879266473057678,281713662087026933195382159,20771544757314844211583039353134480,233348806928121008575749521,308311358410152487914053010,305893211623018050211814803,308311358338094893876125076,272039155990646373058092439,288968249103578128215973272,288967658807767769510321561,233348806801969641474497946,299847253152285948957171099,20203696699860567391509100359097756,170159439540721662544352604926680243613,170161873746790374627678517866699955615,170159439808130006262387355836394773920,1393964740505938745001002804637340838141345,20771693327044076849675096475049378,20771693272636364074648447434890659,1393966067137498898560642905845563995200932,2070082395627452599788505406885,305893211316773275550621094,766340221563206821964687578399090461022318379293482407,170159439827960020171019030526900313512,286549217611318491344018857,20771693319785208909381933630496170,414713152245263458153193380403469340813174785673541470344755551673,170156843362579414417588633142142705082,1393966072005861603018966852737654154599892,766340949771430166689209594324338738175606575460523477,281713514260802380607266263,20771713132870466915817459696442846,1393966069652577133504926309363778508463583,3451292815829364890484587944961598655804247703301458771161698475974143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 231240016214133757625846499359209379111562557942208774636731782879617597338493279093080299657718976330321587716100840920518384969479104112165859652328362220944639249184455706484402050769236186831983579944997568916345422662993576426705684386600016884287627615155286826550621394377291383776032899779118294307268605638676021263605811898920244111822847756341831478710532732825545844394851162337897672946918044387643463519445206962905589697372850918816746068680208197364452512462748530363092248690008782748214172217735339002505933670498391984159141613774145191503653692164191029776976273990958299442151921840682307159868946021169902149309143997711855490727226949985690131939135603312640698991034487712630068734086578049265997129656814705233883444556673169905690548154080280658137686197180289692972158190280644505740232778078732864286227556892232534410169648091864768860402433766739038396871371856801109073351618496274376693754181737230974946950371932219964248568833013015506352406209768653122335836306534563919093724820248376183836684692485507597808469296691030692907728695833507587869996368347290997978552779645624055222436478266833482127188680881577714862035966287614528437733162576824123459170087975728122033014736349005426813707586104770967438389642434069874451852650934921606567593859605735218428595098208688745005489392643868406065783826770052464182194814308142258681557392056934973847835041451477034856175566021761698489424242103096799301323252129957555517495060811709258013006565574368771294530065060603723884937797440506674110132460292613022554323225575563214973805533594456023867582139333239590723020036431712064444506788467704991600749611076338965703090066753115209420763747689948020641799606444354667205731793672231523774666571999424050930987306256872448053394013995754268728141642277375012893571378668619257792602975009546586445820822863301494615434957188482171997967541906460063200148938331554784353857083444770129409193395346832663940875952437446860575026912875782139650597336359637403314240636758992974333722350577993355471923059318646272477189226650261059484733393485507336006575151133193359121645398088500976121716378950496271404949368863535886257662731586821474809057853895702957476197069106327377938022219429915743721195704046710338410212634112665907971397438726747918842373361712452680665484715564348076838565595225465212299447133913724858715447428639822580397535115070822388177110906184886207881023215180510240784989859626994061365786782836192982523144770156971214039964035988759899124306483571599602529298478279952648884902743719288820463914528744616352619948506692941289923770872014277502688500313030539655918731426749954316063150330261242789843482547454227716304090684835290705087412009923650454598662291785307922751283302886758042513791846238192754487134170949641407015074163747920226818239559533424070092790069760020958885159835963054252051025289561930550429277253303227229665044611329380736172795930222539724676176835900464513567306591200120602997022519118537922796777347828487513600022105563636219394424936962484212229757062225995391979618437)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [80427462394501090957596725452319891036,3931900672130293233937608679008,91354424084325759378626543832651689670089045712484,13630829147713101513807685732310629,170156843332844672301025031319306116713,2535607092487310100336609599194,3723874771756359779454902050528,766329623133740852191593515764462907511907744019128038,146230739418619707641702171640172125939,766324142502600861305650251946342583462487800530870004,252694571394853303043235574,19148862829525142653518742075743992,374785746981441208491024123,372361697308262978403540732,372361697308260779380481789,111665294049203384749722662320558874368,51426750322304440094258884443299898413244494104205752001634049,3763488853160561473494902546178,33832327020623618813939668965531395,2156281643761312293906348830134900113022724,510157839519896177508134705477221955759638663196362241153562255111,37044431161999783894792,36750364120730999987979,233350873179630049917411085,288967953919644155602280209,288967953793451003301076756,20771663611646397740450655239413526,20771663611648758923692090062020376,914762088850866139437051468308990586527514,766318296228415371392054623933239403755530280886345500,766318296228415371392054624010611836838529256637341469,766318296228415371392054623923567701906577481527959327,766318296228415371392054623974342586330391909013167904,421287938640317973252168781342893117329446595368394655158117736226,2794063134611553568991397086952277091737718022766090563286366653186145985653514019,628634167647023012543292486621351273951265006966015866932913512228,7601944200991037152828793309289544161405156908179345153829,3451190793341484836881766656760999693402813011392451955532264330993446,510157839519896177508134705477221956403367483624759984101106949927,76737569292849488835851133620770409263055063271543355456364328,421287938640317973252168781360177057042891552451785281902899666729,3451190793341484836881766656897125933424860364446060657246222898732842,628634167647023012543292486621351273951250499856306592172383412011,3451190793341484836881766656902574438979652094311175130174080183738156,1897312203476220407614346548492774934143489633783759365406973842237745410386042669,421287938640317973252168781359512767801292851810461256590378147630,626988663089701806501137517438793842296835601774244566012834094895,3855693661341181808610635326225146758162373008911567299473239400292144,3451190793341484836881766656902570452837177350773551888045516857679666,4179213021346989486146639507269396280056978896783171448438007635156787,510157839519896177508134705477221469041230506662991882618745233204,2831143748896205841523969703703557541078656455004999035776010358830210097122844469,82964454214353076153576236728592117210785329219816258402524990,626988663089701806501137517438793923446285897877841130957089021762,137388647656470295922765449738494580190920844779347,20771663593507787809532370331377498,170161711170593642835519892450855624543,6277772279288630081645775980444899189878764724440045723488,1393962747799928434192147868963727958351713,93547256501278002086848278382035478183938048139110,51427853829844631180249876236896703429063131471990184582848365,6130724541997856611786098044368509635822485454865307017076,2535607092486733595600888274806,51428221700621494243152760323427520535469922748961274545315713,6277847113287717138196471378317928211367342400032459726745,3451289535868954748138300854080517880312555822652855621876972696903596,3451289533860282189821407656399376088404956032097154255393131804762033,6277679483068777150125435085861658504120171719564385853364,421295170793307355918356594444721333422386730459630406462434713536,1393964737909532847176631589447167011725257,1043083781021031266235179525048071103013236934036956531469266502433317658628585190753068916699,93547390191393049931541357093441748339352138948588,264782796933714012697173997,1355847134615118054397020451725040113950703,76333676920288049686563414305539396531461079353595954518564848,4799146983057668302977539871760578706029477312364506575111916094758897,51428221703614649596406449499908597734927911349442848528539634,3050387024349236269293706059763,2535607092486733595600888274932,1043058414621704213042100199191929143607671719341608755584634676264553491692882967669217206271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1050094926890931799337608980499995636768720754616340604479216628981424438680963328407895821520186133480018668478091545732458695379991572069293354721110516165216127584420190500805032048897262028399959053541607188811456340823357905622569273966588052985651055386938221718699448104939465407261887647303062339448027399913110246457548223031238100774918869411129910528081672687824702184251856652517402961613152496666609333182361541553700155003467048150040875912744626085904572933025355499260486597005396766384753581864399068798391472665363479695450403355068507577001185383591315626020222043218453019797824858523739506179522440167607892889665004851619947166266136388981365786292840460776463054921507058863994430256473959897921357713838508356675735515943477107341890520609622531853268906451429942960211716256587533202667912093368731020193233411322882219452896854708858889117803343432150381680268988512797993386422928383576524344249677874406231742429320161316239481339605428758450125207163390376019825186375410265227718790580184786280431881511699051659090760159341081328422740512107402401613254860583670629171955209408169922051356252957514629084425709445344809328037242117315169843157353726838459716326578123266394294716489794064238305206738475475850578387330784406447484488350231394333507904533801015096608351357764870224739601791176317640738139912980720529409042079021476819294453727223713659738036617168883811764778529298023989004504489176589898606561882967212526840823317492938852601175763076596630498243551613824683205416873573631318090918532740882238618132894622353397769547090936569098296803812921454643358043464484462344295467402409914205010510058799676853273707295903571187834278985666155808131973992299274468839143525813410804265720865133941169762912391788019450665786683206027920328421962643991056695487927187501744412846092663702817447003161909129895106615527175524442321070821880579579452272538088588951915001071384200988807071769724174306636180497988363997588171402484981747853159251126776122171096520716814090891129724560223561579741434146559973645255117311410082987522288585358902886075700443870082936922694811653604355346930622791541300264519493661971390737811021122642473673945390704378654600167967702729982434253594155876452526121019932233337726334103867806195655950427855255784173640933396067456213189689275881247299684838723320437532028429985458729161069406584854198902846857737227948590891347098584644227967494977368518628968092687470763183158426049107775206444075526250337347968099759733923631988071962507561710583393540972985451917195030279198371779249432696856512081574461251063319089825213524384791812139882269705029942280397037633885582305856828773224101042815978513088368764272782865094423315943026555374395882068084964425368048095441368672778736028648313136262544753419584269289455260067581467496084198640711782330064570434673668927641095900567042518444103691388922119515111249194133967897997020456268421994364240417162227967366007589572638449866501649036421509770669807415351242602143710506667484313145786642938677250149238429364297522584737607255298441308355571344141990235964739370057562242882337416629999223033374022760290588222488297714152065141808885185433840265714125408673608398396052975834494257878124967215266578246398349103032905070022647032302137717246365156584294041644442580176127124968839175727075142693022433692749412)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11419032457894315889359334468981645034241925472,11419201241936398330205582317180216105858507242,421294366539629547644448644518013483071550542081942490340079706605,51427534977982488113619166649309581941965176133854489549742588,15543226246876860167435289113191976653760873903112059851917826460972421862758743679487]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 264065407956791776322099847195310518307822959350422743640527359918356665443424013612602368446228337818843640915745119979226949433485347703399200841846808560981704607923491180272693674957658124388556963041166105415608609548588695654656898468166324229326071976563225407500061760253991665998550759100315296382794616240374169489911693683061828428636787326964127431250382825320065546654240673720932923819620675570671564108233029778425627826661367831545070044367862408256730626364711982718909424742209177320671795894622877317106027380135362625884386493599367029435069432135282303406731386333616991650812734443829227868920195710833896663091778923847830302180763875866084195139375518854128418805037527294708551401429757553358533638547480189258289499607912990271739748016086284977072727787457354548685467124802621546127893540024998040381347537454962566767971031935826929916093612475596218392206972369440781745427072525627584119255520594247082332147596992029865498539533993011514799172423636645619654311107932843371215209289091775879210917828345453545877838030468490893317646806780171737123709516184235124782359150292659571621451833242044808184708461444445459081863987906837720480062543018184299964644153173714775420469512445513838785502192714441225346132098325707249637240182888756163774538225433721943503717636972715999944744725112924732927869210452675884442507942305431769357532729853847389234465871168926108035438377771604025741629328751003894544890618857082921911231847198879662450142343077327469944548728066666480145626762970613963220258906329887532923433421391101445430969276704628598560932141308756734538704647715735678856192168290428247410328025533335895095471721582225352424936833568697310163562112784034618883468199358894230823573912271345408435256344232487726889704602820067527972359137910970515048062033665902024540727356773033920433208499298933443166399933930891000705312376422452295685487157415925544492674292428209184488969371448163386132575748523330014011838420894296352540374393735714518989517563239412887286887136262394796127693769627488875912812825530562469653107364154458718438636250501143479088853873565413316006719858110825227748621907909916538779084198460456284694430648600394399557439871933629397688102028050270655337614746449658179883337006252007607844693962158502035807797685697037205266154162836400279191247486008611766306294857629759803145837187556810241041308065627680791662244373033617999541119747919647687847426184234229983411329906956410607393558570511484173288557883580630494735208069173835821887168825075641200716995189503024538261740773550610661475782857227243620102798437191654413128340977499726376769162388892184792803922724001301855184518351816434893026155022920259122161205532029315193274144814659268727079480399213958833074967476757822034061081607903199916831031820)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393924860582802232587809383260080120799766]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 23 s9 8704 (Replay.Compact.unpack 23 8704 44636192852297071195253983412124443097654833059549979615190222278978766230329345243500055242249192557781638627985100)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436329010760723539460480733591585665772541584652950478782464 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8726
  rw [show get s10 8726 = 115792089237316195436329010760723539460480733591585665772541584652950478782464 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436329010760723539460480733591585665772541584652950478782464 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436329010760723539460480733591585665772541584652950478782464 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436329010760723539460480733591585665772541584652950478782464 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436329010760723539460480733591585665772541584652950478782464 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
