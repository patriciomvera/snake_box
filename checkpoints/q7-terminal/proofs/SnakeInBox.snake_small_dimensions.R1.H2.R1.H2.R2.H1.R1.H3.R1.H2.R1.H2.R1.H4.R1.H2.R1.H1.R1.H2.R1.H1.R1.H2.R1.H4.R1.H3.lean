import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44532435656717) (leaf 82209907429036952849072140)) (.fork (leaf 88520417992841) (leaf 97317584773263))) (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 14844816416771)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46732801187861) (leaf 117108257235091)) (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 47832447000599) (leaf 87421443301523))) (.fork (.fork (leaf 118208171548823) (leaf 7896026202252887867526)) (.fork (leaf 1253401) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507017) (leaf 101715094446217))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 18143888187405)) (.fork (leaf 51129505521685) (.fork (leaf 51129505521677) (leaf 51129237020685)))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 88521357615255)) (.fork (leaf 122606352326807) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 35736342749213) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 8265006124671490523280) (leaf 1335331))))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 98417364983939))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 98417499201667) (.fork (leaf 124805778268291) (leaf 98417767637123)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528357404707) (leaf 55528894275619)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 95119098552483)) (.fork (leaf 125905692565667) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 30239321546787))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196643) (.fork (leaf 127005338443943) (leaf 127005338427555)))) (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 101716168335497) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 101716168319113)) (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 58826892337187) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 130304812884139))) (.fork (.fork (leaf 103915728511141) (leaf 103915728511117)) (.fork (leaf 130304812916909) (.fork (leaf 103915460010125) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61027123601455)))))) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 131403519221931)) (.fork (leaf 131403519221927) (leaf 131403384971407))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 8855301943827363070096))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))))) (.fork (.fork (.fork (.fork (leaf 63225878470707) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 136901614182553)) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024))) (.fork (.fork (leaf 9150449853405433594008) (leaf 1531963)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 103916399583387) (leaf 105015911211163)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026781))))) (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 68723570860061))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))) (.fork (.fork (leaf 68723570745373) (leaf 139100906021037)) (.fork (leaf 9298023808194401697964) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))))) (.fork (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672815) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 35738356162593)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 114912724082885) (leaf 121510062301387)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))))) (.fork (.fork (.fork (leaf 1728595) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 51133264076869) (leaf 51132995510293)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 121510330785989) (leaf 117112149942421)) (.fork (leaf 134704470204565) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 51133398212635)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 53332555816989))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375)))))) (.fork (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (.fork (leaf 53332690018385) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 141302345474209)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 131407143297191)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805189808295) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 57731273498665))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (leaf 1925227) (leaf 131407546245323)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110620845065368920025317422)) (.fork (leaf 110621361578709332567638062) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 139104127525053) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 141304358953183)))))) (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304358969585))))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))))) (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (.fork (leaf 3326221) (leaf 3457297)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845))))) (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3522857) (leaf 3244331)))))) (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3350935)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3227973))))) (.fork (.fork (.fork (leaf 3342661) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3211609)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (leaf 3457383)) (.fork (leaf 3195245) (.fork (leaf 3211631) (leaf 3285391)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))) (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 1695751) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))))) (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1695755) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (.fork (leaf 116558836432926) (leaf 123155906297886)))))) (.fork (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 102266124582956))))) (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 100067638165556) (leaf 102266661453876))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 45] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.upC 62 1 [63, 58, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81367350284301,151736094461966,81369497767951,151742536912912,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,59379265671196,332092513292317,340888606314526,464033908625440,340889143185441,464034445496354,393666775060515,464035519238180,94568470122533,367281180872742,376077273894951,393669459939368,499222576205865,376077810765866,393669996810283,499223113076780,393671070552109,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,178140481753145,195732667797562,230921334984763,459649822396476,477242008440893,442056560644159,459649820430400,477242006474818,512426378563651,24430153796,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089512524,63086891085,34536232497912903700559,178141555494992,204530908565585,239715280654418,239714206650451,169343313154132,239718501879893,204529832726614,459650896138327,486040249208920,521224621297753,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,56109797479,59867893865,64162861163,55570829421,208931102888046,195736424386671,490440443531376,477245765030002,543216462696564,204533591281781,490441517404278,486042933760119,486042931925112,490440978436217,552013629591674,244119770468475,525629111111804,512434432610429,525628574109822,525628572143743,543220758188160,525630184984705,521231599505538,525629647851651,525629646016644,552017925083269,31947657350,33021399175,31408623752,33021464713,31947067530,31946543243,31945494668,33020809357,33020285070,33019236495,26576785552,22281818257,66311590034,67385331859,65774129300,65773605013,65772556438,67385397399,66311000216,66310475929,66309427354,67384742043,67384217756,67383169181,60941766814,60940718239,56645750944,302267762492004626020765857,274910391472290,266113224183971,266113223659684,266113222611109,274909317206182,274909316681895,274909315633320,257312835670185,257312834621610,257308539654315,556419732115628,547622564827309,547622564303022,556418657849519,556418657325232,538822176313521,279308438048946,266113761120435,266113760596148,266113759547573,560817778692278,547623101763767,547623101239480,560817241297081,560817240772794,279309511921851,274910928015548,274910927491261,274910926442686,279308974002367,560818852565184,556420268658881,556420268134594,556420267086019,560818315169988,560818314645701,560818313597126,552017925607623,552013630640328,30507002302834934255472677865918667,25962752060549764190503218990452941,3723878398533908715133967536335,35421856170492501987537,33945864616760112255188,35421892403824187412695,374793864665728548109258971,295012731564574974149791965,196734912055399041382967610202922291423,3723878398533908730519345598688,2525699939344351588941450088674,27451673835331179581669,394127675786517427570020584,2047355393945470920762701143535250233823473,3367337155829698736959615799538,1851340786573205404646491160354512563736819,30506011840789485172599468301488375,311907879299243541086212351,23909610725211147211008,2416152834,6174249219,10469216516,36780085510,38390698248,40538181898,44833149196,3490025742,4026896656,7248122130,11543089428,37853958422,38390829336,41612054810,45907022108,120960507810077,129756600832286,116561923903775,116561923379488,129757137703201,411265404080418,411265403556131,391706724319651455163306276,31289353326164871090469,33650536567599693697318,394124871286943072905269543,33945864629959086248232,472847183614249,481643276636458,468448598135083,481643813507372,472846644646189,481642737668398,226526510551343,235322603573552,222127925072177,508035851194674,516831944216883,503637265715508,516832481087797,508035312226614,516831405248823,2525699939344351588937154498872,25962752079892577304348280902127930,25962752079892577376412468519670075,93912854956181651162232986974702132188916397019470,2357267556681259372349974155599,111413072208,101210296657,3060342537476908874384986083666,2476167837747515523381427867987,2525699946428766109927489311060,1677082984009473337116014682266613420593497,162184964318841223402590282531223572828,110874169693,3050428136091370625695794991454,220047817025446136090661217,37635807919851809476963,93181881081063554290827707446968378520659747344742,305892768649057683332469096,2079965361398734984301899256170,19797899952565706490440786109403501,111947714926,90257271913152769368922349316910390641158517297530,51629088899282090330731331624606808498557731525888629376193011,310730390442951855835976181,111411237366,86177911287,11329998281083292239791368391295503768002073081,111947911674,110876398075,2169090996203767151406666682879]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 65718786288765746511281940753180492617957988899125670445456331556548395981463489891621578723538222279000731340160644151388628246862055429429972843568160052866801381920063358545328391943081862554640610566110831425977326909166840477661906425030070518431742723751632464581463417198603253096137928168809652575933273533088294164810663600085938371608855152888631284199704376140902339328440643396484997724795026918813948653661009657836450350853114638025307763989410664921275492473831392071145121565601907210100352761497468295082845084997747650908757433427428030196364526104022309009875108524893384971833516033437278937929169973276367704450389244208957390896801398657084073380912503466346016777193935873981585321540070434645827077693254174683413666813750515340606746500583280240745244112510983733031736791121998574477207292309823159468900582493950610955811265224377513167972273160526555876414653283527774793008659904605848305574474072085712597066843106042392224295005403252936908184809510940634274462215572740315654308985612841467969637138638331265878634952069897064684761099666224710629713525926156974567474018026357931453277953967532648223163032194348442020834321237114209173675548085078146979595260300170966261551802914261926926755730259679343590371045708256076412570018672614862153637232820371478385669601297188684827128081344817233233769579009364001675969774679599256051898377885118677726473735403993790410673023896886483975728034913604790545009981992121432035875200776445569576590130738289673296899606898645668359728617136841245409565366798125306461819856085912453997538311421881296183284284569342432190031530696316193238430567949191610503396862396009234388883947923010309771732712919130927768550866091517521746289384964750703397447949801993715459813868796266525186731291962845123732462813677575821845022660362138559006315444757561652926688961286813237792777603130172511214714431506965516782027425668431135329614896512187457022925393411958107120749266206383263944125657726856222325260129746188319013732089434054612523082592296634758473383680517436723936415875928038171058600548586837968665607953481506917425286606067119175507902756477240388394507293681972756749048178384314958936128275939639046232595966443740281559489093369945691759287575132462147243924334430811574533095615363350854679739185061320636808146264741693373164604417894304854825799348276357582671692272546712428241557831422269687765686340540689625165174137895669462233251461690040708961973841692677747242918311194193592292219879567582036281445099765681728274273527006065589845580484942207529491908477366989329845370683221449062218455196456663781654251975191270741774577698424449229994236135979701743829098818284250326109205496200251105519657429337516970024700736502857455129139003877267741169502549212215534908010997258046297631998969964243810087755214189212169647261425192940871477494535570194305420225706079448290208446310078305949408089047151037252939822244478761629120815314028490339984759895132939273532040364552617488175218898588270267219752968424333178725976991215630313343348912769366276573644522387936003426249156449882458244372357744602661154248022465132669206060694675906686078950440180147663172815831475686288532162174261749624066891771521392514550682155172888107016755849285102525047746673500231992796576507483129566104725405630311999903328257514391032854882675923602218553511302619405766728985322973941455282130727154584029254144277456853818722769953011082636645202019948855537231747382915865249250255910461067413616597533835776601818743176373984808634367108659374497138242716291124743915184108690506511034668197643610692333934888792719166004920891115922563822039615007119421976397191208274515188530931983483012315653243871784251473134042462770255982679785292137585354571323759440591668177345652118017519201039678024825195392452499340570615836558621116332807070113431784645048733210608783220193163863271564509382410685625573310466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733767402735228284338795844231,696978715322273227600487835345310192898696,1399406601705811616492400286812954677154441,6302379016025645792325602004956768524550573395532386833116,20203726429766389912307142815322850,295012141304800008190694115,1355847134209370827120844897446015191421672,114094936809,4209126706414113260082641113834,27599554015103870440172,6302379023333600026571797629190611724939021808492167992084,473913975381508598435877653,763345969816034519142784738221730745060093661128889175,51629088899282090330769444580145933222161168341499559749260150,494455678061052546466845560,362213089491720272475294401758472852007816082185458569,23041778044314926414897535674815371,3644784427818549221701916824460,3723878398829110705291095970711,3464772801216005490086616792033657989729452863417340151012677880026088,960892029807799119967724553442205806056494981419963375,2367220645020199975997378335728,311559692648990492719010580362995207851692237199301887884937803029573546713602956644957208831724332183616202261861375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38997201853262838599303813537158597965929478895619065886384693372642021099930839645854516710797812587313501225621288916195302647852950303695791858297853165802586745928845329612926362119600357173084917478290627408475952052548722929165340813381929037689179632922234873846419997975624221185227978588367421325335345608636266780567496061144620158677892556525944336249613480012649371010212829052411362259870316015956522772098399696550601006851201395255629212593298512273500456494799283120057387519841096496413897719701669457429355183165281750473502118462989738977624220656717056101860616566214866416997254068633142022566904291024933747501387021961276618941444951264762680635798107106795358149809212245040314341030172578538506283822038696748886734907984764132011851386359725489356669346457917572264803826058883702528316652027624557503698005069480485343987806133426793963702693017397681606013411699632601019497951636389335740879073277828131468534649051514214267607180293475436540039813657620996154229383986852337756467111695016525085690111792934209569786085972376119478230807065991809424041428218855601314415477877647762604897172255409389345263401224793487570417695523270374774524769514384631609757008661429931869228890374703583564657027750830888981460764801787315916103398403241096874708780098760753213360501119143613391469558700276223775583188534320816622048893601476087181135815634519916298015273530328689396556530719410723724631874980802776737856053325690782516764243936023001223157522275126049032873989516106708175636545864517583902269989921113800501941641310919492344212954909214811051736720783483426388851920819226161471012809602296756963436199474461760885088576267099296698196529164539474815717347204483044502783577481288807584697616105590100944844113747288980113735923602082827307114897029650310234812944325662281681807718393349150912237668407186489711912372304990156335816184434832813522891860530242990867895800467933233302023094339357498825745491103390533337667568506243782431134121782511269056135196856757999884837771481528930061908454647062147963609096939950392812809616848636135200787929435091541809264456300266877896689462989396445793979505732645417362574908664971231165832725223367734517421959572445442093667172342139390407620170291648413453469429051451495817796471961931408961705698786549977614887990623042180822519982178224201440108640520747092110341392285484672026672788435964970101908208824452318654140847785416771972263607890835106731086205082163933151539536165972763843334892497987189087442334943160481062006132032344088522893821401264160572095232319877053368664672112713676136543082937754244027120600037940004248566191186024231140123290220518664652832785738247781492215835277343781715335832191246700554087465485396063847918182055862574861499971213006038025221431830345056225069753)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295012731600610359648588819,2060145022143449308805405742100,117296390357397353511685126152612004619517305623577,2476152119350389026210031047707,2198811231504886504403895882780,2476177510334592010144664065053,113021457508,116241896549,116243076240,301056917940763964056212747,24989077512599129068293972283921680,2476164204180808097877741507880,51629088899279897141676705369612621957763996921792891043353982,2416744296976998214624686019968,696978715322273208257674721511243397076355,696978715322085007521190044639684897576326,291385511383846930658563464,36750364204313751000458,228513546299462681098327436,295010370147117758516139406,85080409585223917500413821525277939087,278084965896596592349353361,2228553225847193157073919120787,3268312835528038054057002472853,291386101679666085457368471,126291426936989628764777006963582244250,2198811229291259190165929301403,116242748828,102286267805,113023686046,110874039711,102284432800,478750269027835068952155554,325206063315004462007981476,3723878398533872666537954612645,3819501137640592807,301058098658518453699351977,101211739563,3773396000105323967912179668396,308308996272128136585090478,2198811231504886504404969625007,113022506416,102285088177,470287788290532664729212339,105505985972,470277161668759962972722613,67797605706495997883648211980384343481,102283777466,105503626683,24015571433298488652639064568370620,302266581756288517379790269,3763492480381354750471275681214,111948764607,301056475002715806500066753,3050424501049752422387882792386,102286005700,37192671763905632933318,111950075335,4129922732009881355041239864776,102284039625,3525801946881099906468214347212,284130628156466261864093133,3525797111177821447951515522510,83493557711,116242290128,284125610047548079492994514,295012731672674566863459795,10385831768338971542009828030420437,4129908215306549972306515596758,2357267556681259363553881134551,1881880445346907620353327535576,101211346393,281711300074929634634569181,1733320387077744279796490442207,3050428136091370625695795516896,3773381483992360453135567820257,1822452069906183584195434550754,1733320387077744297390018794979,114094806500,101209904613,37192671561568915330535,3763492480381408740881655829992,302266581756288516842919401,37192960000856571287020,37488324078818037896689,37193104116044647142902,33650104160455031428600,3525793483219698919142050633209,36602664210315653420539,101212263932,29856974740725743986936139547645437,3723878398533908730519345599998,30830530399284500837764638853993983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10491223013362614839402707573090321291166708442582590735946601346193791781199842500508554708920535647260136433234385836777901973263623638377997725346022518955946374184935685346572378994723036782490685506733116766198489611254405776545862475208514490491358388500596726713357157033403638863555025776493255162790361222301884228438648839054937760729050018096015215605610668236201861729667228864449445640521825022277226214743051481310742571507195969819679139854394960950754864881014780881902962741716470223357072798136334303874359959195697304913703035887979712091416472827885220974779845619592400049106482255542244928075677579561238329666026263231226702009812968417858371203835273254551463991373544539371184598995556058527159257376048342846404321690074345190482876541443627280901653741365308813416352394320997464275220839541014660739234670884810191251592831265121100032114418137902291213536447359225779609147332535703043973913559696357874936923914639994726434625392475623201935991534352142001112666381439021028212296297754654898355894500243852383141421173627590018880686140176492121007157848681421467416302755263947684963339744869779610791929627424953352997019461985579297018834701499610156202151759383192395182701119466594252046494898309537394171176546728595968947038324350894317639267073569485943057560571772793095505538403295471817393950960544874504667098755015146914687037423573996563668343487930104211757894585128615339215832350875686604542233181443218521103764087596065653374594197324477522210965183423900641947741690026869256816614252032761507486153076941828173632242678804209461068108713255593211892961536816126841277119323943109909367680425102926849929005862571698102336663437000990930040728008177430144017432980661378608275083018114569860446060503113888577862657311360375826780067240887323764646111174353750779484344630516571730416566715773333642855946061152631559649617867670961017554383638167053282892506654193916021239786617756326535676280829119247474933318164909108532434958491355880559389519730018596438791141799952691491332350240327705951442943716178879477832969702142357941675709385113638360196278343144457656820540650726761655973156932627384810922937956021768799440389138214328889324773854465559024144822115396670003303415529547250779906096494222696426419641308219324928157067867935976450304569320660800262492830407813347427686399577218634924390940741011281603549133887981598651864175359788565533752074553660000966048947028762282129363097125963711416386755829101448921540043054355115081449609313763804313722653069665442176715422469708510307845247231038619927383469335341132649463450673061688357071288568051327038677929145023107613379653461803770703943302118946801911875199859917827482132904031953562886155161318493523746876366304217722301715310269033785865552185581685659948162057314189688205342545764075398707734825361311220949884171515564055467106269858215273742155659872866370723121396106347807262164814722106860199164728908403535317002885865065965730267836633489791225881553131691277028764244075092477544832431873045081279670595770793888442784457288398039898117024035379399355609881139921998254677741490379537740621348249593688874103649569606764)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5397395638355251557166957296275062692178433536,2357267558304590876233798456833,3179170265135377921183987668482,308312391481982579375969795,4120019211105230444888229418508,356638134624984820550342158,301058836456188620449814032,24989077542822864908519858592585233,70456386216624323759461067773664433685,30506011840789780536712606355068438,111946929687,86177125912,372358007887384040822150682,115170383387,94768240156,3050356800613450062417428125214,3050356800613450082208637425183,23041411585044945912668983036089889,3109892780192018727675566036514,30830530399284500837729454481380899,30830520495764186554687255288387108,116242421285,285332469561573088397006374,30506011840789780536677421982455335,479948568225676996370372137,25962752021863400093056740364949036,70452816175774495827795735522111002159,101210691120,24989077512599129068293976579413553,479958604479581744309409331,70457359891139638563532955323616925239,115168024120,3060294170850303987673679402554,3733781910583005487027845076572,24989077512599129104329370668144252,116242683519,696981374102832873534428389390237650556545,3773381483992360453135567296130,1938453072505124126963317885607733932201603,30830530399284500837764636974945926,84415795537755828520043395091476387468,30506011848043778176258150432544397,305895130246575282252060303,101209511568,114097165969,4209150892753042071183292896914,115168155283,253228318989209752806616308309103351450,27585315141253940271372237661673116,27585315141253940271372237661836957,3723878398533908723922275440287,3723878398533908688737902827170,459410555597551108461860517,3763492480676610742045980366502,3060299007143878265344639768232,28558900509164714133691705498048170,102283253419,3773352469772257303686535321260,3773352469772257303688145933997,115169990318,4248750463800889492696113747631,3773381488715303467134850045616,5709671416650001142840271284790201343992960691,30506011840789780536692826153064116,30506011840789780536677421982455477,3367345621852282965716307154614,28883270503974387380156560709916345,3169340499331282292443806963386,2416739461273719756106645018400,301058541308290038167607073,3763492480381408725488492255010,213351479155282403686396023352931915562,3763492480381300654491941312300,111947454253,162184964378319173067663356096038967086,113021065007,3763492480381408776077034002224,3050424501787622185336264857394,3179141250915274771736566306611,3723878398533818651929728489270,114094020407,113020540728,86176995129,305886274800611404637607738,249922448552422044946299815446302037822,3723878399419406482655862363968,372366714822651027402135372,11463710174864637415305990695924609813605947244,30506011840787714231125196656088941,5397335743342004957008384139956039195459458926,23041728506159402222755220095014767,305895129976429694563030897,51629088914248597847872889467623874058082986717279639946827636,34831632655246777522038,3050424501049698372594478258040,111949289337,2416744296976998214634350712698,3723874771756071478709736740733,3733767407458171298338078070658,10385831803401509767735200621303694,287123632921345234632269049637967239057,189424401348636873194902144500269455255,489630011036498777707059098,3723878399124258614864468776861,70456386216624325530816945786311743393,32470161148251430590371,99063207844,454574999821002989960435623,37192743713720954689453,299849025120563342383290287,3763492480381354750475570649008,2069166696128345225446328200138586936743858,85080734054267234404707669726008055739,114096773052,696981374021653712682104382239156814878660,4169536812676645614097652258757,23909826915584906827719,4576057476125530057,37487134778853996599243,30507002266568192810809319411685325,33649779844097590302671,35420667275173707651025,36601258895891119216595,26861378024972473800661,23909718829193849739223,37487062721259958671321,34684040540910610683867,33059484033738884519901,3773371812585659403318149388254,23909772878986988361695,32321614270791040505825,256314707179050564649097186,307094610216265481500694501,295009779797257605867542502,37191554706249824999400,3763492480676610709047746140137,37486702611429177890795,459410703171527897864083437,3723878398533872701722326570990,680637185043761743939122031412482794526703,30506011840789780536690616122513395,1125473186451626877995780006771354576774523099680020478,4100212171067032228439365916671]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1726249909716856375062651709879393349339071876293789212493295836911284966005514580874435348048851410885093021101448226650326229841234659021087094691406072520348584062793663253275724235296183856858422628458952806190099602492284610335566882074494523661906269101265196836511256386093923985948940518646490677187302573527736777296372212515552874583582148458674510150431645082612664066513723908382459598672112725510335008034967137069813611689193445492829017446682474766555153781275550657976869557808181859810780525377025108990394036183572236281064639890591848137117072918773951254191930241433604438852480244529092027195991970564281616557326675585420759477107137330201048149794425648530740800708088407119730416950139469791427579521464778457361320947954967507168114642756434421329263698469112039146498636817547494586098476711081376708607315985009157023149663154761283595456447993709333678837960273726571575344452420364200784631674611241630168436558204240912187126223909289511661304000238509313589907215577225677654877597235201103832224868919747801640312447262628616532551199772231851675735945070101137388432900667341089359367240452693218251670760906947866117163159010502789368043330169401812575417879881196153118075673811985932873732209804915880152362241348999237757340732608686174764226576953783956832589154636025715287986776684479396933115771964557418675513664830138148342240647651653312770054172491567536902003536354922154699825095382313003538763239889549632701237905541709602318849932773627308237792987152259705746037611270412803103306798153565018378204040812878092043012222426501948731605621084477699430030099934725889794973214862243243816891970842925493053890823192442987447223298263522357983168597622116906081818921990010217811992978914307417743295841370766100588748279231682917772637623252994473807189008977147880853696183107370431261213131595850520802347393485286021970052881431265390517431278851154500217530460373195102987047639926730590674067427467516601302331587316902125516293742986075600004741379479095514457253837802529188951839573858433519356027685971264474742882099161844162405467610323256559451727350102446018497993967867511409749693102133352609449935537785773844772434516621035451225735260815497476960809780017758573389973957979349914579257750164270971881679597441650954676113304361597874948053457336262951832164612517270052646756141071561816347310205512337165221984592615982888304449943224996889674067363504089897230673282195935177563111333328598162588824575189991948868254897016131201933203469878392782823923609972363859628638587963362535640223643236025872333981952639400111460089104863863885230437535098736576655203906830013666262870930834160429636867202295779545698536466729702284139989716334809436506456288277523448821744331317060267634094629192523912244251842397663413329286114578183265527399044402538577308868948800554636732966430185685483271404206225056234596897793061806181009512025213175203190778511467659250654573283694863288907544267753437706918948476982615412114053750536638901970054858741795513142542752905063388689228612112332559873900923855015397104518094771721309699853659937408232401268476073694896573259273095519407633930926948883768880091237429711116803738613477454911506446892561069381380919773438721985121466463126634928949770592582765532505561940377044233274833292322522932512596003212677502694)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4129922732009881355036944898048,33060384698677232179202,30507259758095331026126583596062723,3773396000105323967916474636292,270826834600862953365215237,696981374021653709050014098948264025004038,51628990822559898579648122076402687733708225981237813362726919,51629113452142761515822943986871682757912402701093254518970377,51628770080341001949870090020214996076259823462969743074301962,6302367049980142602905539763083450312343401267760628406283,6302385008912262125040598649962674730029146799859716495372,6302310167971042274831237546118839786429205503952072644621,51628770125240159304171615673593289899357221822327929229449230,51628377803391831108025522473183277802212440831512228358166543,51628794672114519291834547691411168359992834551804774363076624,51628990831543750125608417559830643599568337750412413864155153,51629113404246429143503634912588822644344766956678932367054866,51628377761482540282322350283376045597108817065754464072144915,51628524905002994255499890941733325368645370486205465590929428,51628794672109037679407321561292714352667858154303336102139927,391706724409732243803740184,51628990822559899516333866924571346649789909483290673510520858,3763492480381408751883483224092,85080734133499024581226028607584114727,30108185147923100735528,32173968282603196323881,32174472685761461819434,27451601799733551110187,34535655966782998517804,33945288098829449795629,34535439789602838222894,27451890065298370402351,34535655962384952006704,29517817271173190391857,31584104809011551475762,29517817253581004347443,30107896891158669957172,30108185147923906336821,33945288085635041663030,340930363831959589640280119,442485446296811935570008120,360275538129070279925766201,442483380261475680100227130,442485446314837330269509691,355439244482743809409620028,423142632894712303955417149,422944693235285401817567851589677286153480051747413245895084251199,308303831273901293110204481,272040779628476411782600770,253902021312832249476520003,324003336069786156507732036,3723878398533656423386828150853,1238086331854510674207962863686,1267801729533547841065361479751,30506011840789780194313689543514184,3763492480381408787059264886857,3763491271455481050856539723850,30506011840789485046408510727559243,3723878398533908730530352502860,35049271596843900279592537636477006,696981374102595161235098419262847787505743,493256788495342665231177808,493257378863210619048630353,4209138803052015969734732486739,113023031380,105507100757,475112864947218479671547991,475123491568991181428037721,106579531867,484794898125908214825687133,109799381086,109798922335,6302322142054135332880434633893831904124378639112113920096,6302322142054135332880434633893822232717821722078716270689,6302322142054135332880434633893805307756347117270270384226,6302322142054135332880434633963157755250179549135639582819,6302322142054135332880434633893723100505339283528900515940,6302322142054135332880434633893814979162904034303668033637,6302322142054135332880434633893817397014543263562017445990,6302322142054135332880434634042385917764443886729183533159,6302322142054135332880434633893807725607986346528619796584,6302322142054135332880434633893723100505339312119424653417,51628622987707476646956520521020540138936437458040214654982250,51628622987707476646956520522318614353570144365183836806355051,51628622987710400185503513601312100912620354252660615511185516,51629113434176155174453211450436439188030233085609221068593261,51628622987707476646978299923516328030635313370092051534616687,6302322142054135332880434633893723100505339307721378142320,51628623005671524557481645014576285678794224258097748594563185,51628770155175001215348939180702357501848141013441043495819378,51628966314604232049122809049121832751095050768965716394547315,51628622987707476646956520520858241248025966962479839604119670,30255578934535570724983,34682797512225863112824,36602663928806581246073,422944893955448308706315562046292394302782119503481639420088457341,3723877189607998938343701518463,9817716331555491812103613364082818,2505892906980683546669371758723,19797969280834683930489893802907782,295012731564541987458783367,424348016777308802272925832,37487134778853997385866,37487135036140255418509,272040779628483008852367502,422941679809580704752304375583131428759312377186655210201871718543,51627593042941652239751174484760921507615197985284423118919827,6302310167971042274831237546227805106254350489985039112343,167500983806671164854429396569808574618,3723878398533530386369204689051,3179184781247963065413590030493,422945898120041561339671419393119501892459059950350425676384737438,30587141450182345047163192283666591,285340734711818994744170656,1904778990938429125706558334179593693269981903715911806525580952391290978288179363,51628083471447013875150348754447654544398295484353099860973733,2525695107773648276458404780199,1904778990938429137225693155992616629405274915233078936063185403196937237647235241,2476144861072528324441068771500,51628622945798916973485427356304775892658064863974105874864301,26043881732822558899625518589286574,14273859930313566438534378963710270643708631217,140912934652878762299965747326587148467,30831778316589461103425851427264694,28383135627484355588541782675503989279290773353883880152881275009382226103,2228560484715800079741590739128,85080734133505068915752721102109677755,3464754698255639559863067569134540360414918879143115362141539624982719,2525699944067294602927847086272,51628794684087140883255265985580739657606406885003245074159810,167502525477800362327216208234809530565,3464738239393147059135948685716815618318676245360227176796130504513735,295011698492852656843921609,2347406355559875410397355841738,2416735833167915194939288754379,2416739461273719753907621894350,37044413121220783446223,3464741532812668767936518319765143078463672365463848121292853462603985,80271874258,2525624985795799388758018595029,3464738235776898875554417231951945393397539323219269091385601283758297,51627593042941652150548193690638428941472324894686579048487130,6302385010373942168333089813151490639565791391778522175708,308312391481982578569746654,308312981921943310526552287,3723878398533314149815147075808,264782796933714012697237731,308303831273901288814614756,1219719562930948037182160720064464384891111,2198811229143595156785464645865,290175256011325970941253867,308312391481967185406957804,232513763771632351170102909716532087932694859338483375929164461603188040964337,2228558066273847025726294825202,2545509405499051036976123713780,277154422952952319775224271699651991800,373576969906822835255122169,37191878778482661955837,83315049540807017343475755662341385107510759037208,85080409565402373451361176314947868967,5709649634589860699391478786239914146945472812,3060342538067312729345789696301,696978715322273223973710376501422668945711,28883300214535773545715035251448112,443691420259010822885677361,102285613362,212794558696989165732796723,277153449228916991009379161167478528309,2416720116099134432645548218682,1248192556024252897750059400435963356154521565572307271,29856974723800044570495395517995338,24989077562165678022353925388540235,5709671416650406949511644987904153799609719116,4159633292952730481638818847053,51627593042941651704500615965688021432710830780038721903171920,6302196418201679690495579224079498354669496603581348747603,36601709328421623699797,37192005138780329482583,3921925832277013384419533461849,5174273840196140618334971227265175119138003290,82955901275,3060299007143878265346250643804,61149356139072222536005628373580257629,277153449228916991009307096971806906721,33649959783549092665699,3060328026086924428792954493284,3060328028448395935792596392294,307100218566825491315857769,37191734672094974876011,26043881727984345999176293940337009,27599608148458812938611,19148892559436573398894741836929396,7553024106797208068991250214271067637046718848810766965111,3050424501049698372588841572729,3763492480381246525530747345277,26043881727981984815934859117730186,4040787420632753455921579235724,1125473186273193690495435806302118689965776031868656016,83086567542033778560863185592665512340,287759176754980183470414231,2069121502376488532258625379062502541662618,31878856388623303711133,51628598500707185432618694986948652963480564458674297209002399,4107742508908419488,422940876217955933716751195692016915348147809385793269763895368097,85080896432399607344587011642351163811,275661947511497510402857380,3464767861488580067527159590538881386780531796258482913647168030939557,2357267558304572857436169509287,19148862837994707823275171015596456,2238421686427551918456736684457,5397357526731373475494443725714463767805499818,295012731672674566862412203,2228558065830944903022669633965,85080734133499017202366262940108364207,696981374102783328122250460749541778823607,1725642299276078489263948508192094114990965297612473284885155254770116,295010370201160965587343813,75529227005228871135702049142757231277619619600500240580483527,28383270470005028731064196712074292199470810246825048336076640151636187592,3050356800613450062417428781513,2297893588806168727225953851850,275662537807290264305572299,307094757591989314265684429,85080734133499023252970383310096472531,680639844067660772995213827211660831627732,947429195426357972899016057920064030120406,3464711907703981736257742350998943130399835066852069632220300709894615,422933242330383646920271709762738189610091172010356531549508114906,24096770406033785638477357816879583,36455018197933184129505,28383162633512784452424001702248188506940353803514848449627063530006944227,27451889966313866500581,34831632655242214119911,277154422952952319775224271699652516329,51628230626940455305937687620764048182154405439139068024625642,35126023839124121131501,32764840562511371803119,307092986488422860904208880,297428959638095568348846579,2357267556533577324573147830772,422945898438839553993753833209093582865933094898160449062377003509,24989077512599129068293971209984502,422942282509459942658926702771631970683637134237682349120760486392,1904776276067405285494823772625952148843335126083523839622723320625625918579055103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3177189263900984185284225255450069976118319630378394844007828285908918044995172946937969360635275455739310468990089216684716405747373608232187666611795818760766743538402191658513457589895709841306770402108350232992629973153037417220956227184236280890034442370812176342270818662800374400038958311432654372221017120017491443940625972429162407378646500268833840409112156170466631594026932821853587289565518167295932510743402524446154049598157544077629310196229181098956676044006281599871712464763798629800261439724049296731434855040900093832931853321984886458031076641309014982512460850083988999531099871683358731777006877077851847730225765839105230681607881595067077774289507383627907201103209587667977995062601255593649706475801222787569674481449837505165816852785320275264804135583612620739177602222523351585757701351446679744150767309342494832279077430130380464841203563274359657612158899326675675797114043643060037467391544139476636838570779080966700076291406803499046561563515442180042308650779752529750843288170662200655118867096323996323554282750446276763970245790574918670748006152528927943277245078037913048804716441451914095478355704894554374218812624393564241437159363208048379665736186555621013454708404718886054449797751286777321830003230724783443460122107827548197281763610626830625993570169809743330957203748494382103647700116489958304418092987924324856319360357105331631812755033085904809788845437876387342831500072115455053774896578260828364492788917714275253453597393013428184927206722163169917089278138001320178016015002425188770258643358490719452056932017621433084067781014556762112307487045472848368510883708875192048122372276295120066318090187063419766224944094773999873470124954153278551334000010853407947046262758539878026673595047523277808041418142213409922870553474909918934689341385130717792492395122004482969309966648036129891327719995129762618625512077434343547007950535126992248156545421172226281210106794185038026770401940214552106547298048010317719606614465041472932165561397388663677634783029067741978465208710164007330143133422879682612788337794497686324438601019641738423867782426219078840097849251727455376517679159083904772470515922060846953635101062008325219390666809461927695457841478585088932745060251560697440489540840201597666103517548463488735586568724445336687440073460149642720919476623580848480454334185793897001775272541453843788760773938243654574747223904482601676712949231149002681417680469543796595955280036685148757281270751382610123663677778814330685126932914618342939684689824543051644211332540443895692119446931387300063260681467991623796719473977271609032229781386766788895190009043631724159484829396952054567309980340338220888396569575750007537349737995415805192822723494661540833609735133801660793319756542701346735261468952961673987687012630222107891696595868437849184059881827998263080807391870377143941808505955774173234201150531267553535023385088721526707589779222741485105809256337403641807652099740791661787963850262482779878146329555891836273916826686545690142835360018831652194486211876840340706371307409790387210840454521318792593545540101704193893611214929250609277176029704004326941879204603309934322232355703567346040054642256457396445892266745907174756363483039849296240130428590119669074430708849078017559993035926768271517493866842624146125542352474090917299420180816717618907374352567328206222254172650284241122103141568130148362078362620048617206039802843164880622926890555370054247318069399750458524532688281246052996636835384225245195655293212584368072458515207223205700756624936653520095661474217588622524624417392047579867814453288996310038152467117533672757536375560026345079315097574193888465007212328051419379571182467793095271745933050705609303422575062705973378027402875891258226701692255065121176846661418800056186779093033198457137663788)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [232516635262134434264504855052494330260821456744187188563604482091942708943360,25714123101295973877070237177899863084182332897270429345061398,85080409585228759254296400410623384090,295010370201167567220513307,34978918342278345529885,51628794684083120594059409170460022657354614833707767426882079,1372184672503469469728330842999769879419424,23041728512206245164304390127393314,25962752060549764262578405214034468,516713542176878468666013457419403722997683510306693115406431951403,13203043050516456731780579735784010834057927214,28042438110221288938036,3549179592655149622,507767735956113064852331063,1361287663909043520254777381361671472126521,4120019202840044132796371835450,3060342529211758617482721499707,2357263929903800535059519707709,227305653569584767202826815,2476166622032429292946103638593,25962752021863400093072132722432578,25680714168521618856516,222465965398034580272552517,51628696580423262351142960824401112795163091036259087069125190,290167581445112009000786503,28383270470005028731052220436817850464290322237929930524930491146891598408,422937661728794363928720602202318569961213589797307331517797538377,680641835962245996215470781043838336506444,31879811277092125317710,51628377803390368625100956325197438097367206327962137294445135,373576969978889226459945552,696981373615926277933396179854709102352977,696981373615926269470915442552304879704659,28383162633512784452424009375577810297821501526987065080283887576059648596,45676966728519847455252540986664868638207768664662,295009779833293012843764311,232516413745653649358030757199155341396689330025817297037432566026775535983192,3763492480381156550297638574681,696981374102832879578614765605614494849626,85080734113695610434880810926968805981,85080734133492979066594167933251492451,261155133526676654000478820,51628794684087140883255265985580739558474194402593285782542950,2416720116099134423836301367911,85080734113695610434880810926969330282,28383270470006434875454613465073608265973002118840737344135252858052188779,276876482852898333780482668,24015403004543931401038843736169069,290175255524937218701302382,29856974740725743986936139279145583,2357324384901914691888170343024,502932032605588156948683377,2931723701008756825879322172018,20690514167402745472228194331531891,10142403264401336522611082166311540,28883300220580402643788181124979317,307098446706524521676905079,6302196416374713342834547847354138014843954556132888844920,3723878398533602380191299312249,3892234614885201898028365322875,273244834714925284021344892,3763492480676610735434146159229,3050424501049698372593137064575,24988522910625383073479552463051392,23041728512206245164304391738006145,4050661917871631396599383661187,3050424501049698372587767831172,18243686561005654557808087485114705637470837385,3773395991840137655824617052810,85080734004727866412416634278225386123,24989077562165678022353925388409484,10142403264407387126731452154419853,304682366206947704148236943,304682365954746121257392785,3763488853161210035830299433619,3464762926983458011689515840222631011014075261708074440096081245018777,28383310909928243431243004949570206304035892256502364414134572159888956061,20040902584573217726409714872490658,51628524928949698583166735256500701352701667763267920307591843,51628990855490454453275261874598019583624635027474868580817573,84415795537760664666133792166649666216,261155133526676654541413034,473917517318526729293077163,51629113452142761515616045661481385224954007377799270525475500,24340010752750362402902629859859118,74445774203715787254945616538280204975,30505942506473073864504340678744753,23909772878988867476146,34241282748907394603700,85080409446521439774074362294332332727,3763492480676610709049088318136,3763492480381408725489834433209,6302373020579349669830920511041579980457013651237719939771,27599554059083795339965,24989166711981803550128392893143744,3723877189608053051911195859650,696975391846130435672271264922239427549892,2227012519653604516969650643044061765900997,224886768498103292825082567,36602664199287515421385,295009779797257610433043147,33059303711606328695501,232514868293735082921870281018757091073231735113258089077481028327706144447185,3464749760737459655137983974733046338790165529268331892749373908359894,3773352469772257303688146197207,3763491271455481086042254514906,696981374102832885625458337764288428251867,3723874771756359709085888977642,24339485793635942417332290862619446,3050435381382074904257051630421,3050435381382074908655903447894,696941492232277942986023552320022304398168,696981374102783336583550101968689448754016,3050464403865959064571037162351,2466267935355065087440246283121,229723357652873638582655870,32617194543530491059071,28558900518836120726619945607928704,769311085983241380839258961690152959713486619972377584,51627593042941651704500621948187578013846492781799279329975282,3763492480381156539303864474611,2060145022143431281212756728820,696978712887878942432932536411244400221173,5709649621959030277442704766348045897815596022,2387032521352242679496432884728,276876482852898334854224889,1904771753270243715751584038959600726657242032157744445847369151278784274062285822,30587141469525158161008254195342335]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18528104871593877917026837630835225004687218201008338196991636260489624484359699429317130161114873917007988674882289523395901083875162401409284966645211886853045816854765401313195841755721774521645287663118218600122973057824479649482344377407949613479781585199841597368217077947252799832593189733179024773421869888157197525350399918859944392634481330549238253520355289659310598155294489936552557582654722330728171170477444355331620467803535953212976624197043423275020752289305235856290319054313788550665057791955190815793357136471630622361005956838285730741849821448387279523676472480410930707594621943374821104598752877821124602013630839319050578052976958055433292955596257320056070873141048152359698988947656848184557444969676357855935812988038103608077721141745884955246041400570245117258599243195595600252762997429810211987439800416855912045935004737950186656670340170070842341472500320798173138971374671483391788103578174237297375798840925294194543864457654564047326135796308016636477974883974457218670924397623031306681726433933240457562205632325119183270638821940691721612272040491607717109181092816051515532834649463623756154787351790500502026485869002833088450394707351259718143793482542696566110135702303136739446735599421624739804177392636743158776747987996889608441798853543174302011763421366496969071830367809133889623325630807709490176169552374047028606009675445797326668100412457425193269918549582962772698294557393307994049460435150289111983975258190227971352950572950944319152223676560356681223792665421885460667824239813325862334983593164652932877635124597020461705250167077446097614003577722470022712542147477160152814038412818198084531055191313335896279530355222328202192105853368397361375024891553690241952857167024836943172563196188513230734555388331374434755394222625180867971682834876306153760398863512173607537959080078023281021735259418073623723355061824073381345671372551914318723882626125290131275270307245855069834173558411066122397737201403756308338544000241351677616774979806381777776274747169361882153415671180750136189546820746360525091309960387183605438410722414543269697751107506255996857638004693315986547567635653135646883555481248053992111045269949293720810238191639841407025152599065025436052046480639561603353145176721685574002350925526987867583142161504816656053075752098385990803038849949075155165054489424443721062764020613334794920414014146648275000847305254070693329949992600636601091598573246540562703306210645879780901061110997208831463326590028205749746426267899108100544077185740737468843159455559689630343454002470757743686767253926168438761683190161575999080965178607344006252457654204238958358749398135981072408915509852125238393836864335955912380213261196012914352688789341325367116417953268955665995973404476146735642652571610931471709005175688378976443194391489798665727557883580697084809115972177719094344224011821494423160009876580746828290145742873919670127567564927577643401412415235749405007926881772669274954625725374069636676566590237710709817042575128202818331605457441827431792095448272985196873834512791597341324866149705529988890901781742484315147531797614606545770133323925398439006159313631302693020489354025551783166372531629119850364202867479641527026804074310460032044435990061591808330058594221726084223166526893347325223907474052130539940)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4288379048182855850182652730368,305895130138592277502958593,85075865751010491825319086883372407811,3050406367162404153156858977284,3050387024349290319090063023111,3050387024349290319090063154185,262368634679266714182949898,3367345621852282959114673986571,297428369414349415783275534,2416724952687964710671736806415,28558890586300848794977315641629713,1742394606937584860637016620606705888042003,302264220284781517201021973,391706724553847431879597078,10225109599637741990550980380364518357369782053277582629924,238184952586128548187151397,170826325723085657994600812129040079913,2228552017806835285576793922603,422945697718706586699607667752242661797078753861178363824936229933,2099763938661282206735015779375,196734912025631659155565027779706821680,302259497323715728765459507,2476144861367676229619079420980,272040631477986096472169528,31288416254140858670150,212694653870081251430629978591428779079,37488107906035924114506,25680714304861597834316,605617193194037965494837287777488753258536065623514816081074199632,51628990831538268513181191429712189592243361352910975603219538,422944692401553943116836124450001765200196770750382677148430146646,3464762924773918137973487949668767997100234022492810560758421329452122,2387033729982914386746694343774,35049241881443712377145271124761695,275661652363574724636482656,493671858133208324219337674613453370904007656660679965088390716517,4413800345921789034,3351078359224917100,28383081742146616991007519130601978191170513018566821157000036942802230382,36158464879360094444656,295010370201167567222086769,422938465001627131907938313468005172561665473759541522328563129459,3050435380791761079494198991988,85080896432399606901774991719746804856,37488323902894565235834,85080734133502650030519299188020518011,3723878398533872664338930375805,1677080336669519868840032482451762591702148,422945697424467438833067811090624911867318271026811566847328951430,213351479115658648808232851994165288072,422945697326363778974824894642278852957399259694218220228794293392,310731423983107889223965841,291385954213784485354708125,168826884992028897318206788302046928048,51629113365324081307677575272220341838374901376514863999655377,2515720254193576504247218118101,2515749270923013436012643720664,34388009943404070903258,10884026937243897532069148304843139424945577439,4129996470580730654974421147105,1383073707433524234266797540383942407232996,3424324640835836010904822788252286755738703118313269332841798204038635,28383405273028971422999880096432317716419432041616150738723123178108788221,8430378663758518339553514700459858068371316223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 283317445097796295468724192206192936774627663868956033660686758304998701378936328878910079784149078338183117178714715713846643990430400106712338712848635066400126745824646659552422057957581202101271006211594821797866250789106122406835092588320365172846096936638390753524446509169820879418624387205541917765462464862400527803556069926451215356503295316932904864688079940668520073554842300929317357314203998636557686993582740132858396117267427477573711340384997529738223809607631488074847114355249254898271657532469721933875922558912973506331859660502601514127090146357906613137439727226375083813119717488762900225201204172041534061266617034196481781973719752914944768102092394990732677429892123466146147507123756739796292858885551236744567660924428884489868077039187105620722292989258700680487976038338055842951109434183183180512663718659230260620256448988929520857969785037530530959074328896816155552118335569780386311226811124778311287011301901689093440233861298535458369173276345731557227852666433430504865826236836151460528337110620169783157130015685937394839870205703897094221259358170815538714706044331657654120631549540066355390161657751107984106148501389034780668744485596182397130264905959739010162478685801527887352391314135312192411705600965411406989090355030632072966613118249973041658815142604939417922598711842111783850661988032805043008234099799754907253139208969877844327829109599140277209870293251355135441101509604086480855142968288757316875579028280605342633421242269852894977192097445263992540869330972528242308223188210105458774084611085850365272503021363356197334496542985915627572563624561073263491575159211975406647770975751386950433074121892415670156796151957758769475700319711929370383141784198399132623321772026201459653514276989254110131981674879315088858336530898100517261152367274428325172014244450698109676987848986665198774397285298044209534434429250824345403969585779003800614430552108172838291561077600426671469555858651023341582154309553283302856962857299091051860049985495033866387709842532225586401564714857128085574998139409172936265384790866844923270641360895198612074742848249613607933465598382089100663951437151706671458575824209034514325746280183542288233403022536043502373836486143458518013776297191069359765213934095897266250155600081423309929934521711486694350966919128097158887190372327743504636416495417826489978264067498704051863438286107812464854673541200218574300790403884439241245170589733379512919564980924282489455268398636471976342710656347138046288378984181208366894731224950843979144330171987717189416958913719420728662458606585369128202845843192009184941711190668178062925343049811852406148093436555889636609063467315094093015552206740159436052354320384276545662177866944321165997700038997082125019519372612446148058885803088472013730407893376128659039179807184224884908735260541968746351824101725614068108214222588340205666056444350697216909989048282465627990457099765771155488279060624464165917110456592763238232923296343939749714934785150584197457939127994533245280299092044849146331587468279060109646103850)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3723878398533602450560311926273,307104349142302925967629945,6302382002603037269003609532466306886334307001916927680359,33832128924828120125821589575049064,3169263123504034417097611059050,33832327020619486815331351280918381,24988770503469386293974805406064495,28383337892913380823006259689356616190521845409540577184415129316495368048,226094366260204621716725618,3644650234838800546445638770548,1388518230496991906639430156033233550909302,232514647343480652953431573256368038431701459857092913315811813507322543513470,308312391481989175639515007,469077976774987722344505216,10142324010852117916111627854061447,3763488852275532122114085494664,11463955215391910208947056023231364915469918134,279812878904870586479869875017007013837,11463955191461100448844016059309610678354878430,9456496078425430026242930311040218129096417248,348877501113861658080184774495046005181327424896088874178950635500,6780107185515019473474682067317485929895993343]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1076532058046472507442872600570535837020673286392199077839514436751848877337965514043898808476212476187209452189126817096688857465892717825141930803438610031568709931436241750430615463045842995612977276770894540859985086298086645392533259688478767028983031407963841503518913656196349099738151069181675217732602653502989274926415252996493480573412864364537506875413328310320357467765155174659712883397470202420732297125094667420784810501218021854656866478853546172696786541832068422720051161296676368444658712653251890788765332011209476842262323912160639324430516820873446908912381900995657687239500553102652721516261417282710110260458736885049813891973215734868486949085275102054864870258107230425672748508723857205399684764065828671171958202162131883363360085981426634576845527881494709191095468795198516848660886391150280332574963828836391442624915041145906760562647362872964487143420039091376487156395218395567929863340071671791712861577061658299325225830506367306066279893314254940620428404604909503638802367154767326226415526254681194998437357467544626318913910750521561138092274738845074894794325831806204188964166566658058457906589046988679432728256816586324512176054281103356246427187569046302768999941092795275980064924710769189008018665276732195846641723650888409867814881269838309007625048854196621315124302549352982885450156026222091026366287584512386227566373091966018963892859950826416336298729993742135747794582158066443563139574584547054808309235413294758200207774372173047206979065172017814539396365447940812555857716850106136523398818652870707671623351415800906754463135785399918448209451587909564205541434305129273035958331244901686160289329875711167982416448785773244232320612337240641925801962856210835510718103086388586844856947077535358713216843911008655761598691146391507216400252922061264646671950399655644609062638253247659966933343835693801271438888782829889055834861799931010730844840275883932578983789733829229576471341134803932791550529618268299775564058966292581573806281973050425573388967799509780630742941725829986820150345836432430947687428227522058928701046083724672313642290369029717956870142712623576604533725978571230608712320869789643602786783328463518087954469914889608476290643198377135381103038428005307289646961503345749324993281452655810676347263598963017821852894490620214374890478784196301445505231333279473732660407117297862447803370925393840382849241153322106306515139805924447970152789224417107464211663074338051632260799378246224567019445058373780355840075658798576612579004595567906275722735540881474338373569871584581160610578815661964776054911175380716905371970514322916727595739235731738204500437370494327620738045673568379383498011207813822943958761241543370104471499579075168439344531144168140507831952052455300561767073583198686170105911562033060325736985241875040393586340154880913515474130609461910841684337101136)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [196735561181581219042491285537764319248,3723878398533818590357076353042,25962752021863400093072132722696211,85080734133465167279417053318921101360,93912721124490528431714099657298519921305576185909,3050424500459348492647939055671,3109912127876189892110710284344,36602663981589582618682,362693684952237913229598780,3882326258719940343936451813438,37192960029470452228160,30698553024673011179586,304682366351142062699192388,270824768637645866464059461,37488324131594596032585,307093723817705459116810315,37635645810052944601164,51629137975063108998446685683290560777674936741503901897760846,35126834603619243171919,51628794678100829017081914719672556323632395244516652849471570,35569556421802632585299,51627593042941651704500615966255948789652031306188563042705492,47815762257045511872597,308308554216915279507202134,308303831273890294772244567,422943086027521926904145051891064409110596412905034857949239877721,272039746358481350119563354,1238086335986419210539542814811,459410555597586292834476124,372357417537512892522471517,272040041236183747312164958,459410555597559907776634975,459410703171527889005486178,308311652477198167364378725,264782796915679820830974054,454574999820965605759787111,305891440501511969968037992,3525789856442185959491767672937,10385831803403870950976639739404394,2337507670653596717376547758187,10142403264408715382376749642063980,2525696320241621097392370753645,24989127030200700483504968248893550,2971128636475674098945734385775,2812711000024906160495431032944,4129922732009214690340228735089,3464762924773918239752462508681521352332389467317160044653439416705138,10142403258360396773352673907613812,24015492193048044501874462109606005,10142324032618538864017868066005110,10385792154261403704605976006795383,10142403270453049909069244167626872,28383230043253885719231495207122436214011746423517209055464702992532283513,10304702164991478743359784409112698,33832327020622881016240913838645371,33832128924828120053757393903427708,10385831800987052239343518724268157,10385831800987052239343518724792446,9087618921352024811390322480586879,85080409585215454872102566525741604993,24015492190628864643006710911541378,10304702164991035931339861804753027,85080409585220290722954977637754511492,232516966667264028462820967500215675380498367075839045294273284331194347856005,85080734143368688774363780433075675270,166172810535768285987940306368754327687,115652977957319088488649421132820258952,85080734004719403193737504735049457801,83083646350101410149633312073175146634,61151628056164430698994070552520237197,169496854308714830139764693340192055438,696978714186309728532488657483610155032719,232516083122423398403005816774103418755582812493682359614946788180898700238993,5575801602602520441315007444661238847437480082,152367255374054307590207914121640888077130932625555,1248182324174529051580930222212465619796093981994131604,3138931042638668686165800436755354380098185255366554755221,63075383566513484944581720876392056029989186905497731722256534,305890702577699229794443415,28383405207203968070807597528679357635978521879895166772458807407288262844,769333739704645808823425727817011782105852562505638088,232510008898078943529628042930371431081848674342947951948686751018147986186444,422945495870519200833385028675724601709281173863643900111131418830,2387027685648964218780174819536,37045548195469024043218,20203577843105996864890802501656789,26861702229166036558038,211586961295173613380837591,276871612173769171545465048,5709453598047630196519314090189965456724238562,220051063652398709582766408,232516304018746416304742602766598910235637309495290620083890681172136391778636,28383000808004563535582908244582521640261252837680665044961896213647237465,188183018412646042592225493393147350522080479931269652492658748954487183810918,8578317123105935909839612651597552588175519833433521321523548096344076919400989172767779030212971,13600320206122533385928315834512085095754782782625336608871259441064208833613577232763,3464762922362603825245343870406937422051924849549860085131366005383564,8578337496449456421964232587236742136744246438839788979366713314033180804209396188793198233952690,51628990804588175421261383422071837769519736099466787119079876,8578337496449456429374926298505861775265164144967318454516689004391304078377822864635087408767439,228514579515300176545391056,422941679785060775732762490521103449693885490036383419723628323281,51629088923230987133916070788209952526641068239831737723429335,232515751771187364041848724743109479837838609012578654427169317491836340576728,663034717558920522864480095947379943062409982530090757511368003402916615447715523909977105671765984453092,232516304018741479188150113478850987117315316634192431620274960026584843461093,159656362696213098667347415876119216605177968709934709251807665274160193136147899987436013,3783299521305050712457708675567,20528215264399031815354683161715184,5787265939829797048777835585733730018931986986795069678066,2337478649939951478593531978227,1904745513382085366492132070223243901272088662594613441231321079634138514825585151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1410483114282757611598434351538488477177505274489942197286066013639944214902710461613146068199776360010590114849520235354184095942468076901278969814749231768895834086251595528000683006813229573531540119751859636665827858471058247535440600757797089692794004529042328439414182506923547591494310196504662054673362348525995373609961868662130116590275042872962961958594962455896191669373110633508019577511757188854777491406648450351458060881238007834390018713701651973831774702526356187344956058437939483208010839372192070745485400558847058890144155636210939574489637222815712416167957795769621134777884348610816657511094131248595584005971870366959943888627258702442524935248819350667213712151194962181653201755961226161579925136237729058959412943272924601970387568657116723346620767694483827507245666543474210273239120207831388168616397332400401993823111957363238380982792415207625990808796633870184101384488133031417142509357766982267791387028004820276220088123861039121961117067455084115506110786082513548023345716073909656941811695570131250434778190524369901488837914510121300060698026812926992967939902457835628120936429158963227882434349769854797921371440742381676330800884001581782982637379064380770943491314204114959539380044134571876055016068636859127754412482899592373527259703046648301215050063698393530987343305553717627048017752561406447334864707970939573249798460156984404373517376640181480672628399521180369344350713385664154124741292751030719085047087697074147878093204142581681770172796513008826952091036660435122938843520246637806690359947571076561521264410556179605044425203575309611152750321177318163257988632856206428922726603852312167816359113516098220655508524992202689842879664128731931065218157213534461035745133361876718237966366344989936551873601098773331959885797283713498713244409502633093019997293685634233288420085012679909873349941241549776335623501068805394157620318499574503756790884299590312044077513156724410403823720172036075741876004108115177535031420892729004245989392545037652281184008826686848852561934464777643024525249281687303195949209668003178492951244148339772378423410669757626557500013702772402113184816899064195507699545596748021053209337071724646594713741926500089058725927795513717697112146545971545477287093963038077816159029695802335856704657616671468721907767395579956592019537613712799073369626113421316828786073045408278376508007130340379874525288368082078059135707662134298721929263600952027647853070557177487861835740588000426172521953200280969851677219556379663369857585608977831396738159962345548772923624312609020847405704651579820242112292543645904676391662306856777384260059687767845544559953667085858070898356698061653867353837508873119571503622516502367865943882269966734985535917083792128390100733724131173700613120929882246021672342129141275602028293187156128222733322912990935772563935445421828297440779984078523971353845211653447022196864473226785129824555695620522288323782181522094138736953083543686016511673667343901687158458852468982347824755563661888779462946466166409821741814303384026524608184086309527332678386915785055992276943800217431495910628833807999868383912641674440017934189932277042571690725463339013361173762395508976484253479951985497996220130961660608433)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305886274782577213576651267,85077488393296385530404268844738585093,5709453598047630196519314090189965456724369943,93911471977827859747373562949131763783317396038491,1034579369467819038841053241083052052128604,232512880051524092589371590603057729364326605093097448348567661823636542497633,2436534410725430145565474988898,383169562584483460970881081482654904015932069517665150,8118451383793475057107759897629054711165264782,1225152781552273939026169050843767011976085,152367255374054307590207914121640978149123480036246,70272939751331045497811888125320697608332935689700237981463914766972961638100472190179482121924420533,1904774465490727300083473908274823420879519755612379811049103748566471299874857910,127825975560238387363336800426262131729593374586258668840355206219665578175499309341909950,370282118815035455717479541403532589302737375028591427444767663045,1425304548254546465989709277898049320549209434307072513548464490827773845506630781241677064319816436091054849188719594039088415417309,173987371613103816198177550265547901339147297118320391192976901791861689176716851383166097241994265292501081919686979347679192063]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 194672447743864914723568744687405382824271807641681469339528044482346387247083018807923647276119343129232221617486880098455915636112956024983790582753586143202104405769223678875991944233800226327397392087495439671151533804018885205307230638285403292010922297174238235843025686084637134467364625800748230723691950179264735203404739175835812277645407158318483734359487229471127227010315832840979201212260495270158795018154979036464924159137671753481388239140196397216918390024118784152049796599152960467795947962852713110024497993190002802947287425470199356895952061635800121151786805129189356690314946501709950332929820368116340962287158495160775193029371548787649258909768864167034148487006712675911274986065187635696422866828804137013836115811740642971495463967679165215049998395850930121770931726368333995703001469986105908629030906618560008898411719930300089521475905950206906996961794098545746210165389186346452946864172827074621584056225995398737205808692791657311529133617591976063466645168809470112546953114787795744070166853172030261192401197681137278326599091525293361391989998932115261444779565699746211443183183665915407314053526966327594586801402650667256526306761647940626517871206871365218690588774577915040446474293128969300208046834245574639602917983695020687308364482170546051876899712064729837098514624832724838678120789555945355823798151212379030355795546265470609673754146205354300607149581206270975744470765287721961335959540083269223281134323960992162894431259822896779507244329515313372170589455915092714391209129826097702880000169939125121026611497917807625231889442938690494294304568598868053545947438042877448903780818750608852388667707184859625524587629238315207080011383526948747419556682287874793760102944650303821596925084499862470222703698803813076514127668685111306699252440182718285587379314246553199968726122259096085000309643930709554498071894392806737191358547321868246493598850395775140779273589353492460634767918327656296410880789451467296352212087079018236022880548181038507404179540468712451702159355430409519837933407437050364759129551734536151167730402224977394622211099190591780199324098591516580594311791740800218611533339838640768082759716612526098385640591328517991102991675598258314031932673451083948093109583284014345748414936908217463112856693421343184779684313695436694066071766559138709116076719406988230599433608461377517966964878817737982644131562736804990908643784816171663583212001430818100605647453535227970493802706367005671030867879658273140455414911265595637136294567329727756192934987034562818089285066112317587883441054634007886069218876604335849219572588843804641238767474491493484513142030948522796596733410827326027333005356152691548629345788381874095906152144951804897450890859469697998648764986833240560)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [350532046021907645019869583586607180202523842620643008732038341730,2337514925536680037839022499038,769311085983241385491556669554164612304573354122061175,1279587991455373225444347238483499844806013,2228535088418015971499210843574,3033296809454758157458734446529413174855298497298199598721819491608000,127826339899572243866769536581271942185868788295168039980862573495417172166186463967225315,310720796424467720133354985,2387032521352242677289356568042,95651023389325175879898833546283000073387895089012297940412748823664540578929810775901775659944644364308343644279471675520453939798886000127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5340889005393199938965928499465235429721420155689000807898653107482734904681131719430233623904908682777679512631425725538923110096882907170826766743368243804284882696894107982800549552019505530218660091277418135408045160351878240657781849118210853306558540625027606995611272209668770905825169777948202820887747142473719542535301306319489174192136146485623308904636065093794815499016145449615803015168025800839049949346008190127678509091471433833248390497232385506646843467360409956943519626379304048774649974307362217928214592438453947193889389226181310305648358734431200818504625208290270983548105386329218106249235926165818872985002356566125114709156386597366948834509121685567976517298994883020478077241037247823887187342499357816556719359551045622384677592357102506500549921355487160342100117701027288739594026152089399712273264059529990202892898667510356042623574957727321976925258719139571461038438381885894770623616754692438280306720184479390810362132054092306989889454871424053658020791803238885151280642640340284654625839269080752227669704518067136408215638636313175028970509035844471580945869004130605869442501104734339439485594991195528822582520505076144576773798540281228348657243632659817615126935704736393896212211713101864259740777289728686329190838520449004790744131504151278484825033631994684537333329429265454166337640507196322054732539809364638867410880355792839778370371358967604209809198128377608786398865032818580558049737907707990517644419893128917007998282683350318128061535175356953578204391148082275970927605146458189309746221699379700847937309772078949661416343752420707033875344813058182749299811561498517102463499475196341512953443269652395493841493858643437985207016391539620634295752787060454989472547460154354296972725716012534490369046834692360237246187243298226995013307595044325213324917557159108390293038507178941190496630851875099746895054976340554429808173614508911352663291978178650106067651461198461299716040137790033402439420111157625937998375285932210998270758982705565789166843706941395241416315787796743621520112279927009593418609591787777717778157717358406795710549267972686993844045620492527266230154025841966619988236512293612429301596012557549611063028849083792876006692228119790076898386938925411915982960667176489857121732566964721981986867813001754494999464720019314124221188930837173961717523400889706545384878792375082705638918118647332610537572343116257724953663996311023129491217483520741185511301122340985666238609216469386756783720583374789696370754668922634981117859846739622699023917023682383691391908564041885758965667546159867792638853843061862483549894028639004728524385606632767624641757560549391942236759122345696679069646452020603721334251659673469848092718539981899907078094162489691342141)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769326797571868487035294427134741535986917263119656474,3343403663823052833958316611586535251695985706883020021075001606055454,28383405286197627828464731962833885357933392636900374617414356740072187424,1904726516242444869303820390584565920259818962604348401849680635955086556350293541,15603934657904079236942906167908518820540995340784141758502280688463617842925345351245,8578349719162151968422895428200750254626364895820846910242734877138290946811737340614891587675787,70273440438483707793428855566925769327917021349763737889891290259794980161678424972872348755727132349,232515420487338034522188911836942260741434001011217743487809749026707363243713,18256347677705395673207877080131268,3783299521305122785448399152837,35130401162713955124696290303715018,127826279191169361812736070348087672709976917281535137205921904300146605523072007340468185,8578276385866214702857698412884254873805648090046050822250876405053618199484877329500145953187835,1312271050470497278990213190973190764701695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 373147408693551318778422025602237110183823487503014733293432214948045799131139156919053107598901962243354886464491561193783188002734097340190548121980031143796491082332002207019808146886591900334516601818712420548603671726418380167706706701117619488438998296911529937606798546865298525265224438538862966744897807228377561051986170855856429285965621883564301663216913168231737007229864822217761475298980392270720858181466574258930532584580609043470886492334448419335918191924616729197528993466104960251346757728336294204996488626087317509323927228012780144408150500808712322998252649145220490611572435914886464770285237717012187515707345003425826711223622997832897643658329158191721264654649595805501812524248464041939500066656361820849829256555239190091377556832325043112716023794160209348049621043854676984981463263939271234201067659000487245223679050367028027561605801450406548587038847843985239584146991711071602541088463420611597497343125278610699542868496462436480199500154887109762289341953337641493778283304466198210738690599921017506690256490096026644842536034229879293372141848639208918405630795514710749875112689342829370004516113136378514165735906306051739138055316579249434212262233460864860942406069172083984886423322377862197771003858962797158941889774286473009276491720159860662109546852887032672594711317128915925348707263487332659490493216106536230700704685610838179971339182330067295263748093053464845165426015662678519918150586423487931766973227594048694706676313949182528734584033727542200891223601311910679630207005272710352930188617733692134742808206041083946060637471304515792078576599502959876222079896254801250048757266603557026294855775575054465061345621321836974384865657568557980042951499909791018964140401046923777822555678823789557371594134153645704809835525833090605071004767531706367334921670686413425513902223684668553246709744219951807334774298398486004607950981936119653274757360457024099505022962010952445607297939413136060692639996351062814488327689046674459687306934931267917676572291218353591443190752836016338440244983204572940702829180999460710373445204274392641862297424858128763219312711095623897765016147356733739734561086633782500573890421541233838766500874668036967706297619058708356299517825274597323818576516632963631418636835074378937976208731025197783870074610477902893315248975622618098313235056304828097798626347867013916916639394008165983828142691525474108038461227268490318444346886728339136388474621462633462810962345863619259352224245532760695741874023549895459409970636355317351132652551758987528772267200750470691804928290119000262478822276040514107458859764145539966301087179153785416420502827266108456619059474251951937911408811308024307201752974238442674988227229008364059780461197181401049388810870443917578076207168411681948203381699101662738851970421992609978281062210986693363822501824)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11463628500450273914153804516574562283124861269,696978714916070380360382073191302124808535,305886274782577214113622360,422933242330383646920851594474108357963245800669351308410638739802,504140810923327572298606939,2357267558304572857429726275932,2060180080992452322434877008236,2228539926335264039821157902701,3464723423825426878454244893862519806746048539171574314290712150813062,15416364608281867225941056737028487,15603482565779969682593490915144501968260363095877540177722320764505701225545690163594,279289906552890390252824981,27452034198047490156952,28383014314306371836112952961745811367397128961172157895846874872848230825,1743228743095197694121862146475,1904751847087127795688538366552372483063080869804388408780469867564662135712557493,1842262738935684133750389156279,127823729178868607014108711044087062518520073428921890278094257396156074732896823129582009,307103760846097398615812539,37488107697126567356861,37488324114002409990594,308313128414886849001105859,3464705324882283453250052973135141516879928440527044248125470610991557,6302382011007831442193995538383354384068049660043687012807,15603942074026870323162122200858663787268726356403533065198287252156296461051671292380,149555107502112133697378280161702848996,127827554223296069529736021766493493511867903296772392833907755447282321751629719348881896,1225144141570350848630086652666520898120171,1904778085208358193745376245222004856844326947803165657372837799119306026243533292,26566410085638272362989,232513321763290286181068615025978804048633153600426574403324456525389122939376,3424327932447748606291159455543624520028574855011613245665734758115832,85080409535653122602621742087069280761,149555918976777779456266269248916335102,147561995675193789679855651365461633535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 663273515039365954417792105740065471450010630074194679742168303233087927485122668419019757742722470882442245372421536144385448546843092170235079131985919527633641463193277971518009074504333303288773384150654348235626452487921796015928054417344607630628517674974393372472105361203924120240425036802640719547401497364574947736105284440972936459717289923025133795858356179695366009464497767718000839538747338843474056275015418861809049974401681880307431018200516310820107822109433653610777741467272809681104300476829346024031833480351334109450313904681645952890857944912883918718311199413058819083221231010512550842007056459903960152356328558027901838458962166522341881146252190867277911144583546062136190339164531407550742666444619400353097487891829888119406013915808748660880946940266361960002813993499414266138136160950389881741342912234684337550691600268778429336953609488511001399477130521549790850353547747971907497172108336419251789098243301932502458446891630919280187544565252762836110922137408551326616979762351649387583991882790994801855790108120834149837793032039463114782608018089584762788889273617229946515183884335254300570305343375035363908411111896301896846005576538259852572329742744875207206519607540150746314606692808067233933897286443373316003469844850326335886228257461989535964437307564604640242375438575966898691159286474735379729735218850716172628976909759454916765735636398893021749045664672162665232842761470779707993095073608814853564553735840229510969565499346969942158647861323572038529700088724566185722689182211114947870326350111811806865591108922120935430892747810755104123377077955247767213127407693617837081537191866263288318959499471560578711467443534912918496681644595810758898502669792390991230119857928166121461186245186596639960552947905569636531404819290791894275835809286907999916885616306870270760136442340459713113590979091965115245223521022373230046797770847345380467746106353745899853163586181225386798658762501288242458739546844772797451397039713468733919105878979143688278537424226635136278629896699059528805742511278408262728631337551156626664271721903150768484562323190684686082583055849711181587028835755714815320850871013951243882062915337931638421705145257863196307255971067607771063590382099792815454911445598028673757594965257712865451336061704243661580195902965645915090808941026490683358357496365091374429550576022450153006550468916284837830182189700340252446149721208489748256114640886268992403641524932687593607947176345353718035342068041011955746209929514329112281334870382165342342154533501268985446598644872892075501376919218679283741796765355839782796369533980931150839517152679869863755719686244135560196068794324843320063788971170564013415968123235755910859322573706214593679300864401175116475969411849726638041755843455586621556312264774114966714457814802246639800996327866916747576989021744225247527511584118315765)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [284121477454383237738670853,37488252056408372062982,84415795537755828520043403888373803786,83086567542033780774400414646629870351,422939871072439804498809191145327124777508396756018062976623586217,51628500415006259666090751385094364495089096312883384108886954,3351078393316223916,35420847241015636306861,51628402230519513980103668017602275793422946105936480010251182,51628402230519513980103668017602275793422946105936480010251183,220049883060762597666368432,422938665868882664281722772553467603205899419134959678250015435697,422938665868882664282124202302588689958783023321829798044475763634,272038565226472660842097587,51628402230519513980103668017602275793422946105936480010251188,305894244640800547561450422,290169648056909019190176696,308312981921837736203889593,3050430545531222493145038891964,28383270470005229671921419222366951794403746108238352366107710345549097919,2525695107773648283055474551744,10142403245058523408777011075525578,2287939287703819239665168755660,249914336579003946905232768219685202894,696978714916476429529413804364936370367440,299849025319003227543579601,28383216540236858839156955431960145676387610378316844201596401831786752980,79660314508728889415667009290302861160527194926039,3763488851832612035582506216409,24340129601038762897482166049319898,3763492480381246611295070235611,3763488851832612105955277450204,26566410217580742487006,85080409565397534058733907458948475872,696978715322243524299593896481140519775203,3464762924773967288589236276886056348880697889419878717071398836022244,85080409416844729344488270072202439655,631635859755516942799583328910709858905064,2386996251363792715008245804009,3050424501787622185336264338411,305895130102530490840787948,51629088923226966844720213973089235625521488670946219367771118,696978715322273227605948756215245447375855,220050179631829449866521585,32322569069099636370418,37488252021223999974391,25680461966938727558137,249914985735011543939480790806956747771,290169058301530614695242749,35421784130494945864703]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6576373904429688721146294739349613588027911229142490097266203263880969248224229249880814029796677435743842810335111607075393181241256334426634983746126886833099789607497691648969317482790925471019346637567720260764719236480241465676909839380328991754303795889009191262622754720359026205852469974942625104187353109883259764430005683243719732849366249762545020980760686803030118145196077328986405442637720187713862265713156791580409371656350508885943091908960993368244353879054166984571342278521040654627792378238862745196059577872231090109922409563907269742287030161221534043434008757906871413612579065708897337903325146649157219694941718754594650908407460180244035358497558867375983121568586255784393773857164934795799870666716774033391064428867384468646950340808622146712660179656830033662010526072757206204516124845172501868985063062786833744666790162233104858447196169467555516466121120103773503870327249013909445642942549531724144083527917559253276202301300834721269675116244185366523701978665999758456681041842580543198521075349880873393399525280543335950907336312591551672698841942670635644512353005500524794436813529963664274114097727469180578708603389978220676766630327165465923734587547634325601556682696112377324286109625800515982270266705059138575481953217478609196212888614691061693890184479321682843301802992364974466254951265316873093664188652277753500523499275753846321063889539388504615638507789337576760171382829104674621360323560570019654816036571715299742703102631518628364775572517332325803818567389194498424755875753257455362531202904504750656498070514500690747121472052096899559465206156627695468858571812160217054479074708631752256787249668863568892511012442184076711536335318406180559381052647122997153376813427044758205304722111484893011708042352563069790087816491351812606414307933073186636382856868532649312180617187195097311116548127928771047019047691250219978250854769315541664190725590726951669597346128128052007662851643546801407744801264375646168899996535143000814037752195937385454807284944519522134065687817066822167225832239572184730320801527737044344825516083526522313987494694478606043793875059537742202179553808771902709004943293216164353882741377050622085614751074759002983880253004974144814032935211925026139596146512670907127419939842997021943027594124500381245937812356916532131208891111846325797014403279364996442529280735028809645951388646745648117135776127570848563240756445799680484386481291442809966962559552409278117495519070396255676143047510359577147950989022780725634201607094884614817900957616398305980407961370703471623286312421615958945554433318944939485888378230291935875118729605644650754494598576209010620817001540069574406745317297390201654451334717678439838119378339456306779372525438010822544528230949675061783581604101244669295630068946107699304205453155829820212844723733143632843980451228654754215943992831572099471510277390583177068802125818400347853029334729677051178287636861175105629300043589355700796419403092905394743288)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3179155757435102593695609924609,169496854209695344951338908558585834501,93912810022539771584781897191705457593652207332359,307103760629918017554525193,37486918810581583506444,51227280879304422526163866304522252110886797261282081969318928,35420883269812655270930,290175846847588086878776339,33832128924828120053757395245607956,2003751407858846420722367051300829188860951,28383027804154339742444202846256358390221540446592198793089310809914256408,308310915688318925056420890,423142632894712304760728603,10304702135968403590512628642655261,232516303614274804454180071798631139758528840303608632927326942764545902292001,3050424501049698372592063327267,305885831898583260891950116,6302196418201679690492920767424390242981798006966467275824,85075865751010491087161078162454326322,696981373372557189079511717144487114222644,279811905220486822755186775288039222439,6302367029883915215783952958222536729584707775560063233219,5709671416650406860326762782375785192223583686,18599518476948642483338686373345572243207269834,305893801648711407458758095,1238086333625235969100424719826,93910044675688645284239021737206611275548461477334,30830500685095895032000235791363543,85080734143406169754506539820304936411,3723878398533368230394339831260,3763488853161210035821708488157,9817646992406181923368472708722143,37487062721259958021601,422945897899269407600238194623635231513763743297467286815257243125,1248238233437050752780285261202270015017896678596685305,4278471909355921905637562002939,3410844667300069116856644665837032866027420610778100986713063962291711]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 874928833690987074981080957198139682802124517367203351052820298473444029817743982958691622328391042915737552087990404029870430421411790013153106300889887008108158983781336786381017089292475554587536607509113597051349514938723079187722304521232925941886470675452763369071844285035132797182007819848904363870456235710053181815754652785103632625221991690427831166590802373061374825908806038358710335654011362414561602729336572559014780299921413511642010680912876520506589338170965845900221928436768907284026108203707306013102092415793094932861443325617100560138648096469396637497420450249191138156792696368530328179177859615048082738528533553592029248183745380425901480271892944829590852599747413623211125709100607907467962038340869225880074864284091393118696894064944759011938478810559255805069859454925405439099658746234151098370011145786513578919619155599962974456828443940202199060820665905822405681672417284690617909138101708514267291450331716254030696631535053230940510413408182428293152114245921904714069691477917234109307979108497224591971492780018425284164364389916688065202595026261866508758004849649736459646978505059440679719301210013509884549816203873586463384368658357530671244883288507205129987274456883520441209660696199306926504827195820311883516682751233925968857156574357055464750435927672457666599164770067478705514348661574031002167493130190233867590925895667276496223496052031889778370258462787379660664759054225491886538601070382186951124105234234269283727352211683410358654063862590290637448780106630350905197443535837597052998350434193167794390368098343299302935775746817989858951437829814099597928324219869034100064493173732982974902688900976534281292291734934768530604521062241866004618154723919630872838611294636738845222906242319305138628951926165383598791670751021433122579203474649113686094377437705919864433035142312695722481975559089090798678980232671668911550677101939644756962532909022889453688137404061196406746771947964133939037866343115526772360685944235035173544055181221023619673487107750763333518016496725039904303749919907802646569705289908068526740935281265060373180098124061430563419774476719945139064025386572464373634165597201632784213323683222588720305791639625927351157008460719323531335093946433347215741750253722820577893375709760456948720517256820553346136376382762669887621548640390214096732708663505291143703385177956900030881267766189190456260843498251406530617765035343936445215949718939903925527445600367834057345727246021549021884346558168156428690181450295391436593031726299317940823003477707594445427853631796439984176797530792995450926827784769036035816632669461495118406873587882092304814427137696348726223345439386388343577424919989784784644569398161106834854195126112891957508358325330732766630856311608810381991304992520909115670214821808531610511339049041937253551290265584518996549862365600525326275653584110227898571274034927293912379261816539665683254586520835773259571726924890984443994309682)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11463628500450273914078850820484416316803231399,24015403004544226639022612706078378,304675872088281061843185323,307093723763539117211561645,422945898291716988915275276341435667026429078683760011436847181486,220051063652398709582245551,79660314508728224639409840003153045865419044466352,28383391807861362336687839181086036306365044633902375713903587762381958839,2525699946428766116524559085303,51627593042941651972109543720948917098718860394781153952706298,51629088914248597847872889467623874020605991035211370518720253,217627899927345770741673726,3050406367162404153156858851071,87698573541275432341170616571976197683294118391557,1285057764739137986846318266861391209180935,85080409377227021309897257387905953549,85078462147038647871397899326131711818,275661946304400851691810671,51627593042941651972109543720948917098718565192832779071434680,224881454268557395223293881,3050406367162458202950262370246,3464769509202824340103824033435876000569577346195634035781418387156975,28396621405951763960486484759195632,3464771143457491113714851123446641226988345442107713050191201154543614,3138913077494453418195838440047300806996328781314963746815]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 22944433540289958603846774970690025063895388449148854755162659003707826942503332703533929930163086161108999118888737891117113877755287129157933357182260935831672392814256325164765516999925255703324940515223246570361781313934998246473515463398367915588515976183695872763839021854094850138000754177658954132959572694601875220357468832460446951664346564773874146736078482985900358898331231439054776663839184980632348506334644209662534105331223264227811540312728152239482138457717213539281901591697735652482718455543763842339919688362882404501047329461194120636622865276693202599914097543884211324665319033095265628515450234430130051323258529683654329802823742326503329786379209210106523050795703389743726014322150103245626272947133599030545609558938895516338867941489749607272799404681607938910577664215066721669051170081894641656836352542407586855104482919757883339161837510600669245922495842154566736359223884761295104993105470497275900005790708382693072145816380584411503335860062433776951911447179456608188291077130804211949467172330270316680744813837247401783780126561930792843460737163994084748505164966153094394186304375351156266534829004698334077049688544671527404262754108745235762539758570261693268330451685802162226849980556334155890406916862020312618790796445231070161652468339146915139052222362900865733135644736682154835688930142809721715983645981889474150635958459872318165666646899716313135085913918843508651551882970070592862339714978999904258518608972198718628361720351386769164028657871611524725247986470252210734517494572402208004818421106910556937145983258949292561026885353573345645348504500835751868702483186764268460673295005274700608271797147700934605336149655499182986058891644320439007595464340934829990208894403452577494946644270693320688155419607305029528295490133808510441419118100846139851426802851636841196282974503218996498458034147747975170568829000901088401346614840393481345639161223889613578363523116023189946201137765934847556498594800851826555809091616070052330906461027277494531124691259390525936451570674112647541811045230332151570480828270552063754714059433759082817500757874399356165188248211336085003457129755390889321719767625370101033131580175496333616412273946528983599085598592746946744734703878703602105336870114517290621505755747086034769069689886982178836302669924604492045765270802531443944137345306111563908252194903744661130140710022864511407804329363829347882847972699706211369350889610674382214429843888551096265752753718805202222073435417007205786960227200105489657016270275518327922540775025003968866360755807292656650028255624291401418157935821092343177423420628447785195675971248715038827493301120011151535317062563111192612795167779954365246763488259075773947107278101095892478580503597895124766199244940896719789217766639163060314065982254298577233576202826407441560966041782604112607175802578469197102095009357806809657510906506378207219455984985179581365247043793506132866940)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [232510008790227633105300432437856198866936924621267570262524369357092765773824,422945697032013875226453855349472053932213708616435491029696557068,85080409446566170472139975737039695888,3723878398533872686337485451282,28383270479881270024627760631861507243817815033455111071531761021047713830,3464669120166117446203535208034279356475339867970505574522806528585842,37931064005960353722483,2525695107773648283055474651252,2773169452988929417928004317308,3464762924773918203834232894227918508829080097273609482834327257395326,3050356800613450073412544409733,27585226001109221282500412292345990,295010370147117773816508552,473917517606792294112374921,22828264205644326128074076026318913991452112714845940633878548114884025972889751793802,2282726173054767071822536262627673520235215001783437062793434158951910778930933902,307088411101245885639864466,270822702007711306288640150,422945697718697604310321624570922075718681522403013074848467300609,422945496728842428667266073156992770901324218883222034449626476802,26043881727983903277318524911268122,232516304045696487734764311167211583264266870368705544566720787786030467952926,3723878398533530359980925169964,696978715322154330954464206320450073669940,28042221911050895470902,28382569432400834119221534365590545589849587134120673417482828879526768951,78947133620639271999308994740274235995778625044803775572881720,78143664598509776861538013694103654694517523547912379155231033,81960142453624878765950200914778547623241423910521355956564282,79549735387236393352637257776266803719458119419847166703612219,80554071664898262274850984083980030346034496290961412225675580,78143664598509776861538040945468286442251191800287222972723517,78947133620639271999309021991638867743512293297178619390374206,82161009709157252550392918924956561200823031032369361243484479,79750602642768767137079975786444817297039726541695171990532416,671417486980095006850664149354994043203869023617289577831454388546,45169180348117432831279429652296344909502276844318312075686909187815846211,232510008790227633105226848708478508812924352517521912243473117752377064239428,78947133620639271999309034620603050470069358675340562380271941,28382569432400834119233508448505219455529912864016779580237745568016904518,673062991537416212892818987837217291869526819316667431759632347463,45169180348117432831279429652296540913475094729191136477978200066561880393,28382569432400834119233512833545403786823146597008975696634836175122805066,82030480284616405738656368593551997465786011433825148620831859087699300080395459036555141796327469387,187009140372638319641182830808408135081655936119103645756052019426015604431731670370169167,232510008790227633105226836733299334171932158980449079742366000315373615001936,35420342837857370812754,3464738233366246603886505143436821285075236962185823643903993095663955,9817805463238320359483404221985109,25962752060549764244564007510258007,233954512971087010327701327562836816216,696978715322085013565819142712830771114329,1532004245363830309701845774521785997836995376725889858779264724097352567019723069755547070810,275660766541468859901915483,33102090922442304257551995165159772,28383418687177502635988660835881305760754600303281760723239900026491547997,1916702915783829464412121803398435084120415,85080409446521439774074362295673827687,631625222361400860412625312357990850507112,696978715322273227601225777172449145663849,673062991537416212892818791833244149476005067498585384841635901809,217627899350856426035523954,1154338820309295081976303237656927493960051,33059159596418252845429,769333376291756500077218953782435385038490880894218614,696941492232277949033013959748589122793847,31732093114755835900280,411052931922660649335402873,222465965398034549938893178,220050179775944640357478780,187009140372638319641182830807604543411989396653548680274661970005317996203995201173336445,422945898120041561339671419393119501892468731356907342709782393215,4040782583748739252703300104577,2379065191300214146414947444751555992616455155544989528269107184044244841122705800,10385792160306032874743317551559050,144704362517361191149168922461801473905892040552844,213351479115639299944514897552012358034,79750602642768767137079975786444817311547869484835035651715479,3464723423825328798739629476975584865477220280183756172780015905681816,51628402230519513980103666016376672920772201546205037454963100,6302295194155214108899373293014730581148950384058232123805,422944491828480680983747198877902798000840695078491900739912118688,26861594019615182008738,134469257745065513670484296838644696275390972834213,51628402230519513980103668017602345118065146087231875435114922,26861305789239030297003,153191160296772827974616801728502482517989573149834130301644279228886802691926167740690862,19148892559434359068941996992377263,85080734143412214383964900943617307059,1904778989392235718091569833482609416956148782798499510129705580199944360557457846,28383162628572855227892834572643472489077756763420882099360905986810229175,37635321559668350366136,232516966613302990684339800980996830316012004612340264432617268265724429644222,6302328118864099899478985358215167215127395906761813569986,290169057184637909523608003,299840463885670130997113299,4715970745713802042220103166338970090484278461922688499908332667317860993027813373086320391431056565089808895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 38834443985054178851477940127411426090199827854232421182748914784754633344116153979753060971272305568992009013368479405338737842552967166530967051627780380296399743162246999237536199385723154655011122655724112836978537329328231701607632132676982404522775724773025646068741937804240545820480340824914901216531448797318396339062949024512812125675661197874285545562305591049596582019433450649275686507620999749740154081519523938159300139691016905946089129489424279282241830579603672251792596877137309232991969769511711093646973344698343447558288900787417432602983476807220241826669081643305997000372785599260367850958173785648837506318677638790649638662354463067299333759061511056205873863336553768219924965459030409352078228727759747070992729994428747474856520131748296220599231930119720832917119665638521026634794795880440302920991821412126757520574155293497091736895245118039034690366679089102815685016408404003916919179135869162384528838617484888475756792797569362323087343095773187377238580940278374589797402257489298855016068230882670898749742461779530101850730559838816193072563600039339123408439268781329936724946652259772763529338411152937023862682581919196868431361090908151052424859552532570188542038856097754247415977932378377332465181389860507109240717558082118974187067275115383823247288924524785248134990375214602248184979248648574802819990233222706071411072588133592515258187546168018911891223163761652327176920138856603042911945020264867097992927389964203165641528980461578851963702476254227915947217631907021141558107577845459581488337649432428929961893606103394645007873632101777495462253926664419245253154287754102785280630020832518994508796389934019702710967706067595152832118741375284884230389897100976897411356884811717339448136278171564113704620468795231338605924671892457433002792890371656642867920995193719384340802451858936190233647625033096223667272086721352934021903588849340358372528195741301435205965411515660204392559821860459205436717570107216514018585767531167114081466967470391850635164001171571270478728004522667231121587505281259202948496997377370714432047449484174985759519145525899872726615151701463428945655898526620827718713002365150370909947041187539145442110416820016338657997151782989871829001826680950405141419868230620096071969445007793653317488807392776870207180689359775637483975004690690487966930299517603784429028140260122961842724030322876962266534480774065245268465778129863848356523993829394949795127301528092929254308439903056480506465011245957320160099032909867540817919743076957380200047232875930736995744915670429458775674709687795180540312183381551844088804007052301056888612849301954099846232253928641759120300867065812423794551925834621300956394459229140297852600060323254532613553353584611933981613322608345112306388870227881398647521504816646649646374297538551959488902300008141165736937780579521563097131824658973432670588192722571196758033657003084847995059961528440506999891875164243820073328430629601230928377525290967706611746247742394212549277225658801261120695538723914315516885676055521747514578276185026456468924441624234175183154751824873446249513393647962947639821309956840120991177380939898559622469132060509849929217494079724717807153159209358701703959656613107253437398212067717412760084644785112837155739731903945002285981809308)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1851221156783989188807646457891859437597199,1904778989392235718090565251999670679432673004250529247642910505792668702230884880,3464741531808209854709861776444210938233581329228070424588586251629073,3023906820312293209756283406207973848425218053174066594426324332311220438403297813,67967944587237547985133291620175061482745346273817,11463971551604790058553810532699351082895127078,304674986644565524322431559,1904749131884874032623239056810534361736343689458007665501721380343420291877089866,25962752079892577376412467714372171,232516966478503257348709207639068832578309045622093804584350044525103141532245,232516413745653649358030757196231981293768799515074193448996165484263234253398,257532193477002053305348695,31436620943808122171992,302264663042668083249230442,51627593042941651972109504508560762356203695142204636880876141,18700092809664651852370217063543993165003889602263144797712714315422330608715252773524,18700092809664651852370222688072395252878553187487335969081525557822644252607602897558,422942884081248844131775889579118305701532821609949034740718514843,6302196416374713413615274820397470341387706390213605372596,70273941068595386229904286825687005043880642942701594019786336075582479013071506884073603306923930311,85080734133488140559410610212701123280,696978714185953157066639443543866603254488,112906711155224912099422375519158583611733046342578,3464772800211938982515908075754405043727720445141553081207022173467623,304684727534383512554189801,232516966694242068850002409342576163286750468187445868382242539197281921315839]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1424855851423628635756054644614646482048132392177393254503219138054308676154998835359616003107033981416870553460717068980614775330408269347936476892012260297775385913416153279058619386969843535194454294005019835747351907794182363923115699609128488004553133741712502643881643677394355302738347885116179001626312107936214813141007540916861472550784637112212498185283832501955659667037914415005160600915683766477880475329982157612664178751756770722016759389759554875675773615584743557988721348785048606870004935281480603913501840138485117197311755729659676584313362478868651950428150253339684931770633967690370214248962116628627561790735878479561873550963049513569877059745405654379735856639991374610891472331931134552789644257248338955817856082721426255528630807666866009140788441714103679835525960107679399240564410670802701504546698089633669472360533165403246937197463772887607464986808415864245275976792581770818513795529585514976527681910121428274822458470179484772697145990076648559770395910945001289077463584420290243961858149409680623037036679507882551824687886338709255217245641345345937204768760921737918530586871276174291034006136868746497910191702166266416800934512596876766266427806673403185790324027035280813287820741210674857453982659632014832203185560540528855567093550574473962528511812242707845868378725329075728511794126514595082783466156552577682458575753745996730191488183904630679172683418637050655663483763872209734037654366859193686782641494622195572372500636162386801003476617111123777267092859911618057079607216680757038801557174314298243894491843712118728614033585578085841967755768825441063818418995151715412943483051838755927947405044459002454607367693033208194091201143526301887749563602879658621266882174494057230348018749715481752859311403578750328698377056609850204638666099601078922939054799908029696366337284282961922385434839216455563092397224472146258287338809049289184832502998235132711296649567238765118795214574815187944778288108298368517378732879018419793834199546384611353781934019270338743347899675000079265954902316382721798231610959919812884380520257352048526525415446235259303524287920556111182467339299388316850617615752754351188968988225272352758190759916731468207976242231704505270566374378641898017727528637898839110754530376047941841900199505931789067212820575710526745511769733257275801939955489969946204184395275707033316843322126329435674621160228524415603918985498071313671367681631203783144390620528202436165126799045475928150599853206342961566034134267648803715688448533862603234826645292434771077241010112088074937832204699858640373674463909776432828434076795015697287782523782559380588306892163430073152715580452806580396753611433340990361209238820923577526721704040764474956670185581963697784045560475932541131122577806907885951090401076393386333585699849981398305719840505862004656069872135395825590806241972592409316808)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [289508605662722889393512733335942234803024695003895762753401044867154495583257,16772076944665936863558944037448405764874744860,422945898463371457826648935028613896939418999651068491355057468448,10385831759876343176705040727323683,28558900509164714169729298610041893,15603482558542190759105505203302990573280257540776267603898998233382445557417333666891,85080734004733909713259055522293527630,29856974723800044570495393638954063,229721734285345357396653137,3763492480380868238555748086875,85080734054256347578266549797810123959,1904778990827583244092060889315264202920850303745276947978761514278162575083353276,671417486980095006850664149361640507889514147379913198073543570829,422945898267200039897438109964448070552642170269520654242176480721,308312833789489383155119570,3179184781838457049551477847507,2812787174748600644567533794773,422945898267200039897438109964447664874700850667035380565981181426,20284291501025963645207691471435251,229721881895335532666107381,64283824155369255818583768410913272051698919809317059276223995,1881881656486534706403998119420,10214775880296412068416744786920295629928478205,3464669120969635580043241942254892204402879474508581997602239937000959]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 23848754053725668434326232928178122564617938939542986925202289752792990071244629892473570473189282236737335136846434903294899831032924147954483928930386073755158367008026093165069538919174107063855879669998849561283194674890962297119388345191547332670001805815868194956373410474815853247601287370634761644997610410561235046680624126487728975972776648785374366938392586117881708455075514644012314648041700644797339523484968172285192746975595970505538646428202626659801696410450414765863582206297120197241757809426436697500139132589236913871322158916343353519246512234676662323686250389409093272727220702823990004652195617747009310306474939313379556096791245551946558870954138796932114441182322177587926652239525670742873607601030562925307390031167784344303240313725769907149207800366677431946789035412775745589554674550134437913081755446143652623491028336095632374716981056851692488959094752761007955851813330778248551131446677644330913258147809671883540880134443148580192477267144469304663646263686379869818899586737535305246738693330953132910126907692739124411397447140180289814779351900193869461233666049611503261904986638809842294336529050661575997420946747045004729557115714299445897798732096868169932506818882261598016353906641172427762367900646930139204357122396588296002598138263930049242794984381751142891041444659997268008309102089348753084792157237468517681813099195895096356006702865802028419984134086458026523209014733637603637376035482174511988973770669531187132815159872628821314361332302575688409008330919769423688957605317227571450496269161950191784253358820858205238152544906166518973765561659901863015181341236113467031262068081029690264632649465173656360520694413792786428525395552859325198211973583920728776029987176531505852364757384908115946119525011983932253082036636331608521844207274907984419308929333650235588024320239229482039566039143414429685328519416872965538313362032170292580306519530742117134615937675255059766262783499312679586115643180988991383557809831232097660584369896066004594187922705250145017767868299441508555586687975579196033777994425955363515868676711575373530447846759042283676840262642120202955337495583130139468885653854205701612105768848535615633904281764066075710971844510003691594740405108588826502641693876665249404419102652410620281903547650983105346199061415892194236571864928519913751848962568432625573832470366042604058319343865514006655356113107213971414068886977227069862152701193503801161128857016043108893455202535453661389966246110977485001964262319877858195409816898401454207569491733516120744201251669260513848044660421845577339277229513267647912354623065286679429418501429693922813049694140041125496544808067826707830381605675715719734309230856818504550668445505290891825985686818364089622821104125966151238009376778582912624538076146220302270901755084040843007829566594628401006356693511002113097481602535941846484035140516324126997396724131090332)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [169496853754075380578985715725434172928,28383418748061974725895413890529945377991045542494139587245724556904543750,696981372966730681650517068007222308419079,85080734004733911041514707424098825737,85080733895756500629881883407323936273,696981374021574484513539423709198587573872,680645825918229661659851106907545137886836,85080734133499023252970383310095791734,3763492480381246578311063058042,696967412583883564673603673563082477549179,2282726173054767071822536556935672728775904249285300002858487001088255354462221977,1904721992009544770398621240661518796193917325706119664823606636350073604304746153,43403303841419065924728740164632103696096189347578118988526722895114581678,85080734133499023252970383310096316084,1904721992009544770398621240637572091152626635038372328503366725944335159218058941,28382569442275268171689140875424075004262757616855253294470304300910163646,11329998217937416502098665463866632720809244351,28382569445566478276192716740239314354097189753002407471577211751975794368,4129919095048612679206235322049,10385831793732464303987615941834434,30830530399284500387288126004836038,3464741532411204006026189741857564217101934020446254749404707307828935,232514647302991362592677179825019035469505731424650851362791682594343211677385,51629113308450475752533946290622685369998173823087389608687313,307094019776269566512969474,15603942030598762580914076549022089236474261175077252550873762821346649745595292366599,1904776270655681177299934366691416010849760774198548009552492720684916988552591126,6302340107562476950673283414510545009403910073547278432026,51628770029449321793429674020888465051456643262933231779886875,270825949499359412725266204,270826833519922070271473439,27451998048306876823329,37487135018548069381923,4107678717906171685,275662536672268804435392294,307094609675629017053280040,3464749760737459634185895654474458050025040235386684414195420468524841,287123632921345231827787419304745285419,232513542619160219040328152157317241904570569355651421581722988798390595139409,10170087241719881630393293741235660578641721170,3120134562419037797125801920518503678370856232866900788878916590817921890160686943,3486222926243858164775181662051,1535532163401129720856393534760135969650534,232516193550364944038993062815936594281513274413470353402734641120311732254571,2823706813971508336841460198896262634266485072122860944937905175757664278282450796,162183666145628870042725544627421132654,22828642209825371350375499941733270852059517020357041561472741065105504320374320609135,28382569432400834119299369193761929138490019355438504050186652745593993084,232510008790227633105300444416689172349766035881431399771447308710525142251393,374793864665728548914575250,278653097296724496072086961092435047234069486205384659936746764387163824142228,232510008790227633105300444417055439810684774318848039233867043760075335481238,34156726653449684099918129865209752,220050179776080979799324570,6302328118864412142584855484926977787600277089768776316831,307094019776135425557215137,1532004245363830309701845774521785997836974417695704475367048790410242478930567107779559045028,3464741524375459332006093092433612207078635241653548395001449964025786,1259016057103831978940598027735622769008058598413711125528655813666579494696634445513078552511,6419092497701496162116570605912888050506416010855895266790667466819977547104309260145758732367440467190835223058681214841434792834681126653471700991]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 236594093156215772033687380337963661436560145717638293735476768093032467541609611588615308978898959938900846877261324532329415041898001335218497270557637327742254207916530130973217469844702196440482109163804626523670806327761247420541848927753475187279281092387189499769540040707696195635490609547986331419672726034043479777337644772797344749628528244058615250597754031903911831747948323199838406436383596827188038498758713673431375713479446572067368550260866963085268916407263685841415123965720311054202323912114754813960993876087731998841631904333593722524821136065681953587163566224003753849586769792355848425365540133648824002746896225760029549150006885348702804186300665429702371309775669982557079547370634089237968349844449798196368052626443751395021853459413939950831092333166706899393294380842067393292817685253225166397708052894351250485631612191990432192246766491624464883064669334157102381280977137544714776859059864112876940804002679012587210576726548303703992908876945739040123954865339476444427178905935788289448932474002568639843961952957097580919390752948854945485044365395167435173307188462854236009987283408311339974003174536063961316215122550688493144630534938919706254863301297035053591670191182665871574671487590723127729550078058143139349601718267773569520403426244127202900771356680578049791612649321826487074654210510087132646700787597798654295338879832325733415055077772482382936236713103401887017771852485958030425128670899151433015828351180364595883664780644288916845017472640877443613056916896003218225573952281888050348872653640279255983234199008116049079960567127701366025095773610268187674036332312390577184183453500255142640973408714956492955005203796201019304701780452802794992028590940974127057336963738331444112659285620297569272190051085486513351041238342189594575647951442499268818742971227440550381094124162216847356957672502301069262417850453767167927994809764040525706103996373559086247362421418589771472445629205088035939046716328046222739099145821401275813185356433514295361893389975468817839932644055274119124521913976580131380018210901956775186324123300392450911992149798583535526340751862634282765380833919931164576661878736450712578222461047847627200650517381586327655528087656919650676462379485984689704181623646930580312470890656296065467338563912416381737243591307763613750349128804483369254788866115415936426067182006950910019561841973538364367356064170711961164638466101106509292763426052701244791095803453377751251121659107775475534236346620834266026875843627057047081491536332311588361502820146386605983722068851764576748868857564580283357450881035513421468600597556466319815934322071444673571041184451753086404260544039699321614982098539960193400794788582545463016203121820156040778900769606941302287174549993915511961826823716988814838222274001181958044191697242506818589723538705528330781165932650961006651385449233627747210471787453112735942664693596115556150288047081060805041477754893684730258454234230706725753337236634424785550278262159236769401605738962132663188368071133103293892508708667706161890747282)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1904721992009544770398621240664518162929233125699691403908620970361601274008516686,15603482558542190759105505203548252719369284488367999578594933728587957801239431034969,8578361946847776329548893617720701683404149219729258954046464207515456936602045175911389166745806,422941678877715649888890843479517176140627305976326586117517129970,769333374909110297768320319007220852134292467523434828,769333376514763952062525185197792567764974495954024781,769333375979546067297790229800935329221413819810494798,769333376247155009680157707499363948493194157882259791,37340155633507915413840,1238086334215693915647080970577,3050351964467305641938741147986,308307963849053923833493843,27452034081501942364500,422942081519556867030012423882349968046090251892151505580156959061,459410260233429169751374166,425564321925098646422993239,3464749761139390316644822497349607113741497026005178589648246740531544,3723869934872273476861143267673,24015571433298488598595866087045466,3464754696045560262685720119917840795215301037384353613380961231092059,10385792149422011077337120007403868,2971207226689175993126226377053,15416433952269241792575318232873311,10385831787685473950608843332303200,28383337879748540895375564260629425800658834850473964247742787107983112545,83086648750906405623569585353197795682,80427868003040392827946692569474054499,10142413177598518121249085675256164,10142403264407387126731452154263909,10142165521884764038231549381884262,35049241881443711800614141754653031,71786750255154611560057517348058446184,422933242207778008569767481449496991757238800080777952590330804585,83086648671658893655237433166733818218,2047372673341429404631597492482462769265003,232510008790227633105300444413766124408279618534957557213464218388109781285228,35340405964687852709169034831047636084353600464341535108156011593518201197,769311085983241378845416076608907615449807056261790063,10304662541229959536131512681642352,3464762926782394614695247421968612589295244471178513453440765300488562,85080409535702689151539771040641497459,85080409446527484403136395643775138164,46493628061101403789606717928450372631974223321345368466574438082367666550,422933242207778008569455271012065265048010094469797550818265872760,34015270666104064461924677867238167756289938465149344578453902821603621241,307094019776269566512970109,6302328118864099899478985601921067644848895185026877929923,15603905013318989238184937222783939135584474669554087236245826331313723598530256222662,3464771154707087290463530283535103478609212641714159244020388755061198,25560520339517802856355993248203844314525401637774112763233102266300838471444145060303,754362849689964227118297815938267477721834624435829206,605616385507079265645241596007574638450954889426512021301208758750,2314088926490742299400964693278601797712351,742390227875285602365759940157620332202215074199550441,232513984762302015758717069918672484717165130570601373795497455316636300917229,307089591692840209402739182,153834377098656293339753745622415313696917306653170,204721720537254611423800292325132122612,20852704107498286742609279648053750,37487062721259959597560,297428516988302005459696121,28383216561626007432060971183766463124988967443898910105576153239377590783]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 278186935283312202479640103020941822263504726973779660271800816301757972949800110803220044870046003903476291395934381546358170137599639495382294984530831224077311335617888169539359346937671009394756039520279814883406694121173417601443762785144520554266716124953737326418935840393889296926037632139531250418252202711323173875888800321054970514771985818760429163309269993920125513818381781908829025980829281982217557407014403192349409653425263883126656466202434979281239776855291556727164731886952342843973431595904069377407979722126931021685153199401258146446540494450263187771624742683996106943057054807641245025639555109768671749264398753141764941529392717164804881876949457166589506439662820346133607003344242579238274405640848983230751951686775623325252356113555288375439915930560052193316037739116385762009732002324809520177925875386339108614460331448784447127955038832586452824699418311720638498248987868141770850845702133429351728600427378885841405177829972177573936095784342082123126943359697930915695690827792183657380367316462371693782753843987481554651076947218340089785903471544105650155873417717965317635131842876147835100726855098411559677176083147265575934270994245554169029375697451845923663256130473224871763289344878386933266157694466328848466297281414082864030527593669015283237634865704669877243650442367755270559973907901164832356415915048239980651736147949416249570486084261335445085878333808256893904474168695783126341720895734948040914244132287909532017809982843589967290348329664136364138994696256469734375174163279472271274199556971000138002409295017641683145240552511043489010951348469749269132946698743563269019750695416788562311260733323076926663126317510370979275860293933773885910124134413725940732075755793929837503375015707008563325148822749726675906849360650651157565160759844493721023469920141732200330741512578195951765119720309835931155356536630755962811287678944670123455835170502991348247484306742179516088680382800532870164081768519927666698268663328867911029113964548994789568409614842774289780593819321365884337696116767160089789598840937685950427837660965931605345592903978004642121647336440008790435321323202856693128624490065380510808770110259725846910030547667765329863540533864917571782907886958642452733256534823094698195311685870074292736560472501606404718920706961543208758880552482762109727242964657010499535946140244427459736093446959542897440629252662444295014313818254230718249087652643517533216361767452852404186090848028400109012488487411199690262258533460136970924675816590217858030321184820221425268615269839028016169386384395948492634744990722722466652846906168707610070212090917872644728481014072058996732761033592711893244975363820788596899054238388217384614017917302294210736784654152893810318206927651850170558037705401804856152405371321758997299708488215582886316635351394626313863103484819330491139340291029579199180784189426844529324936937770206686771961253288204362462910713029078783137583627334677214269278637376795741185942025355048359536189589485404233828964515736752712259911895058385496371933662867620026315294553122011044152888944460696520)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463971551604627779462686693076286362866399804,2525669720921750189604904679997,286550102550648480237828670,6302196416374713402726239078660044462074130889201836538449,232516304045701425855447890802911299393734541343272459749124878807677554047573,35420342837857370815063,126291426936989628764777006968146016856,45200502918944755923363335319187213103230399867632252676389488,1904721992009544770398621240661517699041784268334731368033488800776960572049799800,11330019996008899402558342794841099108183489199,28383176047657297290369345051883447791795339211793468022464147132026633028,6302381995660458465884162262558740897906131781324142197574,51627593054915004671253430715743393104519196017892459038030724,1350391974319635105628897405015224504073093,164842446318958912508620034887161658248,99037871517779637436004841099275975570,15603912428537264920390959145509691337686662343300737309261933909859496758987692358549,1904774466374177846727412005031181302030844619907800240372178475541083453408590742,1904721992009544770398621240661522084572601320237685623114480543350972180972780454,1904778990717317062224419157884567544061581369047647583946804368555571215575464931,87700089964721022506626378933575159322106039024613,1904778990716872214875884000386446852787773751078787247593224732968314982340934654,310731128745075759459646463]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 12471285811273331079601310454429608152256804908187710015931495842740274327460454110473407365412520393781140356435276355256857697064358770393819020548688305491972867627839726393046913659054180866875053989605413846804647869478425538965104817708355522575905338909034230941105894338567810937045160683285093552551237668768788800163515881444189974188000741408727127135795741182013200778501843291177377967482104534758815728272083991017004151047698186459175588802927873551138641286423684514851931596805148068786544585786179028858178404866412825167845356023260044229691949294751608123298401201799405162003720939431071310229650544919839890945659072479675659095897427084418208432906169254333699726912707873289896247390597249167581298419633664179309800220037909106253238733849810756883489869965683664234464132160051076414274192141247036716569824287424931299335121585402974760073919988360606804988518211969350776323667283167772429020447313842989831747660229351161578068195048840877021222722863955271692048524531025397446163327226837996482144958861648692832426672109577272255927536094245946091901190355794281067601214795432949531509531912729456324484047904692451678418079429930150648921353954024240540822322856723034721702291434262384056735261888326336401645702467080507408369478486612260332371589983599447286679263723667692404080406238880966709996773199789527135166637062299951684315750896658495544811380903896739831800308006466908703891354299804200292970769649432905499376539353877841572377442371081973345100650535109892139942276566616205662698701621612819962925354156937516326613477666615583084354662339817157794010872239465394136113191881619858687657488919642289688897625532950745120628379393488678330585513326466761342463518217661019897758837579153209855161702426531223811498729108464271113508139191987624901126343281488412004660001338287033926486523050312118522085587093864889965474496611441904136387141022480135747973745831412059779970270850584681880177146947201387182622558404876350991885359709938142644774859796502854972414445497859394818545073827006367253639134199553368868169551978154783518186276607263645099513693899232956711028361555719883150378628494381957217821889031312548330119533260395215177276568116152330035511617422612473212269899817824665829296877433571731422449033750201694863796243717642584019964371331110943663919132199292338463050316932365272752120852891993630983004091827161240459234335171948977468298259262972485636447012916062220520419293419444620747196684151399155774569143035100809380413132346303147084256299682359750429026826848698760254888617673128027963100271361098187542721242074792295576739434290556517155962453643345037783969232707182136471524293179724353979666815767145563664934782044560204250919381875587705708927343549356824435149231538154027073840377414941345227721885536366035354946815793632907384994639468101086502820360929289568266173923166319367723352062757476224418251425995893161186765433996787898202322026725377917061630)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3464772798805794502302667601781000948817538244617075096777775219915796,286548627387671304760999024,1241498958448943219023882228526509393755432,1034582693024596241184056949746722117565893,769311085983241382168730356281743708749276954714095087,28640030157253531367405363609255408,85080409585223917352839868929964555762,3733781917667456045622030253555,6302376009349751958505809300265593556166486430100573044213,26046987800791039452624929647933814257028680791679663992501519302353567132879505538559]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 21887320182779378494916007351753334242317566430353109084518771531952578868272497900539851979897922896088777031626919058005399934967386400928649871877080792286341424223009511432424919818754550207391068387853946924928419453322997349423428601523364598993523369994204667685562443422295671992709336323430257586201315112140379868793599192470990234461506736129518331945280805503694214973939670309376272669334702343288842774880540123122837360173734874309475745645239723779361342928579768289843322666206131364753806137524428649625503850227382654839428303839221277945860140416110250172182170001477664395477920747541231599622174051445164959882540977125528483946660817893242746497897062925773855679264792284989350231570536080500645066629023069505321996353189481595867387251846454174560170791094312502598271083486330069480253130075443183360797194890837156820919842123597546409940890803188042939164336367303298248542230965378166241546206720972845333185387093521363282242625358434862067486341699548381288480244455255974257464531359082401607165016661648636260567216054508332570126388379178436059712600908874411265141431451120798522415587675018485787267848853600407465220807376482139205971320939687195513199115516593777356718135229574733833330154927283539473941755946724661965379613255461611661970910816331215953089016061853078038638515410980635603232171476371655523565479684940968647997564095330741890322850516722631761548251437992790691049523212825414326952468891762262505208466386241508684972721425690852388482438297159066591730029478301395082459910724651801052999566830085444606991311492407365117391307502716039518171541333703198054580811190766725298654294449273675261412527829987539675549481697640531813553373715530282811035155565177960409834249775232831735726735870310989842593547480597022882976828912007090621453857027283958229323223300919953222341746221033017267876443032547714914399829067343905994540966419341993447566738430669790490414144963313907453685746397473761010844767505815321391637558220863844096712964659969835078125981157465567093937094813846486848096216019818911412984486562373846372496928608429915216573092964254775122635665242283360720533619135374547234725431701099597559635895927287101954709251147407554413890413551510677040323830449443257083396042639347307703181306710822291683867256029459918259465939791649971506676371931456871559599500187036229925047584988069805496609227305581824918386090248824370284517513637200727139042302209753442073518129889774280018333451621348177882307374148439654153692864671754619547946599167017380423866113700315485842560162309328389173386339889985103656187349492081071371116087497204582905215872390602773934872788266555945977379563351170414761217513364557118313554177646852163257010702732186114164568803373583669047280212048993517872306271215139163795449)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [422945295591852714227256009151755767666746211291830545272236064406,28383337896203787335861114526135419368686603382080662861400152850048138938,85080409486188720408187519901994630868,769311086161658237446150641377907974882147522392801043,28383418787563124280605816256643186086842325128760570988896913990165118789,80427868191265308566957683848541912940,769331547452189812469372970663994622116203043520167854,769328989824324483389266114215537368620918645638217651,6302376009349751958506475050108244392084136095302653231030,6302382017583429051645365823376807981535781727068880814008,127827554267759323526749624008543750900856289231937975108673130258845355456324664206213086,70273941133790983446408465548966414919150070658040455433601742026477302565525416096323752029095641069,18899359700704089780149852693196179710259381769770269182888638484498735937502487595956022089743345837871926448606818428356281495773298687]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2003564253929007535497740070369147578388327400619009430682307201838883532394420049091438247845371565067651829361819726888548265617325015245520599426017936735390719472735652128640038098952413564045667248870388937312143033399523940508273376825641818080174584824945443713473468112397712306517052850185992843471982857079984396095040276252199390191955200668845313119010645170213094563062598193910824897963791829694035039204700318314265660354437691529429264645369831406396668771518850753305133478244527042446197332406266973031988202143617196925331153245639355213716323933185720329724512946366521412836691298489626039847845907499424632733628731670878906192572416506496438331250839734007943903960817348496247056364411826396364421961107686728838577443517067100252905276088774740204694205382339086839420861909808409310784959478706575654843898700955588744143480966613968915760315758134376362279273194540982179402150769095321076594854626996115868511197690088313664023134437706677138237975280920381744935039958898372236930028298462861892438242734678048763714035173263880382305424283212748948410038662842108262456026494372360100575678790544161558542311172471773067878535710154899607872345524521798211323370997213314206720241997697914191608303136814353657058443155390530852221758606066297353469272008489107216150222033465845547048079991422468658784559079180821860451517282555312779323778058082760805564026523013101485960503795114428256507751028556900149236760014237481885230434097706430109614440185871653343428842952471908546485784776478971140442853747257236078128969543649479611455101941722950675483623687723905605265774236839185784642920167020264380208127625854347016455797296287873197318630369354585267856685316433732472261587979119803432655349409190593731695453279387252540049267678698686415567862782720453295965357334037073001431838074613385380730476713462864088510062264520762204243780753426982703202071225508019115441555937017161049050189044510226018314908601602427186218281055962524084888512662456090004318010559463576388484671389982515443814323047528471789715784147785704843699305941016608601864824201540402623819991724113896151597924487054566814427049450626669660162594930466237178067595109420345232865252938384517715446773828588985218041351943867180743178355456127598506257259414842213212074801542729328915448570490364237632343532482337579743663924880341749881678046854734756679156766006901331902040795155309600734348361108357137320636566873585983372884530464191649541865508859201181027276790253655386726259750740169635784756379620473371268298965462887212711197088398454768620777269359276004977083828340363469571935581110758329611601674621277079168118329037277112266058319789716777343864673349294625874747336776356939622276850332973720469447775786898641157660981752235139007380827983783234688543190108445318756234676756400644361160865189149220611414367406952532667235502970151144074297283855800)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93910044675688645284268842310694319372358428573792,1904761801283174137124207833553780475541730520276531652222641401120675574510960746,3723878398533872721526152511596,304684285605361614123319405,82030480284616405738656385781882103682393660247438846537445850856970187513696248362147635457652047985,147561671156641343425593460808686715000,28383351381112830746296635208426790705307073477117499611317406569988014203,290175256371651340632735870,15416493386689754300513593473187969,37488107697127641104514,212794558696989131641503876,51627593042941651704500615966499317816856897596972419477160069,270830672514492581113643147,304676168137035910117048461,308310177638429583765127312,422945898561307483081268561783186028429396264199719667009474969766,93912810022539771584761980138532032567631957377191,422945897654132980977957731760744948255108782809157141551226208425,769334107801061869708757911137001192323292081381359797,80427462354872499639150133709969998007,200059199197423565285722829818145587389,3179181153289912545830119588052,37192959791947214537099,37191879022579613090233,51629064412268278843591089935384794605796003396577576201667054,422945898267068337408051536986456865346656805651048311177132032505,15603949496481930335858588850606309303080992641977992169381426760785368864890651853311]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 341130531912522604769791393895579068928037209558262476184897800005456214476066032717005620987113330206825718943724861808850198447183534328054201941565105801534115664492763749490232847066825591837142479187358457200052513466878093719720058977144524571998038379575314501153443247012256431564444496468865968472890849391100941358657357524823559735561293798617310074076328412962143374866553343652205385325392644183301250983175011965249607378227477539317228108868602344890035794635474800597812283255274678847374321288500331407498299732371000084246817806076673290392751473958505819958681856798134329368275441384792730471043375622809045147653561537596015772053067894008228398797748579138742415463495074822383974049365275230520338286971575134765813531841604028578385829829612037174793339192721681216649245850297189672599948414376993052003344178693398132400367732518194641290275332559064557203146679486758887479746989993714457931617186011145035952447862802722458272882726396917241104824184864486138599966017324270305814275500226794193482115676636259738355406787647995169391471565738262616300348019432342055166167336129190282789637728921576119674482999644500244541278029077302799730327003292164127246170807021870401866437416724793300280681038200945552851268109985752853712104321508595188937729581004623770238183204323144940728426137902718390306679450901475961662890940601764791988248556201277776716036270636236333999581116402723621857988743641485757655952911860798133140234904294535591377233859106376985378430270762456647264155640323231463944677382580084557942935247150547878095381686977609534308288400565190227711135865750509253660554316202381155118904772250545624100121514947369108319341178535260016642288367251824100216862143246404192771460616269537368967106601874050403171042719355259223967631037343806283854401538144401822678017376727344721499943614028121869901316537744436370470750704403389943010205509202646283640427797848936675191073734654763569181410715223958993455050029579674298319067801257874439126151367804239324821199402504018136914643895082576980793236087863467490390338881754789638495671735667172058817721864107842132582118878217373266320698932082582814370611961564433552193113834175264975147229624063100607964037940878710698639808967100497245173718474671987514000746258804529094631900731337100442882465686045783534062706823032528989988205493265326541367001823488314565569811353816228819410645487269659994532286673705444209174367886750529198878871099278740203926750218281086323815176896646265583600915428719147506642681436124187306465935072728504693975589394850739552883275446806655456115259997175661910505991837256273049425366587349267746092024446317406297863889326602837308210927858829976429170738393394477384083723174946244324808603427637838955788535989119170732230128384133314548709564359920228601527715021471061226977893133073827077669100712727945054306482720981041705048704431294818211874351324252826418896484697045439806799017433312)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [28383418777688489508262686334265030486033545389786564292195354251256316431,28383270476590261081696696180182165770947695707216299608071502287745237696,232516304018734894558572884086483397445662582815027215298700657922552061936339,6302340091485512914226386687118024504921720435131055784706,1548275165743329003190717275043250038122680471034064771377276819987153285422022657054548902672,51627593042941651570696149421203639431146867570752215877338010,93912810022539771584761980138532032563233910866846,4716004358291284307105888641490933877151004285588372476162032204323017869329568150201764474771154776135484415]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1127582791975671866699105726078363513530762351486909031560919143931971541442781619013561467322530432362691138283648922668041504356840039941954378465260052323620553618927704138445032077024334310113155213778182557720881014655181427677117914855531808388563989335088172118211815524723599303510364996338296450215473309729377248958361420424260138165902157557690982740233128149265575691922308974791729496859206839601482572990441100005709308443328036018676716536412630530757671297792778232521382289932654228933278960950555269583135594441387959998589185920914050924052118240250877281016064735527084459598321942263299831514497106686963040325659590676591903157332778109227052242845291771921212794814198222939586623530983572297989518951576069118995414384794429279007785775700623075273887145714427514646226296994188838975366643055134472323680091079951402457289066462437939995680588580887215897695916604178148500601636874395534744446337412987191275917483867369117347714645359745120493540690110692692163238543071059582220671948666703996864637884360039680796760295024596043538026206434722984364387250072983670948985913415524456128787461959383392919939012589231734295142264191522540723497257968026992713626123560234216932880935447283645210770436619365733532879663153873121091723827978011799499602431105785588038364961664753966376377709890790624881067770748341559451880900689533335509630857578159112982282465946595980325324888435287051528935406130855353361452910165624072480977735961497142577250720007922489177769607931045054308623132109299269371910414411801094834536103830823682150083830892718171433514030688331555188522265333132277062162817093047602394877965748495815629596887670462129117056686004097239704224421123577083063950272233649975350281912764777079580068105866813155589600380880862188757903726923045537136309473250316714940350494223152783058443463217796940285060415879299681413024315338372592378177782789332910530793391057933953935749278856530562539773839577825457630223894080957625969394904119313612043722509882964429779192427088171647295538842363073607371954112123019039245808368017583646523682099774422885183494515689347814345007128103321128020968481465433957041751341159906323370158102356874865782844938133418063688183398248776480105483750833510642198978368008819648827525059494253892629933575043982505781699718009246708369490166616625765935189064457788755875994088207527253042187369819004333626834224875205793055429336304738647859445912782048557520483248066908325950476698816865103017148706329243262403790501580639436334655122342825807472272890575312149965136487097969167258714602733883269260820143489822863030477672696378985545720480290772987446022087946005036974992942051734818282351609498352959660371226836165224520926376293363114750370351974142459237494809975350339772750945624630261881289481132218981774578457795676642537127842999155332890196787871477491090714)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [769311085983241372863890967088991991077505659499889683,279557722993891028848833621387263890041444777355996029515144845221604402349092,3464772800010801938925768770037726355117105158123268241575261336683557,167502525319324692124102191981284443188,425574947808184233476801629,214866466393233473737253205275453019935068268175536786205413338702921036239120461837059173,299844891680778949317248106,696978713942564241822819398456502809281643,51628966332565355885828609187768565164311526708767984364471427,232510008790227633105226872650798510049969437109863396956594694920441394578636,369129250526402979706577564234371807641871410872137991926597972859955069240720,33832327020622881016240913838130577,93910044675688645203109383322599929586359747921300,93910044675688645203109383322599929586359747921303,528258591277817730391870886064091302446449953784118698254973978102,769322778442365827051863718771901832392080759863559673,290165514563063837065430522,232516745514760625318533374304222763993216903797156693382307301789951020942847]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2410341205127337729086447286441814656011832373025862149112287631598227377620328475181998772827438681520796836175373718941877396432605738102798887900908243555997258673660915739013108359015712109748750052493183454635118567839407225263147176053332113839225034578950795482488550047677497086024027297998983900121770344139036968398365421712062872161680916508274000866518353853318940481339998610899282542605802460625191100289962972099459277124487820183254370746131532452181528750717951129657747036544616229095551491828808732904310863949696265306031239364190515610958890565335488814504866102380508249234271719064401013855218778565660101034039673105775704589367247533092924904756109152643066718130498921249014332106167044251764837926382110781195217280434988365940164568942359068861387256810961560530748377096828471788312481150288058244944893078989181770824617648881318295425610167638899942841987841869125110018091037466240823330777573355010714129812482693973041649172015631115297686242261937434543319793294621519198045021859796757295493636855580019283921074186323937282898346863129901763478141667846826395869542349907939033003993666951126059765868570027420040473029901608748463659831850706728728185473468062329877116161932894435472604392393126535431757600051584655185748212150822906563093545978893694724372369693846753884047457165645591381634460204279470113189759593089253441279852670922081525509347277409741845984533760943997939845668650926566283542407928478526183355861557497205671806535171091615266587318293486249217723719408569507924378651472871637528141595052889547064182150242298683702954109508311748448338606226608924539654772653783133585746503054927192853319886740992444316360951460913858847393883755115510979560581207406167461119635972335647690394023968823999826173786087737557292942887484700098533479103120571824971004123831244743610402943722358018291402878506542880921462074253976613814609806108813250523277041037315080038577660894658777651990481083760002917492671843646093730204351428534027978299948009601495958812988661855821121119634093898321614668756954172852147360383008775434891770879867442526757506044862527364376852297755882947230575881059290644395967976271933992240309618188727327723348528300290238185805374246467434695819495544240064709799373786257494412485391785939474537812852789135301549490925807543452589029256613611153239444362069390613939727560494265613188561565490505429084173531277571519772006508860187088223187025511334893966493032333892955482212200669121585268763156080919339770539783589972749726360995410865137530621265475955601687679879088171546930456823900560842657201234512093573249290357759633270720284592024510378086405671977696354435919481164691111539857838456560058789734066869199046069506421229520137523469253829140578094554625329954427287292742565667350204466892410357973633559797842788858673440783747373883338272929466824027364507821697075874861147466051792320063785986431774641361967414665187747140)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51628377710590860125778463181790346991740915739562120070481540,34156647478486546852604745595635333,24989166711981803550128397188646534,769333375979546067297790061331077441550732821433075354,93910044675688644148424083932713067541102681048787,459410260233473144847779541,11463628500450273914078850820484416316803106541,3050406367900273920504092870405,769333376291756500077218785312577497367809882516801330,304677644146900954252756807,34535439787401395226440,769333374909110297768320150537362964463611469146015561,769333376514763952062525016727934680094293497576605514,769333376247155009680157539029506060822513159504840523,9539021557435275495793214562268512535951846136219772798798,10029420130512359930467885610956611474709842655318525495119,5513815960463553812412039752477581165710727153847450204551624656734032,422945495355594712791739864892291650300891787081561123164118763347,9735180986666109269663082981743752113226058286723026831188,35418919665189675910997,15416493386689754300491601089578838,11463628500450273914095776077233060082738972530,41966770043206611233909702932735349677999222983421784559665558698440181638,10004900201858505708734155385104800757190224127763315345287,9710661058012255047929352755891941393935426216304063727496,3464669120166117446202439795560814570518497979671265675960268549179274,422933242207778008568786210543155023212871197379618601508284811147,422933242207778008568786275886675771854722410639276211143967688588,6302196416374713310144175157001988898915097748743346112398,1222349409529811229387765910951526517903710308646962255993594348232596636525614767038651320208,4165734693316981626284623464752195627114715236599666214922063100954514,45059722964648801233713081571578589800033131209962065886745344254608852883,769333741845571794391193321422891231415671616957237140,19269194240849080712955237728371405911904667543,30830530399284500837718460707817368,526613087456094383965342585250362686027174836945224822361980585887,769318393937453834341729586937198203061467454706206673,93910044675688644148424190318480467660827253458898,7847146480319334196167600669729122690183447454551483795412,232516745797900955420723832495713881773439613853603281278612967147956396279766,769333739704645808822371012807060952394689506100299735,85078462147038647871397888329136261082,51629113491050125480503634512716037619829856114771267580512244,35450833906236501729711109644933425219175221512160421921746454808879745013,3464771155711987652214136805787494868775470026067551068321625223907323,760352082819513081502919957532141854496248206659078143]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1272045445506051007656114262769176404687005249440259322860432475182410672794150639782316135261094525703116483253421234245713171352690102119114132005522753725245708075205737033091713073479734867929358667819396188074417790933005667550082151934762357490460565078336648965383435203132618858178920546777590700576868787655447251492667305077705438055278667334309324712649768389605587881906151276759303718041846683341657027653447643954717039439302001732947860893899170965681176532779818082905475719711088566703773965195261048929593334033038759894208832058138714685143039545542888394246694080030038635894986242402328334776523699893076439346875240822600336268442184219804426143827083922172501861220266381107970397385058706415542125856229503914149208619388875592575112660688408013344672421037357699131100528419628042461623249646231182108172328909628793443866207477994070892585271071623100468347986922463779886539924227699829852019982757402871757851280046520096294098987172058800211226246411256531089848710351441077046050926913371637096961366124829636065024817362149352365483107529637822203523256642010495025643094304412429556733052976145699492878415551415438497497826049643921667573167690720686382068810891351503392731340564050788373730504225282325753819700506146764812505389027178909393246387088605352031346422922785320277542439753432542069851730185868053448665446759676223565777612051753617937994836962519194927047806694111551831500276581854068808152953626309325841435895272518416094769630044426311393166651191619806160994769731614106304517862168736555254312103016038949761885849289251862950363205284805267268017905152097595817629191394342854392851374791892567894355513497048168515182679587271043768775070716155246703040361162699939785098646187375312786275651375351766104428929018448528231953122971357517266249623049536718885899513493973890816766220707133692396640242438837487227446497070947227403954864992927938707515296840578522708590719019981574262406081063056197982811629087772323313858573219840605459217471557175527149396564868780167068025829298616261023799115399863877132562681072387120150193737223725983121456150032320870309952494057050091651301525870571403658367098710394221903827963223469696288174217926927405497948107843048103674187991384075333562748716291591632946570904699631940752523943068736961899450770539065123623294832778467990826498088342394781195782791996454115562542523425907870760144194853748446538533566850867047013878341352342774610136500484703731557831737164480955675993853161737256470350833221420985463522750234556406931068210237905572852145366628988926212879363471172898433087366635118091632095241286366423852857626557444493621100649139982690865130615453470753181650496381376546691665353920013137100099706161432668138667886322535548810370338324752031319026459653314525933892950070707907697465916414470768750307977227900322500266776270336889513201651493786808707268500856536507277153161982952540124601069335392421791979995096397200433366036127653463521296376667074731956138192926816223732498910146747051777801322569373934348612046933107180889400)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6302382017950454770569291322263863976409203761927716522207,6302381995660458465872861146999558557763405744171046062305,93910044675688644148424190318480467660827253459170,33059411797997385599203,270826244899466171747715301,769331915013126621159606813149487731211393566216472807,1372139477777740166643088310439200594774251,6302310167971042274831237546118850666761582035614645012716,37191878787283050481908,93910044675688644148424190318480467660827253459189,93910044675688644148424190318480467660827253459190,24421288964529243737228144368994551,3201759850878022219795781452588036953435365381471306177133654939755513216733333753,422941076913497130052432049291595463568532044530422894723498690812,3464683931715977609723271032117562068123822958503769836387406218971390,422937862399875501294904931846449935339427153416955983939635169607,3464669121170502835570865846376350585645424723370954705430845491956215,87498607251404585309008602121539735209451938053659816896715262756455333306069789800488625350275680767]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2477874105121937779608224726092436492042787937590547738660760989132921050545635269308105833828241984383532615788593424694885078957620681855998874431068042305447699017294090184272271913750534790771132621741200047375664526998642897080547212836608652788322562537128124563375751617521064764221556161471287298737789224503694027738407658222598256393407700341975281960023568344197634420189772066225432604515842828778617774669959313969416350363670078678672136528700667470644005010464150764091200842531761294623242934371342047238954934589910112588685826237161209591111664954860029900934064028161934785437960143107361361630640712479851023020710511064543095822214770027507539792400626175122558546336612896773971933689955487406509900049970606789641217133648367531831563814809272388742173811696364965366332164291556058781761559684490061546691071940734461310337028413044530571330579595352153471758897300108277366621631192829963848913469294299822725926749487953398794138760387033085026294951631006197869058043787010030233971666160822748056917157202535300371945619585887547490949411332445836277510974860108140159154834126285856678712594130129961916837471248690287414554530181923941752795954532337414193432008716978691772330915606822380542101600388062936475786340674296369714145510476746390505270040663024814238039314738638186021065909801699596530765115298492866622587836899783145457400653785285368585443641365809312789948172342506643173206102948030908275724272877551969516021588449545915859245118575869448406381446940178587170072125417049640890055722282933741979827262619313135109641854213085867426241833381699752430152383203569445605712430222968668845642356412833125993827179379411068529004433640192098090618227480827363161108443810547729556513259625673167295989254262908349140332935045196297773204608238426289941248313747970883550661835144974232590329661689727507712476886106780277498632323975002075689171896752089888274791579336681125094355766042162953615242595752648164039338661993520024734507016574052534234572928061906171058584064732883703590763097866481843458394838252092509721591038324484135297972181870680516641851201723397010751194992162942581954600021050721893316452780231421491596955583306247373993433034794762001948271320743151451661387994944369739074674485814562493388883464617978973416138680616500126512435152339847163098973495845767263522558815729326691604714145923356107028846087304314380991458586550523394731484595273663714287164022010169307179315124967074002556761995278857452792341014123900834822505539548001225877843358074083080566078897452225043195878147128891430326434450477949497401272847055966343447549541399810700083359493817505455140639078969503823293283356167442575155702792925557187753344230936467300251832355676662454831619885320666479728829236762627375275027792881428331167627977899137443461921815654738039212822856369347232246879013708071450664275476597503087107035405941094523866977534836)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6302196416374713310144175157001988898915097742146276346466,51627593042941651436722876912273424999969284414980284971141757,51627593042941651570696130816555453375603997414303185712761507,270826244305052593585834662,422933242207778009667142681865829984887292053143851466497809238698,6302382017948804460978090173396992271184024841762624162475,6302381995660458465874857422902153097702817861851402750641,769311085983241372863890957185471676794454660992486124,93910044675688643904995554607635890278338602486511,769333375488929672930116352217291639552468868301507313,304684727138066730312485626,304676167326363787934255867,93912185601674212727314073958229194311447966829361,769333375801140105709545076255611504165465857794689842,3464669120166117446203536456767118787304111167793983504739630339509067,30830530399284500495442688662489932,33751197367694818747144025395972941,422933242207778008569767633914606564278659253893201337670886542159,307093723763539117211568976,51629113308450475752430479845610886354950763199502827574446943,275658404511497911595387747,769334107622394540690474088891742339394097038048021351,769333008953827143371155329590449357237489824531663720,6302385010738782305334541168678587006502154144562690182084,769331915013126621159606832960155137236321852126579653,6302196416374713321056474660028131366505827147224278027251,51628990855475472634179577246594362737331400944261154646969338,2290136866765955308329645099976228754700167456412234098994296094286566878381788158,310731571340687577615125503]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 163597354760400942531047950555809718485709947447647180497671913278356796546992562767959984334408241805306054954367412073443627091715208848473985583445275986535284353495218534255161676388327274128399476143704154243697744188206933567942324247426070027111820876882906544188336103675153445239185524946581445886924683945892232798252457591052552063628745982544721338909528227293709632720407972472357842250220082670972700383213752113106222479173850435722835484501205492803852069447171112852850151905347869650189222507769278985445915586029465363481572318643632086695276275067447495049477093418768232857731446980758658973296409799595331644189117719632431741474643280188601291913099651371549282428977447208839351258427528803740418483008485257050567367085046100840201792467361295007711118423790231898591763410897157259858301339523020360537763459855018805866567748368445034137907235272327488298659702065966783717254624079787968562628536752286876909435187921982856147949511467254626009929038864134291922043589058339081473563759312947200560830640639078998372905797095359236309662920527172956786592976268280864509708545137096034156931980468720308930934640244908854073029612410828933191579386373521359863596856869970881942369809764990963462637875613480603815509770721430677955779840305976666156208946261235164776905249189230541506519960436829377468743960172972881748352291546840886869968781107048848455622983664264115883383472918030061567518065726124579591461143436852026814077468232560547273061218229558987378882652962649744456810710867145008523320239396481643874405226212547878857864084661585747813824132940022797088208062632943083922839220690251434698186176197618681697118669485385142327062739790152858317313935066703087817053808192051739519278986188817244224317266151303944732128915195916731625901240622592306859747506805182989576193481206718883606695404048864973554672003680584663799349530371101787350886685496818635520365018956464208666466269877698788623263267688624277838163232306872206164951025420621868290261747218153750101111970527502536058440907267593111651128029146798563650409252376686724753809959129700546281122732280341623436164866860265791563145063802152581553127682988153358953927750515431316934548054015021776430047266218552720646383336450871262542075967328537217013886243604434307367978285027920739574706670324106918510036204537525543343569273557608221477049536609736323786012731153620563878877936455357079109974146425887764215988179649171704137117480414355021177556019229979982028149233341813051398618515176138912665712639080249674259251793579620888431809108960339331616180294661503315128862919682121318702029752563850219932309360504130100156762217773809101809133543225765852383540975538852045206902087431697817283933182572182488488817936488881490936527105105811085849179158486441878220267786949806790990799223807208785768238045627304327663616454132681403800965113887071716010397998877970867942090709517609249387800882314486431452580286375846559398869962658934323113567946383670089302433621)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1399368713433871327402203469297414101192021]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 342 s30 19456 (Replay.Compact.unpack 342 19456 84575150787843297418599032214467360602043951984437373798772995927170343572448874014097626920683930492008638068834983603663642855382077107736266790301823924556492106914669704038426417173343113564608740184702875882919699306826853231076880903775660178508297289861538325416261622648160324187810588952526977310540153258790861917908206253526409870312884565444974133850344020138780626613283785458538279346653945608203400930615921421411896983959969149296560380507939804216156645093204461213626524916723177320940275247665373342825603506876804014859305454456958810487529289757785372327171417892624514062379046413157057560817921655467420898446860896535517818712497540843371552415912746969103822691616925111825489181347985655359841215638853874276131369704269732971967132334015301101064828356722811709446853514337854804633978733098440577482453334157442113127342103035001439631711849633660646230460538245967427066047169306212656101419852577655410930280974919810285071527384656676982055169342130850294488522940386916885208450854511686682471362211474543105144985253856729239666564602243037604990814713715113631870545088935404446657310005651169171075635910654544710143629882036343057937878014879718576743233779224380206817564847045309150448631725718819881083401804774208428481391134828594646345808066292962834886332222745663553746901011962740342745543272718140318337822325786857030616677475870201787800542055614276576331442246975809971302362826387767245525123457694730130909375140758025740055286506951126453399340345869321959223586977318481522364775745270983928171385292402276694434561187258601931043487370894019322441539445893432143030885034273442049042790086126212093877268005398380089353327496234118436753445837363923748646788944198132967109156074316916818113578804970585301250268136909839378090758688460812523379005947008398275872254288565867152401407734924031740942477521023928545128793384980088474227176059355349090328342845645118848447829470957983463445423120258395454946141018965700300460225202244835280135645013124194058724265156103843832)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276343026573764607579521024 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19797
  rw [show get s31 19797 = 231584178474632390853426734230558169767000731922012276343026573764607579521024 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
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
  have bit8 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276343026573764607579521024 : Nat).testBit i → i=29 ∨ i=41 ∨ i=56 ∨ i=63 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276343026573764607579521024 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276343026573764607579521024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276343026573764607579521024 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
