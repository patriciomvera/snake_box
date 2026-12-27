import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275158531))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 7526974222789667537028)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 6493974569610265067656))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 1302559) (leaf 86441664369572614550798358))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 122608365609119) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417767637123)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528894275619) (leaf 29139809902597))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 127004935774371) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 1384489) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 97318121824393))) (.fork (.fork (leaf 128104984289447) (leaf 128105521160359)) (.fork (leaf 97318121808009) (leaf 128105521160329))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))))) (.fork (.fork (.fork (leaf 129205167038635) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042))) (.fork (.fork (leaf 103915728511147) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511141) (leaf 130304007577765))) (.fork (.fork (leaf 130304812916909) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103916265447573) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 100617327796375)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 68723839311931))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570860085) (.fork (leaf 68723839311925) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35737953509409) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55530505150469) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933166964805) (leaf 48933703852103))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 7181393995))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 121509793849485)) (.fork (leaf 44535523139655) (leaf 52232104534087))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605361344659) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530389) (leaf 121510330785989))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332690018337) (leaf 53332689952801))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 131407143526599))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 59930564976683) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 131407411962059))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129856716849) (leaf 62129722695729))) (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 141303419314385)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956283577)) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171700960)))) (.fork (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3293455))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326223) (.fork (leaf 3178773) (leaf 3277077))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3522847) (leaf 3178789)) (.fork (leaf 3309861) (leaf 3244331))) (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3359023) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3506485) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3211601) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3178845) (.fork (leaf 3277149) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3457393))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10470088732) (.fork (leaf 10604306462) (leaf 11543830572))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12482723847)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 14227767303)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10604339230)))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12483387450))) (.fork (.fork (leaf 14227767307) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301959780) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 102264245534736) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 138548129792016)) (.fork (leaf 85772107743256) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))) (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 98966515908636) (leaf 102265050841116))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10469629980) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (.fork (leaf 139648446742556) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 102265185058846) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 116560312827956) (leaf 123157382692916))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12482895930)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 16643981391) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 6 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100638208,36243148801,37316890626,39464374275,39464439813,43759407110,39464570887,43759538184,43759800329,151735020720139,81369497767948,151742536912909,310099059052558,327691245096975,433244361363472,327692318838801,433245435105298,362878838411283,433247582588948,50583172648982,59379265671191,332092513292312,340888606314521,340889143185434,464034445496347,393666775060508,464035519238173,94567933251614,367281180872735,376077273894944,393671070552097,499224186818594,57720213540,62015180837,62015639590,62013018151,195732667797545,195734815412266,230919187501099,230921334984748,459649822396461,477242008440878,442056560644144,512428528144433,459649820430386,512430675628083,477242006474804,512426378563637,28725579830,398961164933269543421546552,58794086457,63089053754,55033827387,63089512508,63086891069,34536232497912903700543,178141555494976,239718501879873,459650896138306,486040249208899,486039175204932,521223547293765,450852653797446,486039173369927,21745864777,25503961163,29798928461,21206896719,208931102888016,195736424386641,490440443531346,477245765029971,490439906529364,472846644777045,490439904563286,543216462696535,204533591281752,208931637792857,490441517404250,486042933760091,486042931925084,490440980271197,490440978436190,481642737930335,34536448719079703908448,525628574109793,508035312357474,543222907768931,525628572143716,239722258862181,525630184984678,525629647851623,525629646016616,516831405510761,552017925083242,31947657323,33021399148,31410196589,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33019236469,26577834102,26576785527,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113223659658,266113222611083,274909317206156,274909316681869,274909315633294,257312835670159,257312834621584,257308539654289,556419732115602,547622564827283,547622564302996,547622563254421,556418657849494,556418657325207,556418656276632,538822176313497,538822175264922,538817880297627,279308438048924,266113761120413,266113760596126,279307900653727,279307900129440,560817778692257,547623101239459,547623100190884,560817239724199,543220758712488,543216463745193,279309511921834,274910928015531,274910927491244,274910926442669,279308972953774,270508584964271,270504289996976,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,552013630640313,379611858025047785011482811,3723878398533908715133967536317,295012731564574974149791935,2525699939344351588941450088641,25962752021863400147132925538177218,27451673835331179581637,295005647204103767823323336,30506011840789485172599468301488329,25962752021863695240977312612389066,311907879299243541086212300,23909610725211147210957,4026765519,10469216464,36780085458,38390698196,40538181846,44833149144,4026896602,7248122076,11543089374,37853958368,38390829282,41612054756,45907022054,129756600832231,116561923903720,116561923379433,129756063437034,129756062912747,402469848453356,411265941475565,398071264547054,398071264022767,411266478346480,402469311058161,402469310533874,411265404080371,411265403556084,391706724319651455163306229,31289353326164871090422,33650536567599693697271,33650680691583862575352,394124871286943072905269497,33945864629959086248186,472847183614203,481643276636412,468448598135037,481643813507326,481642737668351,226526510551296,235322603573505,222127925072130,508035851194627,516831944216836,503637265715461,508035312226566,25962752060549764190503219527389448,2525699939344351588937154498825,25962752060549764262585005237047563,110874169614,86178107663,93181881081063554290827707446968378520659747344662,305892768649057683332469016,111947714841,86177911067,110337102108,102820909341,111947911454,110876397855,20203726429766389912307142815322408,295012141304800008190693673,25070326037989090763931326180462892,473913975381508598435877165,2476177510334555939557612818734,494455678061052546466844976,2297839181240535331792960917810,295012731600610359648588091,117296390357397353511685126152612004619517305622844,2139382855178826834701491671357,113021456702,116243075391,301056917940763964056211777,2416735832577565334771339530564,461828554846805749273661766,295010370147117758516138312,85080409585223917500413821525277937993,20852832866560408377498278493196618,278084965896596592349352268,31288614639056880046414,3060342529211794655077981491535,85080896343200216257398988732896514387,102823137621,102286266710,113023684951,2436495720376259463441191375192,297423793991242605182685529,28042366043830084112731,229723062631056051436032348,301057360662582140735721824,26123706470962144219490,102284431715,696981374102783336584288512231770890441061,110337495398,696979375635865440794415236090395668844904,66464969889521584183671066191439466860,478750269027835068952154477,484784271504135513069195631,102285480305,3819501137640591731,295004909280271238586569078,301050571450086497807700343,308304126367774272855937400,2525627403204806843238224007545,113022505338,27747218134252147839356,3783299521305122794240196153725,20203548093857361500525246817014144,308303240906006947791933825,470287788290532664729211267,470277161668759962972721541,67797605706495997883648211980384342409,301058836672367999631790474,301055294375075096216506765,1881890119114936044387171766670,27009186215327559356815,105505788304,3723877189608053071708579172754,111948763541,301056475002715806500065688,3050424501049752422387882791321,37192671763905632932251,111950074268,3793203041324257920268678074782,102284038559,3773381483992414502928971338144,284130628156466261864092065,3525797111177821447951515521442,37634727005355653271971,114095002020,112487010725,284125610047548079492993447,3723878399419406515654096589224,308304126367774272855413161,46773449806549502104435078530350984275945695023534,2515715418195150098764623778225,302259054529800367040696756,3050428136091370625695795515829,2357267557714277038278685790648,2436495720376259463441191571897,2466273982050450724810612576698,36749283289814641971645,302259202175839138057359807,308303240906033336071000512,308303093296051949375623617,37634654943360616010178,295011697718145550341771715,696981374102783336584288512231770889916869,2495908377567178661045159596487,37192671561568915329481,3763492480381408740881655828938,37193104116044647141839,3525793483219698919142050632144,28558900509164714133691707377095121,308312391481982579375968722,4120019211105230444888229417427,301058836456188620449812949,24989077542822864908519858592584150,3773395991840173693417729036759,70456386216624323759461067773664432603,372358007887384040822149597,115170382302,2436495720376259463445487063519,297423351269384840449135073,461828554846790351815905763,59818018515166774244110451217749119463,3783298311641415349487571767784,30992789678531565876414272769593833,30992789678531565930457468298039786,30506011840789780536677421177147884,479948568225676996370371054,301058541254246842370396657,3733781910583041524623105069555,70452816175774495827795735522111001078,297423793991242607867564536,101210690041,479958604479581744309408251,70457359891139638563532955323616924158,110873776639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 140862230194812231852404187283958579662180379906947708840577664176567896159159580738373951761453375946877741100282904671845005538465098861182545548915443321427754949663382234100226144074291173776630158322750034868873983415395727277960782548093862591296981425875490985509092386748161254977808120148264174994803888876183251080743676634637559855820336995136452017070754679717995899461668858075337960470318444398052575717932563516057838644473267193989224815681825492438394599580080599348218686505863206372397560796719326728556861670603758883213356586555712498251178737200799905677995135317641926212512050689568468624216538855039426482344968299056609217927689387076215900837743404620178314721165235420633692449175732906623220350816743022306285349198534720787842252838246707554969192583466240136461421712875386088112455397881937880681860974521445153565030223913370052440774311131069491301442218137942287016669920935360588980995405112353823945958932752245586859343987994219078312470194087270704205206799194633482281947646914058530872801463126226182052929518156263441696956652556657352276408706009941477221204818843365331579274556023110876218232696500156907084766748165573170972554764157438115491225797706752408864834231974280879386664554478949633474940801768546770183391075417170351233630757548263081611277749110580667878278123702765066954639762513254648378834553316908275817999203844402767722437475008505537048655521932321842455284284878985596039875096180507490271280151981216843527566956095929912663330263847399441464208679031231733457092859247550008207150131317477992358176430741828746716333384260009466511756975248594336120291056594267561092173361089912540029066952904968645388962618484194377707129293310574890825278473645644551914281799714650176050135301002705756071860641011888831522097642977001565172058366569889507457142000508922327004256432541263791477813573104951669419762675866512061105237263849473177468033374341299032339537940647368470536047181340244230263079926491263479438392632959624687154213851187268306237558325496616126191695767557917236927760188970914714522327436750655845122828186921619326881240916830610821688612460724198625123072548007833557035683529124635162115134602968357472872443503729377759509322568199652072543580533730557957655238409747752920125433177577398320277163371312688648169096369083360910855228432838240476562269762425696115228550656537687675030414523119845588341052274178308752656116940551349724282042263243064611891024050494978695184912113068836896743479407946575593584805595583302106669938819857699739552787620323471117771116491218501732743543927842620230123548639291935994151012106683207922681754352090099335730163375782916326653104631108023829897120257705678155562910927356741777431022816634291536062514063268492770507606806067334205730757150858402357873847520859060997001226378628419698295141398559070805387600279788465821512447478373818410092250758773076126097578683589459644296796213539583714682934680562994067548542700084258504806972069927105816074628188581842257313622511599346854050148097469217038410546921766255211917580801322916628792934561660463003650542803892789179965608240987526266354679772587624669966681332739467450756017305724977217749219612142901879073507861289696739553457137947413946753971010149862245498792319993707473825820972674603413682430203176674962683322980680193922973449075770305356661291874375645690371246050414116135013714501114273119482422356670769966633885649541629997769470779443197027117083419131242755720730340948248085985819751956110483331397748917333006471530528652353848733992824119246950859559356224459707331762630101509758578778839974994563643576391889694519269807521314237088512795125691753453798996553716854804222079060101780203999188594103541252566729895123467365763264532193851160393900193304011501305426262952735115760370042415818945249354177930458133497692432836597517759976156257553805145184847652470857030379466517636521057285529242045436811063313104801931219990922117766412236905992034758209299995140566806579216177232840341582398015708982490719074005193946304715980747882339738917000427918810667092232556019352386319216460484341099946424974919278582219893952561416018309707024210848304945844321028317621594655118844845302995996893996329701152856808751440117816134546673830586464451166210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696975387951878086046353748768250269405696,115168023041,3773381483992360453135567294979,1938453072505124126963317885607733932200453,696982703574227489305465605738508566008326,461828407164757958756635148,302259497341767518455140877,301058836672297609680687630,4248764971648702732978275488271,3783299521304960605267365433873,455783925748717205942374931,114097164821,4209150892753042071183292895766,227305210955793596409877025,3723877189608053071699988222498,276871759909884336914338340,116242879015,29856974740725743914825768682164777,13470989573612521290281505942024016437256327725,28558900509164714133691705498047023,115169989168,84567298609,28558900509164714133691707108659762,25962752021863695313052498836361780,2337458098053444064108645585461,301050571432061101766021686,285334240503053957113156151,25962752060549764298615999131324984,25962752060549764298616000473764410,253892933046530587658666959617190629947,102821302844,696982703330828645146361929322973008728640,36749283285420354081349,31289353326164871647816,32027223089113253712457,3763492480381300654491941311059,30506011840789780536712618435154516,162184964378319173067663356096038965845,3763492480381408776077034000982,36749337333016075899481,67798417171261757632956485501488140894,3050424501787622185336264856159,2476177510334501825987165655648,305885979562621034839183970,113020539491,86176993892,110873252453,295005647186089369313841768,253900692985116129179112042,2476107384224474260752938898027,305885979634683029876970093,696982702843971547809695795325185538789998,241814238730091270764696175,461828554846790343225610864,2416716485041508486718147039857,1822468994867658184605565194866,372366714822651027402134132,305885979562621037255627382,29856974740725743914863152077509241,30506011840787714231125196656087674,295005647150034184015811195,5397335743342004957008384139956039195459457660,36749283289818937463423,305895129976429694563029634,20528116213481033975518439001690756,3819512132756869765,34831632655246777520775,1328621887211119427156409596718410164474507,3050424501049698372594478256781,696981373615926283982748220930853237166735,111949288080,2466271563903663596975080739473,696981374102783355927101626065837685215891,83086648750900355681845256572353122965,301057360662648111433388694,23204334447303388507430738125689496,70456386216624325530816945786311742108,9317956058027188911068416241286539404453251273538647954080,84415795448678549124518348053125010081,454574999821002989960434339,379620269776376397172642468,36602447773617727247016,3783299521304906568672933286569,85080896283817780883480220993607144106,3793203040733890052314860622507,116241961644,2436495720228595412469614744237,23909826915584906826415,188614860271684261275112114,36601258895891119215284,20284846164662158320711406885868215,23909718829193849737913,33059484033738884518587,32321614270791040504509,2436525943521749829172438078142,270822406301289403860783807,2436488466673677744489534001856,37191554706249824998082,34240472037204135482052,102822351558,3773395996563116707419159270087,37486702611429177889481,470287197922664710911759051,459410703171527897864082125,30506011840789780536690616122512078,2466254643221347166923028042447,2515764992124333251796575064785,2515764992124405309390612992722,2515784337298990773598057009875,2515784337298990650452754698964,2377133843235266624492458087125,763345969816072636750460579405560824374255372064395990,278084522940441686430323415,2377115705658155273126285284056,2218658173032152608243228480217,2466258271770738283597288837850,2278072040624018564600384328411,2387030107042054009225672004318,2466254643222373994235138282208,3763492480381408751883483222754,32173968282603196322532,27451601799733551108837,34535655966782998516454,34535439789602838221543,31583672463447323906792,29517529023204852634345,30107896891158669955818,36750039967126250623723,308303831273912288226480878,360275537912893099765469935,442485446296811935570006768,20203726411630140552030784188191475,308303831273901293110203124,406213243949297436000260853,295005647186089374683271926,297422908529495076428681975,308303240906033340366492408,279289906697023172663087865,3723878398533908715125376586490,1257893369531489613829794566907,30911660032861337989466484223644412,493256788495342665231176445,493257378863210619048628990,4209143638755366494641562391296,113023030017,475112864947218479671546627,475123491568991181428036357,484794898125908214825685767,108725244680,489619974782594029768020746,109798986507,109799904012,282920816586768161509872397,282920816586768159362388750,282920816586768155604292367,282920816586783554941096720,282920816586768157751776017,282920816586768158288646930,282920816586801147127141139,282920816586768156141163284,2317687329479129040465861415701,2317699420803900954982858232598,2317687329478804754899579441943,2317687329479345213251196424984,2317687329479237126858528920345,2456355958758781233551977091866,2495970040015913402349822808859,2317687329479093011668305580828,2317687329478804772491765748509,34536232493501968683806,30255578934535570723615,34682797512225863111456,4863953572553265955,4863988756925354790,25680714368654209061673,23319495072034088424236,301056326636048318546350897,1198451700629332496592531133237,4169536812676645655879899419446,2416677798529620899475105157944,10973219009725551671440478692698683906462716730,522736861222880464553241431856947595973448,1723408403692193909041206793036,285340734711818994744169294,308303093296032159240262482,15603942085788440124849627034671193133421187038646395197887084653428477238497468355428,30506962616218127946426125511299946,2476148492572930182314990343036,127827493566778901502727699809703990222570053021463952867497711478604354408158771853267896,2525695107773648276458404778937,1312287004127529658985087727291440072627140,34240472021809630516166,2317670402008627025684533744583,26043881732822558899625518589285320,308312981777792936201655241,34240327906621554660299,30831778316589461103425851427263438,270825064199759061132022736,2525699944067294602927847085009,28383418785920231341005271962271159528717141177527654353635676044277978077,25962752021863400147115333083206622,460619628919076135833965535,302267467019816075650634721,2416739461273719753907621893092,27156778182317086839782,154209028139565681923057529752102638570,35569592490168375710700,51628966299628954585520521603535180681529567839805451480732663,156867889997223168094090569998993855481,2525624985795799388758018593788,155533631409201374368921117958112941054,13955902366217239175691905312625663]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11154789269231073766115081164481456545800449860529575988036802787539278414213782311968185151862290924168009257072387801944560100931159905386274485350988620444880692954104130509016617466287611256284943711387461449336744564486464610232430241112774773064130613996643540198304306731031926839439689871751314732056786734496739601336496825460564451021605279866940378469879134437976375020845504346130593977766810230509779327474301217918641569495685166183840910191322529965047861939374189409098575602438508342911684446381636019087698886131070330988460643275625676512237643980832078243527513377219491107068786477815098249976681199126929174144742139724263062327472992381521350813176117358023688497693176389224745158786421085310987962383272239353744202623349156397863175668631082661211224736587874157760149790754267913393827093516332073689106955515970213942054263981510996356145859884651564210726190216556776769552396179375026090590273876912737871756169895923523540413671119012768825096557236844842922106113839902343250884569904069053984812383035701470034226134232796788745559070972965476404282235794367895147843177641325408625043770293585605026033872282925073707017039067327460219392645555435028296614975484798008404026125781934978047682231525445841593872854966478530740609260015810428197968495164672332387142819985072627283591588398994737768550617662802353851369347289439940036346128111803173339993831806160720752038479806226748386641617370695649330495924246981594311447723879917831447957982095846584686772690190886691803673416204999810206055831823404034679615261590873079980397782898049523081816108505904962760883187556568989369145393980403116006643030940931522712469974469591483636979931542825547166094751727565511836038335328309436157530351261575345693874719264441615211321928471339459154308437279592268623033948553713068320829639230138393229078652784314896664935172262655923959116210269714970122307769446613410646335490677858330725654946602630073659048053644324252543617166405402632153804019343658075777650110262213537825958146817978661484908254823910334560247954707548750341184386919341618042545215594888003970242518931458130734494997562439601766462845180529230608114579193327971317407484587279632140659552423729828664335717112700186436213033413652114570909149138880922576652762569410553176534647712735965010660200958769910603067150810022786771669688983561383366796148089875724429848689519307615479746893071016987950471308202744874183000105385315405094900933081603322797483389506575157466885336358475414756046485910313351801865368528101865555550129341232514568838247923073757994941934840913724992205397542163705597378888980740445145554070271001934828525939560547863851381429101394800851441372963723425401954398727996693837524692206854785799491673903729993488620307743325651209151983896620477182380574087927216398526203588400822669955918769194464659528343433954893219777723234797372445699917665860513720107372256575598423094815917265433429264552852216261161258511965203709989222648340049135958574268151742725696076004049376552302376419699271890092432534089005941261823836721767090995756478537302907933816479802548154724432646952365191102619988590014026988596649247792926032010929549803921671317702921895846541247306529845778764918306096231096809870017182210407895104847464618683959918499787480813276667911429243425337881168982262726922108630678539640597150870941574607943760946930904928816941468616438077962809872602392339875834491095602415570551152178718588852512249393398558689476680460654913735800628758689268406030811207131894232369280710144701569064795271722250038551766947821110383600777127932973081643594273917324145052872314434136359782982606604443986212459240629335612245459918101563289146585530632970)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [162184639830051325739460439622682809345,224883226236867782588109921,210376116185319447156626535,308312391481982578569745512,93181881081063554290827707442245111251893658457206,264782796933714012697236647,308303831273901288814613672,2416739461273719729718365951145,2238410805652363463629657445546,2436488466673677744489534297259,411048357058066173695497395,270826835087190140470203573,6302334118695569880105729503722063765450376480879765492972,5709671416650001142840272022768066078205318382,277153449228916991009379161167478527219,2218658173474874466012257719542,14604939473534092629258219501262073,1852175931837007574505123353852,1812561850579875405708351378687,37191933081186291553537,549962108708018707482251286044621739857154,32173968282603196486915,36306615475246240863493,32616654085183168976134,305890702469599640033039623,91354468772952370909614726412030001035557733274888,3109858921414632362678089487625,304672329250560599309292810,26043881727984345999176293940335888,317309547632615659758158690172641915485339541842367766,2832520458062155433599218324765,26043881727981984815934859117729059,1125473186273193690495435806302118689965776031868654890,2287986436843855914930518725931,9612937585880030404177053209725538007038655396531092526386,117291216067217618419757989511375169434893341103430,20447055915424219487674521726358856,3733781917667456045622029194569,25111006359321323197835395143715901929844729027793825162204490,1822468997229237788991648175436,2297837972314715717163786212687,2218658173031143797527308801360,45677323562231731524274072920384882694458347558225,37045314008291889780052,2436495720228595432264582239573,30506011840789780536692826153129302,10527198674531214264551266044415699619635139932,2297896001934901052658784933213,295012731672674566862411102,29856974723800044570495395249558879,32911838036754411623777,25475914766627096899847911732516194,2159163297520647770226830480761,144902403591351316127886677234905126267,15172846946064592977805315045987710,27452052210267646137728,36455018197933184128386,1285060426603059688524797302272658282255748,27451889966313866499462,34831632655242214118792,2436495720228595419067758450062,277154422952952319775224271699652515235,27009258248725089686949,1339506269842891821955375832548627236918698,230931840426270136929818031,28189921929233952085425,696982703574217583366856150860193460917682,46773628212527706754082531005969578700744889144756,24989077512599129068293971209983417,286547741313379242513241531,295010370201167567220512188,696979375635865440794415236090394057905598,1372184672503469469728330842999769879418303,2476144860924882312057794303428,696981374102832883207163850541287111136717,3109856503562993133419739551182,10225193418219527299371861103900852836386578946086748231138,28042438110221288936932,3549179592655148518,2476166622032429292946103637480,1361289658887129437629985866436475190384108,2218658172440847987169676891629,1285060426603059688532028570113119282402798,696981374102783355926363648201103472465391,2003698232086028091747653624291021519001073,85080734113695610434880810926969329140,259947093583189105867265526,2297859734160186512993977931255,2436561009897618968197820126713,30992789678531565876414268742538746,3783299521304960611864435201531,10348711021246370510237513185334371796296537598,4209143638755366494642367698431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14199591515585448164556487286049515574542765615085475168761477400057701697880609722858583035581529927738076064974462019259901934711872547115186519352745125251396338714617824143292854100272001142169458471891189816420506411103984713557450368633200117293379728357864083301340176627071033869890718147450098091211105463719164797781881945778175987866944002526678294913865545962624759932411376609832777044722030177532211830864855374320371039391731855601928965706254775371151434848499367166162907844722615810524524980490419014237131257575800558133120291618912500489328561197959306862412461902483837457545600373999540142082014091156866970754499137211580128324269983830605476124458767623292055378604139322590820415822838802601221176667910865266668768142836314928653435756553480155949913544060902038862292571052149118182065094976433823911719700294562271912357713896927892084165222903029333656162154530814982639685797482105057812119727831571067524245630386687742485172047783920496762054947156128585182329053077835647726394305914320416793897535681721086079821534706229368950544907034051142681748015499260525369181428131806581461017172503510740160099915522385526237003376736103390053276524171196609835159602497265201528110434670242227174766358516945283964773917654578119682240293316104934233383900969967180021724227106474823557121945186018172590570139654870290136732840446586280761994750135221934616826916512562020966692847792836696847984616111474445966015796135851871901623611930783594528677748433776607609245579189666742449258762307125657154168989732257059696943068468068114653909879119747400243357930639777592619526359052764361926271882041640029362590333560788975099763043782150222095275270853169425530866045457350712648311195213191528262758122568763784614154464715901351737121105826928438534478947741470083117201613558770368162906267582861240803565589092441955650102193392448505088607414447943662080287676970182998055504637407284476725147860422970510908961187287553007435382507802669351536176383606604731199497066184627950537858651741529268849315343247957464513864396692873703232468888337756199802578908988322051675529075592816005525338304270176127024127449770733257464178347869534444446493782203086813386989392694453226981526865010434986107949442933328029872038918163538091908750722315300098122956701496061875676498204499824685211726386464570950455611408070301363605807793364366679944892863656113529571006756806818314729104509499619052112814406609852731968276350115387301050859278615859138389526766529134956011806399260783578277311516551871853414273898121963014186855776303037818577310090880736773942397692522965468176621655481145904937451517014361718796352243642067067939105154742247659865758808275128621961520747982873586962876304339872398332354111818632288410642741324070967424034422134734991445945060847233464710236572680625510422564485701990518236484495314856095961866598263507549627681770295044037553176363281652083888625068595147431830913734420200537670906735567566136457537552604073187037041834336797613184597295929135589624458886705111294312440716304423838391063692810030566298703750308754422258829742980275788178579626079160955154378214099750653490469673634562109933774079714224919392978236463317701508597258193009118930249824372692341976478772921048790749710897903395390709637936118099294161398092838697453222)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [301058541308287839143499266,301050571432054504695731717,1782829525577892162237975369222,188614860848215382859585032,2436487257009826217531498337802,4143813095423579660,461828407020607583086941709,301057360770741099560048142,2218658173032098565047700035093,4050661917871631396599383660055,3050424501049698372587767830040,3423140386208716382,20203587747832137356028714482013798,31288920883831541241448,769327895348580307630093933559821499069447899599214185,67798741600669224645452894423341995627,3723877189608053051911195858541,34535439789602838320750,85080895838114635599865756829499790966,270822407868612443466765943,301058836456188616423282296,295010812923025336249751161,270830820106540948193810043,37634781048553328580220,36749337333015270102653,164838876416803102332665157564029081216,1604558906218305766707298178690,23909790886787887797892,295005647150023188899534470,44214974365898902536844484252674918008472383723144,275658110588730178815268489,308303093242002159461766794,1355848464654430051045276923774328571303566,3050387024349290319090063021711,301058097577522590191425172,297428369414349415783274134,297423794045288006176937623,244588336937372382973137612716209870489,31584627239762734585501,37487819466748268156575,1742394604828461926028754881976698865063584,25680714304861597832866,2466258269556318346819215955620,165508034337998357992674528516778104493,302267762492004611255801518,84415795567531677508404396564602951346,20609305291146395414755872863033012,25533338594227804313270,256318840042486368486102711,36158428903343928514238,295005647204103770776639167,30994037593426349195068616033834690,270826097397764715659138761,257528356446190115056555722,3723878398533872664338930374348,304675872592684220108510926,270832001364804374505592527,478752777568851908727477975,281709381649664939238495961,33832128924828120125821589575046876,270822407382285270320551645,270830672082147016885278430,252571494337873805696005995373471340255,81853547887129930875219642709465898562784730420971,1260165177169609706096111527340017896493736958324053742,10385851600772502340019491095222002,2505894110002662211405961107187,36601078573765005842167,243021246520722781740603129,28189921856644709291771,475123491568997776618755837,2297839182273679124903813584638,3723878398533818590357076350720,10142403264407387631154403240318726,20284826335851861729320266833139463,37634654943364911503112,85080734083975374691255843334925358857,3882326258719940343936451811083,32616690140372225562380,290177469963009358474123023,37488324131594596030227,3297028587833333524,226095546815985660256458517,221259843537527143557633814,4594082886394812183,29518339688731844581144,2387034943335700335692430055193,2545486433547042891808925161243,36750039923142027220767,1604558904890050121407663052576,308303831273890294772242210,302264220284781502705276707,295004614078322860752017188,264782354121762259545855781,459410703171527889005483816,259946208121428378947196716,279289021235282238562309933,454574999820965605759784750,4209143639198070324804252407599,3783298311641415384663353431856,3723878398533908750318340183858,3763488853161210071018967537459,10304553583165017636569135665092404,8600633083084024112648552952436533,33832327020622881016240913838642998,1263270388335738587675477683756637178697527,10385831800987052239343518724790072,1399406600569392482941259569198813307344697,84415876746671973370733302711711668026,83085512698250258351621328679371315004,11374686894397593926383076676613138339926513469,11107110617132178985172921621992952200954779454,490041835666744533217854950847330830718784,85080409288071160260177547784528467777,14317775398827192630992840816747663542198671173,5575817938813371564616359048522071755047769926,44998851013719183502732860417935270611954343553723879778031431,128617809089700860333219428829049656055407378110284,1842276036823921285408309909340,168827047389984028249157643444226365279,124296854707229790413578925922149341025,37045548195469024040803,305886274782577213576648549,1881890118967272017599482238822,37488323869906533652329,37488251812312495724394,461847149182795861154797420,1355827192138164516632391992363336887834477,10304702164991035156725125017769838,139587679539010991618061380283449617961382667720559,430393531643407235837728625,305894243703966059134752626,305894244640800547561445236,25962752021863695295038106232690549,224881455133263923552753526,379621450422038109479049081,25680462072496139048827,35130401162714250326662263813969789,2436487257009934310518014187391,1822460533715320677875035838336,156867889997223168094144632985731602306,2525695107773648283055474546563,680641838234351290371258073467804696745860,37340209683300512241542,1842265156787323341012868405127,217629670238307300341061512,36601583168240442185611,718439137972238321397872967955186800398922428107855758,14037101340155854333073827189102480,11374665109683054191172297397450751794991732625,1306833179064121059883355887641496579348372,276871169560024181851690901,305885389230764286928852887,165508034357877941549259241934612731800,37272306354354142867972021413906551431710042625946,383169560621908991149091840032848311675872798493054876,37634727007558166058909,25962752096817538851017276697384862,3050424501787622185336264333216,2218597719509165467968665032609,28558900518836120726630953609336738,22433835080338885351332,3179184777706134175465432160165,37486918810581583501224,270825949751560991858005930,23319422911065019684780,308312981777786339131889581,5709671387402847277358333035455413774404753328,10526975420052253046024065542776621261952784307,30993245275525609444835444854233012,165507790493521178977739732640456382389,165506898364621154169946480040446138298,297422760703314519340652476,2466199027616472814692344633277,85078462147038648756967722251363063744,165508845664166816708965192033545099202,18498547963760391418614599689312196,18498547963760834194522161316763589,3793203037191682791815397775302,279289021235262444668557256,3050424501049698372592063322058,301050276284162521898817483,1388511583788788598091681290216610053625806,11374741344232656110176522844867309509098215376,3842681952546502449131768649681,6032620893468080045755205312399306940441433649414415456213,165508034338003194433822749981858994134,85080896392756504340539633194451146723,3763492480380958365525756188644,276871169560024183193868261,162184639830051325739460424228714715110,2505894110002770297798628612072,473913089847716669783807977,1604558905332862066562939361258,305885979634683029877069803,305892768649057669907093484,10304583293725960377582953639679983,302259202175839142352951280,224886916450593578097121266,30587141411496276097637285905602547,5149955419768603067422090406034060829540010251736688938873738835990525,301050571432061099081242622,284124576867660193406785535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 400839622809638552797584729885913958478655307130810499691124722945557347035687337800248396849746775202342098146507134522534920689654256684366758881345219538725288390698054414508623320845969350932701806879394351430029591112827732961514019355242506832811382787432011479676248679156590143112605643869411137892989042909355669652735867557343146167484911261143265872312378578620873250899165495937641262294625732043663239743695104423622945954931990537202871917258120149177345516387567948988213293030336371392060569590758380478125617231037638998421958404305602965791965268741171577021609888773441190855936980749700982054959994864842530039649756460652539977637796995545485458871093407395601197651480438135065567728426599061854832914305772873226180661223082534233517354664383117795937382282361549973610405284960091073546022704453377917368791935205705159912246855058013008115761212315731758313019065156511722318616021526661724141543448578019145035978453762961625317217770566104441084015110811982419633286029801347445913762607965685311390090131650184487954379034067373397631305920324437360400151588685077671974386821621117164560444884333993258365632321673548407241407279447281541518563432777746819618589717794914224721500375274827512229585878309120791167063044028446228738733231030273428875308820801577957790280002615395635834135201219874986153198168904529870314324994015657690786465540492638493004631493674878938662180033232880722108100724638769837938383738558134147896541758305192178872678631221023205876745601093226551942996800482309844592125196983678803924313059985859105854442630878710310128062325162431110377490723207042405696143966726487049310193262889519648101789755487099333589296936795426714791399933706923303273238986508144212231207053481350745758599169725902042664076293222743528120456816523249744195719516372879717759924214529558446482031963589195898557040999137712832569175591544945248043636250400498912711862514715447099785918729116894354361332714442958635071614882468518779298288081927958313262262439046161940774137305984973180477427580764039340580950095382467435387947502683133559686459392552548820478340929700793571821478082678683859373535232167634578371649631862971870135640591590496804812542255813039767915660503521589489559042045869980508222971598434315769775577303203515779222611576942710501794953984328917504515777272303028198591803955915755978494829032345444364458776063580194436931045352049949883795541857996749821920767805723400174481439351520073475792208171734184210014786900244131100903082641011556396565538922166530542234706472418253242227784183748041438470776558946468182496027616733690509294151265838241509981763640351575348004595524880234012738094831283395674543047643225667881906759619895956891190244387322532821637303113976464722375014508361018973360181396855680634757992150052571051441019154531762223074875373218791879975838489102882611910025707425584341540580385329605613971022372715055118811263590449435526608303705691589122810701923397999951377107116657470761187022304262241636932531598000748440316442545700659176560064056746322497408202201994363565012401850503200320182386447122488957739240822713092670462655177095054380949000612584871232113171437532350828499132572932688974658445342479627716067084577695623990550605053219769711576988772869282683796973070278456072729271217762296246277329068798593703924262856188132533944862963179851953365471803226640908304210424491813250653633233610972962145344323118265158811004585169523839581978471598118357202663540370561103349615162862974730329447035349552852471244517632140322207781654016098654577402656759634070823155557064679599175602191523110178882469401477186703505398873163400232523454572874548001456296673135911843377417107082542944559540286425561579490739225508)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [29856974723799454220641849069541382,3723878398533872686337485445128,849415240650838179300410996046792847661065,1039012693675765882425886493895177978248014221926367553443747246613649594281295853245220919314,345601030226698994749563647144771905121712094961596367574856335414973031454748,165508034338052766885824985508929738782,3783299521305122741461758973985,17039772999334722879350224727990971728993458210,15701080468230212646199895975885553685433948195,295010370147117773816502312,37339579100177643247657,4209143639198070324807473797162,9219960152857744753955485298904333518863144319699136944171,191033303629931729860302893,2218579583702166693220635777070,379627944792857958579607599,210374345297958748374374448,156867889868458060900203347353665050673,168167138960651728249619930630592469043,849412585440368900802466848523251121002548,3892272080959114297225393608757,3852657999701982128428621633590,3971500243473378634818937559095,4011114324730510803615709534264,3971500254099820245943413774393,3852658010328423739553097848890,3892272091585555908349869824059,4050728405987642972412481509436,3931886162216246466022165583933,117292464925288271272839993879268486031638643546174,57004139701066619050608292713352076936820346263616,57004139673844027181508324834983559838341248784449,1260175407993308677785321352192424036260568144772536387,849415244220879029128342661379044401092676,33183567182852490835319899040192581,57003961191643238578319788124891663138177543247943,3892272091585555914945060542536,1053647688574159076738704820037863515525975418016569417,849415245194553544443146553105021904558154,3921982655036946051787224127563,3825492039561880499453583271607204570624048721773595924556,466969507413929865673926831856273736115427863613806669,29856974723800339718409384119146575,20528215261982803525615111791056976,56377825827973983311955,22717259500327315715018478680938580,757354542961674095285108878016068608872110812775913565,37634654943360616011870,92450505732608951964945295504110606528414581168225,1377619889185985844709109727112056865167459,227304768017763045266856036,2337458097758224101335254603880,1361276362793781473747208582871238774233210,116928160218538359534535523171319171039962019436695,308303093241988962637879547,20689870355155956329122923132360956,3109849250008075445636906457341,2476177510334664025948669974847,27009276309283224033603,996465749962644021962737251069021739817289,10526975425369165019254164976634620072929663319,2786561971151942691687650717907223042676034665705282046154509819155381656846735749,28162198897456343797325456959104450694184099718501697515556568217666066851,422945898585983073718760360597189974346994609664631519225622436319,11151646763342011322803729122970705882868750819,422945898585959124090002149616968046417044700920955731100853737957,230707494349639763787029997144067344523573245334358591159097505051622876518896,15482465968236300250038042022825494594291606471369073780175726369539408005526037862911]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12261100034958572081226893545027240924599276831266544233741531772511568195089438570825121038809771543132378500138325638404921889183159528585994477099084859541137105517936367592352578563670812104547242350285532464660936250931095084008213480695833113297643155645322605582800627284114289580114918359795225636121564403167666781675183298596131537693300328162308322183112277211992001009575375423127772762283768373088558423504673217397407076905984598531722840325576808759963358141324445001437504602679290168297328953507067217771401839556634522879094492745516826646725817220816218655611538703214550790247783500687397538515230078003362031177147462421996054336335827426941841366271700768837023311251399542299028680446464227099163627653964388875822233151276008610986153346807876562251785230566383123158743191815266344810793666233313137433765859798983638011808783511396473664742731617206070649980381603337643453447084699711318527999345655637016218340384039134106989433355030960042700926032008653182206336013810168620569131105808701350595162812527127542402379397496045234080347622700497265720819389438638490600939511822712800656535795185805973080191447855012648558376358465335343161775181588656506522423688162472254546066526718381930179858919926468051763789491253746829246255248416720631058082282577151658090073403913855632828359105370491113175962150377911048003638178357569069750244109976634155395019603240920500202783926017932232784653794274754934965413054028978097957028188789289059779888618604086814897792285901581026812145186497054042551621972309225770765318902404918177925184752567142549339282281874009935824898215627790442906100289616596133849795191867672944044253495377820755017695720175740095854896073251706837297479890486529506997130718643433855187915011630597309597955885976235307367285408027172880397483811430317346182050465331704359024007936071524112340900577588486034612322052121329033545094647254801935812049649679255921960318075794036259215263258352770454371363512777125998069607772284248493395395629713717559062138825571899958697441615930586439208475307939689029922551322803396345312506863161882986041410005965276607200976464541229292698974541593289751443144263484796475255023818167931171905777532814893965392668548906790700730067531828955141654314672906646315480794556595298841061957051281256272312303338293249799970177614555695115854815877892240439078549418523085422633248650624207257024868271302751197076638149001329389572514897618290557413661050038944966215976463626551445989378379544732528658521596661501508252286761551360480330636203708405355125692045598387822295280196785892876194647135684307545587974527790588251377317915002369800696944097648954911743539973339534020747188388752587079267017929388917145203869763574151861566581343523635675627139919481733040576937053603435721805719742276669831656841977930777902906157802452736878999896311181517712047605172466418908179422567692968471389302499282671053848689123453129056284166941389962133979354048940057793756859323004527718135601678561376619189559241779848049431992078657790807751825167194416714501799793410589)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [64482214517930086880052348843776479902779123682686322541271580,2525695102903041231291102730803,308312980876996044913449524,51629138010981338389892840529415044728643151967890101746145846,20690494282981713766736715936537143,696975390548056225875153188067653077047864,696962761908540608199080367501324048964154,85080896392745624008163101531878464062,51629088920236003743955190252051927132215185330492351638805057,3060342538362460707106332809794,6958491356401762521767549457091928376370993731,25962752079892577376419072032873028,25962752096824622490822376517245510,20528136030194249816311767181335111,373576821323964963605518921,297423351251339651318585934,32765309057824266590800,11329791360822150714290878938725269419184495196,3723877189608089100496201882206,14686237479049073050120857462905439,11151407182623355832898196349711304938197228129,30993245277947740980926585041197666,188613680256594665448282752,270822407724497255390911105,28052054071560048759413403225362375910489730597510634760488038832251214478,7700179565895803602597160531975787409164541011238652615377,628656668678496893388753838286666133186417732156157940275965074137,92450862609888940347690400986682646009948192774877,1257883702847407272653900192478,165508682988885309616833583907001473764,10304583293725960485695732975639270,1399409925262638335228344594871771388058468,1677026496120563304692185459246086734355303,191033302783254999914650472,2466273990020326920764349258624,422945496532688986842328381587908779479129766081332371291269634982,1822460534305670535827316448167,422945496728860393080507351681293202298169632633886922353333377960,47409282579085697379138987215491855941498129157318454119537586,51629088920236003743955190252051927132215923200255300020870067,1875130786793259344469225010462065318203086880075367702800861264321538862500060104,125838018369925792320982534118384224888380337359820875632933382817242830954055179757820903,4642569838679296232312829416363075251773845341193720649698745998057064269352636082859948731066366391157464063]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 155555251669575711549106859035132064599901927888820834955687165591449801381275456502742033840258450630088276023279916848162286482589529601914934359156433211520688850035095586105003453894014556304152527899172324791164706265771579414789608542453066666037925790985873650927482453486660594793028083937362089206316941011815198511271093788589610883049194540783468084126550863278639146867941204457646457225307687744616419854801344125626319253321824198159673584322365216227982210188202731898468139113164836207053482275060722710665750533874393861787925001590336735078889595924634088423434166321701120087004738218757123302858100752139020877027730378893388280751227278085946336853389018133156443729619356622528779604184883456282212295588718620588692587686154687225390412836414897078530739619914449565627628714136186975523601438500681219906814480078461841942878564958537281339236537902276412688618981986695984421354489658867818000207332911219379125803964338121644443648990117409899140242252531711679605651265344506756722338617219994740949296255665964000425127167384295774841666949441443190353425718674146057484567958509513720879456241197899734745420774399341805669972324096994190570918380089759735488222821589529870391720275827899266447658311652695937608003881478273524698508097761273160619783260449012612864216014568996142192872182250237898309884762676826327780453849292066341835429580161300369560081833410290456671874448212031313481482744549026884967574831871391664864285614849526505382488665463331593538288279025287113673419046741975143512516243172460499073820967107445571298901737489053456873985033508355300079383219999171082656489884149049817114319104063182076482615072714511958215969482453786511685037920439747517265970890433887466947977278183370492263888118399843558509281340617818772608887757290669420788548570441944226699023719413424299310078325668854194145338181210005220212901767292176389945146542408213429432325885262327832320701104861892384922605740471200698852671568159040503673329597745352823079129108029374718718160818332222825126688553916314618053422953467257650802480173355679518110507595605460778934326767145446020969148325632820163987813545959486284042675586153002122435794673119832853716960894885676508367219781204327458777182335831815123336777895305362008856290165251530444715335449119330208201191424968399389293736974147613062969937024361427071038121879228257986034328973719640258792252138112043284416099824193589553135298843409729917476966052337806741244481903556355166520760572806670344708459561432840070223127805268966381791548744362894173248779127284034507337783293356575806493045531957527561583143477304112536912036302207265045459872778035985422305811369394840753186688668605353025670116949125254112046593691702557547517816592611300246057252292093793314471581687307247486099234674089103513798880557454113147801389256300010718426687466017780930829657532477592132498533428369581226700013437460846349009811438092913656904403234777607832835541673858406458819369721)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466271563903627561579649997939,2139382855178808820302982192518,6302379018583496550775780060064932511256592269791787359625,4634823306056432977910482160896982283893732589511100997075,3723878398533530315999117352404,28383391799640267351283732808199966620373451684981589035501318869542116827,28383391799640267351283731346519852547156126947286696381763055923353230845,1822468994720084232015351913983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 518550682033382957217759241673651467924973481254688551297663933705710609944817914070366144487407044056118541834387959895572235073707101515563160450987079285406347018166674933520117360891809863835379031495771202874300238027533737962058039789268599209802560142464329397498761271970120470219790329230415339205028757004224151345946260428222361374896743936525592104187720705956614042111141563068864615201115759267990585359181774158471073288722081170656104542393958024800514221944243277404644540122108539568518705706424899143737818096560089317208465122691657079912674791534867083212795676559610643296049086826348155452005534966879251001007442243823199072221082831398541746895146430739376192237398627273039009966630018914930168178205468076052975359206387110868005057027738058558379571125569208663322686226663911427964620194676735524039843108404942238961416562941967801225601905055561077833653544990289431479893698277309200769157262952771095250643587564874825628524924751053171285900797631447866475328041042762089781326317044113388862561821923111489393878475230765874350696064617817582216637272612641542295949829389038558660703145794980297217694747551926746469922067050094110205945192295072736183732854979717618140129745752118204428310643237543883601232067549051874759782584378269576910987659525443048124562562084764604800119920906151821721334449326601245872413901540535285496960976272412755290478027767073607765915503738711775876854180592310346820039940880985062647179205420796448270628741212031967281181262511980384436915447212772681796299626427387639742026276767077603091837866348806173609964366784683237013815346267898831324230671755454079940082902771705096013525910990896411509647364506385050231970692541334761000728879603857023806088085152839096817656365567705877366416053651400351751817299046459596620045880477808623511922374844593026684496271819187490578805600060150671914525854036613393324863940261028197527056611310185518993779660052710752749827954650596153015406502395952254173919714471304558985022079777531039596567805870250740438226003321351058759715599288529010057037619983726717317804200589672208326544098998069407608727747831622609282098734154710629936322805856504646024048406032205706437857898189675445444961365808978187980655262680644418925404283617785862477429384640152899974172530051931722289799846210807333002003412010859637076471730407018444068506936839610156992542367898569713655384870056923300377590909952501265488841153941102026046084082321923873166030772040322436113806227920279571090039159743638316730808931374916582565587676071462478502284610648721957051896292213564825940578436646809393601226293716778943787509759769170996245840666607224774119960194191652307753422335301431849233281415880572327388038555548113479673470739941419959525840115600004519053562894211968417983247305845)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [849411252804551926388766871377462176128513,213351479115639299944514897552012353162,14605048427976389699159347281403559,162184315222353895374032518914072780503,1822468996195931855299094814424,1312271049091154754894178213048485594144475,25962682755250377395123677681917660,3549170796561997535,84415876746691316183847136778507493088,2129479336930903436314551295715,23193337314888424123860321515641487862043283931954128707249037395428780940995560939265,513810151120622790387408723,27156904261108635737941,365111831775401148487540567,11106990802509693683590545104107171038345699163,1355810576707077668085205784440556907011955,769333376291930731295465842131281283187034171949064162,4248764971648702724182182469603,276870284008211258962714598,6958513147102858770824996467109382280234344423,2416677798529620899475105619945,31436566948994058133484,275658110660787773926940653,165508034338052759654557145047929593839,9991888190421782567911502359733920335821316083,34481364113432625427155368542773236,103686598897603809198485245472714924022,2525698738978325704633291055095,284086482819355014652304438918416011155489675381638644269831250592201472942079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 806102521363418102595634666706850469124436502903927060367579956324987627690135656311131440793758299817736602818351183345960069396558516112087656678662692648813186538654044908645991943584994211244407702416875894623543223361713148245051881976739808535736399043967707791363990559140784063293326686509256878596363035478121207731603906014633709139269522624341640910234957630667707629237049821195700830951643355347971940617246632440273147314064932448315567729940634371081226535199853718185654078191955407902455008563046744285512766036531569222038695089422135136705587383897479225727895101349268449462460379659231255368680697440936548262298418007462745558206639922080807715183339378359696470766406645381962804538993080459594577814842919624573962154315921953598063720571193078682617554212701593384676851658388746129920706528504515451201227391788631655847736278577533081324371544335847642831649005361384499729361025606987483200538801805533154269743126853116349843762280542988908280351103689265441029753459052399170754269908103877907138451211437434511659248755305590882451368542978554014036782975548314322372719684324291603366219089170150777715411198384906280472863601534983864113207729998520401147175293634939954708636889694729219231494954790844217661487463213005966274657619280967702097448367571328760141221119526385226191905500043432872984318827736606426383242506681766541317093653183122162917436007640774283226627179013831043430412427565101822784147375727408589213286855931390751187173417041165579709057739712261071775279491121190102885237156851992934294674833989573061454186498389548318135602341225647265405735786097554449981025661671362001173049127253061934406071417137264239774501056571284200038422218119144734271082122610853728173551771912040996898732549382785986464916203408849708993346578145057589138606603681005320704628215814554467908096564041416321936067468032517921883664572566213089617799987621008255881248679168824215471232383638430049747189929574171115091095583618699411746493402830361889525157622686780997257105033311247096913576853163884875650722680874744618829272496759522439172268725492799830560596241087863413062519553967188241604385552108563986068846814326125666441335041752014200321270680232715572193700257381644292054117004917053718086312757444188557890351840122911655772791056166983127379831756012132442231754493926276418612181002863784201539370971600368126938666791045583715565264424769961107346798268536044592770096987020146478256467096280981659817935032562058249336346685661342774037201652936142596054001236694171647623019586966202526249456032125056353394079297429089568190549263149663994220777933709372946877612980323181272001204076388892879590913424345041273961879823930129715612242989814302318544810798295481383757148261034166655722277235273644696244811570436689929446948676658375288579664974967348198677886793307514291879253437811125923563931907417800323982077621106163887218064206644773458)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [516750301938973870806373122228389244585609308168749500632597209091,11107110601842649133228726528562133847828733960,37635645818847963881483,2525695111019770718121760628748,20284291498607521620078488072298510,2456294296310046556039926980704,1742361374128329600510502199574572821258363,90986684594545522048185434326491015584745064898684,33059303885337755951259,230707383975618107467655611109923294003615275449176899146715841696499032269024,745385575837812652271560377575512045722300529945485544,3763492480381408787072150282494,6253327188654598219779660881420470333646407463602897166592,1399410589551949245265327084017216603955480,2297839181240535331790813045032,422945898267200051589897239849196046498189872724213167491948356024,1034566075889628501795970673167860230922685,1399410589551454052321699744050274311741890,304685908125993219816989124,83315585009160209681314189939584009325446165176781,6302364054268767311772795627003390311466904192560508314062,304675872592813963555414480,127827554245526341301316687119381181958673302717778962483717412403795920965763428868956668,41966055591464733467148851944351582391333553918908560413145894893569057279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 739749421436963457897698248465330586577476584198642929611575835180672390289597586644283089500632623665272001519161884326833011904769830446421453191982893984190515738235770474674489653160286710611084850713622635978179325665831459326609200128307370514166523370266706906499629634710264859697187408193451823638260928630655695187877523724215588086873113972763163181293471211332435073445920196232553562403494037924967802431380579472457632329576986514630080599866636829035379400586169468401005625266237632575408623660465364556109350090918294931056168370685074149849521750036759692199987501632570030762594303941908604863532255703878908478554140495662586605339213928453490274651330052091548659392370230748549333235685121329100574993499317179773244203376190633393994476186549216027801080597638662779890895120805973723330639429722279949765360895049047899247713578724686529815340803662476883102077333096198710548989262917398934503816618910067484671271730667864383773811355272819280347216682241130653846647007826308043124847975263185120380487734576172475798930843430356410621507665158210533567626706907236560085662477792758158159299534258147891172010369360941726451694538327055345940591899940893433863647761919205535989584367096146061888096004097633579939670514337014710106584033699423126010434942672967361864097194824016858655020112323414252067154525908038930159239057625415192336968742432644803455194648975009141286922402112754870386769991821644334150958252862278287277018931789665178393688459056003324795712294370790594212353918706081539505237821016400179465971397002034190160833781483533548989743396701685199944658380179271884450099394881280975237094803502549960122210531400455056339339749107705444175119926084261135622203853444219545656072100718078497566826248181188124359979278384209470492562106144502504390488619194978698246315127746216536133672279876482571728902961848559969292005667281005152780152083326920705315507767276640533978509545736609237318427400743312955266875349000527802803902854622424124117303993517137077817033508145131201463767641696327608832628786533350079462424932431043000226558036919671146631334268577229135096110822954903946698585848785162215087472531544844502588603760145420389540676278210973704978578021428811255080160951697416518377460922414106423206976626824916843806186018404307840985317179211531125121008549802107934701793882742379397616114702173222532730704985530087657490998062984047954955970052130453307500943481536371205685727610410795111693142047056269565645150512410698123650028796271982296752966669075816507208518781598425620568869047668481209843342153905649685723053227404950839163543151037703418908839050918364276842945223387905027383425473202617484153231719072590543558641642426614387406255157108609192795318072867086434292384195494216511955277881496957964008352673511396155189111828471824412006252682062193526898803091779178979762525569249363032720707750122453031210953506701395337969557121)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36749301304219057398370,307092691520710050530140772,307092691520710045159006821,20203617472900190184652652403368552,31338430794090024477193485965053785360302442292047292324323968,299836627539363550102168194,10304702164991035156720726702826115,10304672454430092307594128318243460,939963325915015088207661197750950611470280885160518277,31436548934595548848787,19960307762851802840660115499066005,217629671805568766222148247,119643664167198542144688481600547988121,745380460314478501563437346962672437931529879484768928,4107749086650344102,37487135018548069376680,4107678717906166442,760343313274623674438515747765334108562040943325881009,84777398911387017585640409411558097928207142363828,6958491358395361057160304187082307336793105077,11151407181958417266929642121435045386634797752,270824916932271175287972537,257528356446190115055903418,257528208872217734170649275,1713513347186993917326355473084,64482214437094428910554593781240410259344939670320579491340994,769327164374579959639127683538153742429230142935933635,155537363788538061616839482492243026629,769333375756609400691186921441531178762814238269252294,769333376514938183280772073546638465913517787008869063,769333375979720298516037118149781227369957110865339080,769333376247329240898404595848209846641737448937104073,6302292210865442960214705509568079317427463150801370620618,31731696813386354172619,37339507038185021809356,37339525052583531094733,769333375756538615976530049195059663259071256416101070,27747164064665387049679,287751354254497071139168976,301049538270257989645083345,221258367852090647583957714,454574852247034997724979923,259946060457416992473522900,295004613916182279050863317,1257880076069948437562737533654,154207811066227980487726107126255198935,1257883702847082958498436784856,169496042942964940166221211497315312345,59819560017913151027570184429605429978,26043881727983312981501561618965211,6958529483312086994286053343655523115944059614,466979008735581115655954979302716304633681298799665888,736403917659438176521336197250976765619235127888323297,2466261898843615266239899640547,1257893372925798622978890539749,165506167970094456809701021045717082855,10142324030199653918879105344381675,76740315851101324922250327084530728088753134423828063001453293,81853548186593037870064481060550849173017295069934,212686865177167964631703080961106027251,155536227834934048204796763342107452161,57003604401506774526936707316375065249389517939460,1383072378530066834226577860346759849059078,20852783340498275064686309718926088,310731423748865750737003273,297428074212398826846364433,11107083383240411468701971560305499963971740438,310731423748865750737003287,1355806588374033394143663905147200557949738,4468072241212072750,93181791823625616380356045878453795623844837204788,2476177510334555939558418129784,419653683949027423437306860064208443121949304442497573747719807882,217632328136715380398171020,1399410589551463972768451295272976413238203,51628377710591225189048170446439745624491534952220544396567488,264781763735840319162917828,1267801731894731082500184089542,422944491803960752694956143377008322032858594085842133747659318235,32321992601750800540636,2387034943335700335698604073950,1904778086091606415717505146181934452465079375723808032458893815578318446900683775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1596554912138886725915482510961339757797717233559431331184549148060655102483857816980387144299538890435765253021293062928102705479161082103024982803108378071412896187442200101008784338686592145960383826798553734466123277877237433031133489131927532979827225523248972443282980345210212717535656893621518174418961033584712955564273788068420068172702461505804523727666333659434667347903322144216063514092850214571456268166629775859264468715865262614315121977418671860296338243397905089988390405816356168050489457932436415408151376740137221713405776482915027072110284438665973687668075449550106398292419241368250246402622951746965611913447114580798348831722523968997317078789689107584848382554184985209383104864129597280224499549017811891450302515049695137280148291629383090516899586597420902906580865186131700174426996498667232349662382464398222016140815922986369940156400650745786132084963134382977712159748953115076126334273894334514534354222997385301953577133240708116072398918394720198163449179553608361956170826369655562679525604769547262301906404145701977163390412467622214178413161888126511551936667294195562722714295025040940217970797288578132039362642759813334137063318625478863758988058877193622464819189014626799204473231349760282867055123646710907888473944735243678560997235065690408611499707636831456999915618199012554081776380544797918334318778813700425510583360088857208710414679416257694908383978300083069205699568083872034209310223121690921513519006174074875048157279003584115025794273396005975415001044389373202726172329284395215789419975931426611006013727422971836449967768839683952137826631338037969931655306359337343381171815699000211455758010429765076026051128902566230571705000870461042124160096301883967368096539226203520794535733776043067838027079482270300867076137513888315666373690020184307198170482086708444768154172596082691074022928420221141202411123428629095181963580878497264181649649584755431693099197114961551875620343603403508379524793136063009548036963467406402162111256099639691365949115709460798832078459629358706432225716692295235065060973405506257907444538772640812851141985201291553714416697857275187916861037797025055357998480881384773803230392247432548571697822969513755611674384785053584393925076989222777226076332054301999188936737967927123115860105208925726017933903870928302470497706561691563411740983701442511934719494213042507653076194019312137068024903572168180925407191324157436134700464236882382905163594758744393350687529982793158392819970220739584919499866348228508672968254030867361004928341559271391475580088711258777259494948500810732113125498146552679821536618899314742634827756566123595150766051601779441514516918480500186311594737200719481934575176477086877056913833177615974688134009894067312811428502009436108660696838884515957837012880330982905545000371125086864767670123456813370983079676247390294573932253133260842390977075792682200669456284769314089756783646675726676859839686997718984676097392121846646229869422275780907604356605492933008051378178115050925720469259848887249799303619819858523548295953959676053247224249506123362213841135298796213512759840214199217060088822206258820435961519834104)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6958447802918307437370203529830940570388997398,769322778442371266917111979769558611859591247287952695,3109852884902137712962876286340,92816460754423165911686991636855074602786768168337,6302292201000039277504010496678929538015475217457006650818,28383405305941673843751908474811466334483788589753035256816706699731543501,28383405299359655614467084306191589604254386569822091794282387246337107445,417989495990380424731259530147481531060774554093209061082461513213,57003604401508768693518267827252331316385058858495]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 36133702390180552195908734992593535536836947896634590247476805810673816668422291881367836155294485153369059677956561290270927235830612725363410546796876015790565221381092054816837504466462471766435116957578923119753882204452088096904197434206309503294578372246847585796216637652459157379405820846274653100476289803557933864858183399793970512560346383871301372496860574570467388594356083941683579966294947423217423031498440031989724215478764319500727927466951501938000857367952992156382975568328893033633368825835959928891024172518992604577548538438169439812772661562763361221897880902674794116317986001606443714442937269731174577296400824618261526992409312059830272079107568828868687110132867900739291857428231078543032852880653515989744925749421244326246658815449400158942730760446104784410881445496360010945664087063531617517835194845355886308701672606761444182162854581432329476609732161898361805057316520304368709823886287912854490869503364758021240016439508897752669990169398460731255984016943499846132508477946481073978799435297659555850621637005282593518568674075330224117470016434932532893052437038504665426120832856995395614219830611404191460598293402642263814515434572735797231774650600061821519644382145896588999741970477307001324195293398088853381318654847589139632114448646080877249507865125467562351542042265469479836022526328820079659213319960484079500658238800462758183317410433167659430999999204253675334755428942277367528855079418103249032398556848272926352995761715748601315070604749080572638150939857825588529363843086824412432352577465080769757716622002104407726667260731036748370181012967510610475546026810779108620996533718453926787686255721344381911514361822821871154777167340073335201972049168726552725571689783884483018550651469833821452219744799955366384960579086952968325739572427770707680843321119133454586605386560695893722038832704835299106167298293773256131315564079652461022516678066729739000436250217087866160674823616200140411903751982358638043679441429414347138563487182501832588978987739198268145407727247936099992761672835248950146519596654744258946633143824327056863120346929472971727372560071282419381393197702476776024372124535462900676074244797220289352364280552591440487720270534188099247220153100204272667099435979435923659796356113424955332871990255058540416720153357837499872447304045314041994283444384101519139073832603910881800019600272860503043116934002836116119749225400651411236764027267021874884537439092666335435483445368805280548090873110690200390689260895721771445557664311576893218542072692480906664683376002605692530898304565063046855906975866555273001731833823864556593471425045722837782799247108596399751959130294280449715547041585154263306626284916877583080271079121447501104835647048533847661210111149776504693072438931772234261871170461869771455576161386996511157962342491630417696391010588896168522556754313102004)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3723878398533872721526152505068,295005056854223827994552046,299839283870510164278191856,20203617472901961162155721067734773,1822459324789465032247671531257,19797731541939723078021076520543996,422945697620635854108369197839503923200606539981254888456801101568,257528356446190116398081793,256321348637542010306766594,2416739461273719729719708133123,3783299521305122776650426033925,3723878398533872699523302991623,166173459780906356629642006788687603464,270826835195344703128053516,191033303774046917936162573,2047347418577496177410013833326671870895892,31140950614475461437205,34535710009978527065878,3464772801015015646883960658738029268406014592528047472768324765361946,2069065681615862216261681366424210197325595,51227280879324157348202487863044494650912888079353576202053404,2466271569954772120498770585374,6302292200999905396799598857540559487478608516243434383138,3109856503562993133414639052582,25962752021863400147115329056646965,23204007592447390921342438517286711,257527913670269359289575226,92816461081100220736602829895634927973297193428796,168832158963307725215799782696006068030,85080734143383199721572292067951683391,232513542619161862335345650533164496501442810222863200196460706486603057604423,14318407026049481629844376046253218470037202761,379621450331966111025309517,93912765622524450502445932436520701664807063791438,37634745028553745442639,122303256102468868907311967960690468688,11463802731668520931271384090975332118008047441,93912765660636075597591040344418657697165103474514,93912765595280592770532885967242767295281978287955,20689919883639926498482009647490900,286549217377104904187684693,218840516320954349440083798,19148337890964084968898972359731032,286541542810994300634933081,286543313914598158865672026,214004812880342056900110171,204332816153739643618994013,276868955662456549825980254,291377246161510411371685727,214005698558268964837664608,284125167019377330106541921,286550103253166006473729890,305886127100489819698898787,305886127208576210755790693,228513103577578491305928550,286543313806511767808780135,228512217863613990256387944,228512218025776562190559081,211587256515142956725708650,93912765655191557726856024929004663978256812091244,204332816027588276517742445,1753127427113978704673181804398,2466202654098675638393698658160,489637979093079932081940339,4050728415875548197670886123382,1673894428897408703678932461432,2505811899652529348673771808633,2505813108578240876911889622906,2505816735651063798760880351099,20284271691566893090003064621770620,103688383868510519934132201665868212093,93912765595280592770532885967242605165695392950142,18580450235147833857084915903768448,154205377038414166710456930107738957697,12657233855728945638843095019825030,103688384304304099831715761307719182215,493264757777030476095956872,479966573761269555174188937,484802277111794463077705610,475130870554877429680056204,1173454295151523350100478523366777042496066814380746638,103689926074487846655026025580007925647,103689601367738284494538955503528748945,12657273489155673152846862868162450,6958529483311032279276102957062569783102154644,103690169502959135913227271579154294678,6958387902586607103710982035884116946190477208,103689601397445212166333037499316840348,849429868568241241401600926959765841389471,15878980009228205881212019867121577885512050592,162184639830034396645680959728705972133,1257883702847407281449993217959,137388112438585531025550765166691863479067818993580,301049538270257990450390957,1101538174270819596618407269463474915082537519499061166,270822703088575216857524143,6228807262923702725684451211574159685970446875355610228659,2317687322395056865618732918708,2436561008569273250905637693366,33797732176031713470394,20203142045897993512770161129433019,302267762221753456221333436,301058836402119036642305981,25962742157029449979542805238556606,25962752021863399948954746429089727,30505942512520507894598563736070080,20203617472900190040530837998282689,3783299521305122719464814520259,33945864616753132087239,218840516320954376820500424,36454369571815103014858,20041358140459651105044010973931471,34536232493501968689106,2466254643222392008638748043219,218839925862992413916538837,19797493853823631704524158703380441,20284846164660239679069400882587610,137388112438585530051886150960845076576627042461659,41525138990643199313694232953701500056622062753708744126564574648277805026,939907784882942610096387956626444517664911505351649253,2317700629729882789373604145126,93912765595297873464783500611832021649084765841384,3644650234838872595242509936618,301056475002731200464693228,20203558051784798082615562795362285,35130401220743132444074223239964655,63076143708250651719332845996402503101909057922306007238584308,849427873185150905510389067467705453258741,1125483417096914451555296939862928928992283107506661366,33945612318398454048759,1328622547362501875069358763730181928396798,133602343173076241133627596875069925375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2250106460753543919551363514936913332489518205602641568021553246822876748208073803117414944646101815166157737782683928703482148290630234632675647478421553977359255759054655681316872819840303968636006475897600969665067858149429525890902203021578620622112264605749110967093626268591563904896474728376257406419010015619056888169487331570383103803295442353310620719317097245204620367273818744679765546302453103389692279171111279675910873376195196195840006152380046435775087842336237873304847602668279794396552327095821692636311656506834680883544748173129212034106865636332999507387321399526214536382985728557634109928105500937702603753266779203804348344451577549130613764401170520269839431772193216822883067988244674957799933676084385263427062585469642968863059282157290777272539109999091934135208828738108414579181713903814757217596290841422757468007295664787190619492053651806377166572882481479213674560956007936098121684949467392334438130262575076754871634479680512951727827604969302858467514169228658099898714764138228225185821006557832586394146913931630426705937530518310820442437338373738773527170387767935812878460458508294572895922471851489231555909136932565023142187297808329026134937660483625573043004380891824148049627058161445852756210958953465944886714949687197462247932620727348930218210540260414809495744404732331186532171439671126830429054554162247849774367637908776086770551634946328204336905254391551530582043398471330931637963225423310753275266435692090701152526164531972619906255618984464637843630743688496946333450438113401360731476058207234937790865699126630440305044883165589076107444125963453866935663245154641595192818367527967044051426801189568817090744414959253655466557693015800676356609013123874291790420577848738463902529121885452093648371176247187375740747466180857255282734608054602457631906007695561013137332445717374416334444654399681633325295868830189241202281250470341468342741206755226979187684728918731560874523095912581146748737624385313148203241106949396591059766492215610090981402764290004688691098555437326676489865952617894980204840592666438785984691638377699436513156260226115684887397939890285253690730585037432338404471917023357983176119926895555926223453164763939348412228982292001296396156898150123985115671987552727817523345493668690011937968897862947444130111207346359516861495016129368929170036223337681699030633089021382273087011643405708414302460292343245861860783838141850617997785914019942287247042156336752767185270940704706257432849058618875473476018457460700689220848016569269958025086129887367218078819343497520773731791071971616804723098721672600932016839737991886223123620222690635763253490542962568723358824310800506359937908214158875959423509342958280110154179699322131615256642339260926086135906873557514332930005566716060183191664798483917732263556962225839739791295390669804882359016081722396310525712746248524105303014432471561441340554511968036469298161574146480075158590264327079316251422036524957052681765803333052476425422285276274518264503150125331947947077808666572039920086097799629156205433056301903685027837659477749117421320344923271453956032034821425963416840316517747674517330999713004869617102967963171384681383909607089148819608606996104681150470740341495499489836994698575251434344096376757740453879836246407556158265086914190925809438717343962030906753148333894117663497911441972913063827875331773739913836657097873523620440747035537916815136932551731497041542337879369061465533458181983750643519333)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8207670698145185939020286373785741442686003202,8430683597971838543104213350704186080671705092,1355848463680844658961299961996841650628616,11151712104870540692479533172918420406547654673,301056917940763950630971411,301056475002605855333820436,301056917670449016942241814,32174923050122514114586,270832296386490006026201115,299840168900000091882530844,2416686261453080042056167860253,257525109368818199826409506,10883961592393515097706279592142982063202379815,85080734004695224972547160525899835435,1399409924938080167488070440100663796705325,3464771154908248907875929033530818542304629085143157957758505272092727,3050424504739119251528302045241,27009258244327043115067,153830005858558188855064876235695138829501859539017,1125538955407991090538326908843219766863535764618750027,20690216989249354899680421005207630,17282405734701847131815417668839503,10214901092242845073148958357365887084354480211,1339495632368022472402159348249980985813078,51629088908263382330918655474319852656724582891974410627852377,152877447324839575794104309282253973594,20203429250403631158621121228449884,1339503610007627072013936595973734365276266,25680714168521618991216,769331914254901285074260882617543800447632311034194237,769334107622568771908721224881788830681738992614779348,6302382014662210092521026918984501971105645484900499728864,1904778086202330989091537214753422080200413825750783338787010344430720593892878829,127827493537130697688963062978922336299116559632602921203781979371018256843009899365280255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 34219692884996412149399585537776837057954129443462224206733501741693054460135294844248820710511243585509206862994136388432428555031041343686603412467436311817314975613039223900069693579200009158165639816072311227328755975156047702785770016920832440264088293980695784443049309231060080680687743225722658654259667223565262897779866360096206773498456360754029586768796180958292483985313853370474569400073360884631121813050496385366597481924827758528592847756578132239302967419798331092546930899955161001636718648880679490685547270087770324408611043174175312947859704902755058468897713811473620101641164815651541546178489910778423312207029345108331325957611954445147749074223050109185718002625856875989178402842283149254489227700204405621089326634350366511901774297918179996417595665265774644882447337655957545291183079074380001924802525929906967035225736851341855898324294082461244878476259895932829238777989765352527080788867177480701542175242995598532494410621850981258487078540636575478588852942926388521202307426185665648510183909897571913709103952164842303773152246857650375456926883703220167586914786952985376454490920209870652699934323384976422179029961696945110419499229372143930676264264787142430812932914564445724649151896466729876457177927167754520457618923105863922176045904776645407605760462093690008716325305067097119397120480036452579440779240398281755313174560101793359871981710322741546484055803655200441455415285867155210954492816705048094497971537719592634834915666702939830345510452110520679395883364476872625258650321739337320458111661729935809478987167303668452051175366407981735601262234393639860334090113485206830644657692477548851257890441104557408741486893172703585634466278161680846606935785491742664584556252395582867299232276665368844571513176029303906038706749458182358218802748612620768084620487131935244502022400319836128038123163859889307959692426569178617230295792097522391809397858634366039736885268071264831947082794064639619823331268152905968617818354256504891254353738062638994616640551669625162605312656491180532574069169508632656264604712256226490100780706439282425046315908805061856995414012175980021325010931042323305467992788920038644069584602425631846123867026590436159942992085561938858544800724215433931014769652472633253497975392998050518056110193047413212115012668077661433703340637834562369086147212236127737697913515576654739253779603616202214159519100711431312467645814273225804494619967111446475304367889970360339245235476622400893973826823668580579294814290852977683232266767670523815377883664269463635941297251264041648859523001319646566347931293298070815357567382948057435409012283529602652043571760499608456118770932806546833516663419784382636384279079189786214233343787419647777763976418746760873230947222914672160000221116381806417607410833533898112001832849297415622239540296411002998031498004847502247404994714891961494241085352746705416585309921261740021080209312170506715516584540114240)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93912587189319004525666611647649389623909641234994,11330134397353536242894949684797308694294309432,162184396312374597518346072407617186362,122303824069362520997886606076418075195,20284826335856732030056890752543299,124962604668634620583990697601711090245,169491417929637809093042287022388947529,165503815141246118280993857024904014418,550807456237131580336859351806698701793111820985051736,2287990063768978781201242532442,310731423892980938812467806,310731423965038532850395743,2367224277700580852878193601120,310731128745075759459641953,299847992139194518105270882,288958509042536836466879075,736403550098517699391115895609134915162514868319169124,169495961308245780162544817367583435365,310731128745075759459641959,1399409924938080157815483147394946203953768,422945697620614899097669965673582478907246153109264224121361672809,305894244352561382026783338,154205863954912074556499510133024238195,2367219441554580536592465537652,2505809480029768494561612409461,1339503610007627072015264815574843013343868,164841553902874936755358862692022364803,422945295272982883286666157258206180066587135792569671162797107970,25475885056066154050721314153540355,6302292200999905396798267114605216711703344582606866754428,165507709819497895106150082001830292361,1257805267187630472008830813262556760517516,466969507904568043430725670543289022620852286516243342,2069068341045964078056672929738389506108304,218839483141150066235812753,2079954714274128687559286910703878406122388,14317927847324904284664642995335456950452104086,151546839917193826376450023406615538583,165507547560193260599097683568646564761,3464772800613894157986284329840306329779029708892140166177357908814757,308312833285020256876309420,51629137999006159349012754078769564608314303943991518320012249,316485695067299025818944668400203473468049148604445703023546335710892704388872552976700702985993596654423547738631156,51629137999006159349116203241708176582160289221062830519626751]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 881997270283496202268540562171077706674403846355098572971882998144519439225982089913898756024635681363733247652924081375129963451274953693309993746990166870459363966709320457925411398582404818297061758897503794149027987591330561303487474858569546548037286325463258467953117783841900936544243364800176442740663397665740825368597808624566116392077265579790226245252019906132366570049708861170592738529725870604539933765966335088854798186358921086600282263633955239370271542945183624617653487266840200479055036328152298009728630683439305117184434710884818298594271145771908681615246922873536310228249521802732993396402949212727933434918685521337235142989266101312965079865842600845110540946072698033268042677977857773005697993252999947387567961906427491953310263222700656386408007320533938307713899354805495329486668301634986751562406052526665093646444147360811717744286570929603131238666845611214908359642155333939020203054119314444309903818358949245566342896735742019589772234446392407062575990713613449450993875991412273652999597871030677477935533887122469895508822319340677728554869420767979192695941444410718984724610515667587663527646295077834489444872049958565171501247224060931832253516253768422070993111825920519654116950831762623428736694303467945098770440096716980401216302899772907364437140037978550768101838396336866482532089424043129974710793241634615917904648811030904405039304030845980805365748826947097781382229429315266496325881404715464187534404638880776586626787131481408635194016956217538536725262812845661023111150574330195691369802601954610942809075148133313618033702150176409598003323947159726549032219502200948272372892217541960330054886263088997298872902816708445595757762657066912612462768155203331332581897214572518280733009244022525162891394953247597076523331401687674098723108235321271358495557526079424342414020508389391542365638414489130702980153333250603149898830021392072973318444586991579337987116659620018315657365431679666253294991129715296712592590430200451361068571520880433465359363981775700047056630589210001617648010803425132293619270191698092324960955558400054718560530320425196460960078772065378914136123214931182511836383219994438240316204106743001610879882790028704219935799304174692057528566998059651405860152556396326389057259437042262396741068539151172479199558140418615405340938414812923933356596417168110435880734958084361112200685986821078564074872135243043492801170570950025601363099222040587098161375690202332920017750519175112876502822639126546388933254093945654093519823691651155035369989138286227534444203922350059734194113832712020209472566268738860595472263236535434594695785648171966460536115984818587679634961729786950677038126215981738749838851539654979771909561160772706877680014159756104303016632357136550227854870311394365422217431329344586940046541807402191109765144359596678966528155696458541089126618561712068489362658734920261063497024656643178677119003064761138022805375213718690060952969248)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [769334107622568771909045763242487885974606547021343863,93911471977831183060880721314571428608858437594263,93911471977828523468945415921433242401969070288026,93912542587828607464301470610059248151744222211437,93911471977828523468945415921433206392966750285201,769333375756538618635797337149037475253112930917297580,769333375756538615976205401890801446943750658076847578,575682485062867825369459839561976709951312993060430092589951001795885773455928617699229513467718347402751]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2070420684682830705385478208886186308742210147626992345739971478172638886724045995024750992206509322434361755000261659797802422491789629036781122745693042802836545345597097137392278353517164456530280253617193060860441310093180501743801337917186242007386879940560793366817263685335625798583759444000269200896321819091626668830863927134600985765115053543370315744412766885036130490419471404716145106717848998203749305986588814533933385547545090063788641387312840008120256083513443959427458746329766798562921203219446772295251314100137280032808289157701247278934698482624870407622339868710308679832415429666970608243584817602914474197850505194519407909738839019644900954424000795519438674248415406408611118283494644694513440960791615161040923706934872553609110773251291288572726367349386388686420784229576415002688704309150036159341773637289076340118907998290226193042671521863747239539137927997706029366138165685142956547652991806312755161762814079060619618288207261531804667075223724687694636871440128377520271495504950332111454402343366379193018103055859811429067901832253812317401244070676881590066639217782418392896099724866087279591378632484647576912175370907392331765748590629057473757384306343300811620013973678853879488548119341308917077968087502017800572452662869105346783836218685830616118240552577536129783813476328198582844548208948102387074548065658680887116271944049971196189831037982797695256102253620783181248636421447857587314472234332936349615225109314501504482691508699170457193227990285741115472056360944488283004529684043171830807140372280495521795641846104854805507329698465139714633707005907647058285868369028320599900083977732240200794813360730790279769162700884569434898085275395687480258350751940130929988547227965742815339814605106548700613373482480526213387519146019278494804904342110849953465590377121076120896223706519158228524844951918717973110924162559868560614042627120346412678054649609526355069228399981813509350331007194629112541378035208752432238943036128388151897679011101864279324301294723590584942102881320881245237682826312976817331671299320538205186511565145988119726077611997105352989739249493939298026129086962581700799776972172222396353902737070075560632875865857221719088550895011963543695588076992330195971905226007466461121048875773811715599616598916256465025338732831905729191379830208835027267080460457359371430212068443929626161135857759497078267029711274065610970319604244507143622090857957582497796701951898629698009226011242440036140705400655191719871486676862152496265356274785525703700949273965171657475872196784989850288715479390603254940602570396823108235369050857222736668153485689995536164757252319325183878403157181893640637352700688775365607200530281573032868572235936322653368832323411926830001772063055864044745135916373233394466552104030906047709710818374718514849942109906575994833)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1399389981893129996492645381710423530549070]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 335 s15 11776 (Replay.Compact.unpack 335 11776 89773204498022505257989449307063338476642569033909477647828287704972871730439783466946574426083396911897919063688624483347526035991813886719997000008622282028539632328709555136854614429672687852365920282148305600042255014667240281340277768601510651643390457476168072682857149687765944751937602251208761313136443102232888889361851085327638013294117800852186686165500910535853348620259838678053182386749089264677071299944770569575661031244694618003599416094980991226652327240767956791132722594886727080236388355911227416824701675869895233967032962716857952568391639085307570313004682136959690649779932862151261614525178385001812955270226680278663982066277526823705419168595734774830861476953989229695999836616065770756691957946325767983194427711152330857284350357796004084638758492850632918557779683614097714829708601714572886034423099223274056505583857026925972618561835323211285652202432510556961521213964516157456915947292005904757613165328096641700547613943502212839000802838883875182510810594459449299386452116391327032743679021971942363059622283444142375861582185507391500144914747987552444204954182125044140901230956716870196465770515027399489971903595553368696153418807763596529889745621662345216257915273621725574927298484916670363309147266074900460206249561591776145174751704974846578041000854895441051789154217333725432514314997604408939251593648007557919275728582436572181190394426959931038802052395407029523403320132402327570811314866027726532051909051011204578647056606962562269472068402336082505170754444811990876461451332633525848790838418667884270759727544105619688675867951535378607128670156428880211832938175069771659419589767619421150469510518031675169610001392778398868736383979513079741797044856746182924776372825516218593248303065078786103008578282001314640895772350532179259793515172034570371990595505781389688912547705103820247071371026106417979612863688482559270301593740389675542919081951654623154997785215305318158705630339865243504922778507855291246784329325903871176179699952167947688)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581972260136620834017742141611223113500870173669862670336 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12110
  rw [show get s16 12110 = 231584178501592337520581972260136620834017742141611223113500870173669862670336 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581972260136620834017742141611223113500870173669862670336 : Nat).testBit i → i=28 ∨ i=44 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581972260136620834017742141611223113500870173669862670336 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581972260136620834017742141611223113500870173669862670336 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581972260136620834017742141611223113500870173669862670336 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
