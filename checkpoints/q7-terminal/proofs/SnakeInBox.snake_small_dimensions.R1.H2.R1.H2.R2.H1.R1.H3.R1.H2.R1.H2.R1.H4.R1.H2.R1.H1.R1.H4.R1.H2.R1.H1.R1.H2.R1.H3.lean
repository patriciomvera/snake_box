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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 37935634227203)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133852209157)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 42333143965709)) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 1204243) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46730922074131) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 46732801155093))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 48932092846103))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119307280507017) (.fork (leaf 119307817394325) (leaf 119309428007049)))) (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))))) (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120407194820755)))) (.fork (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52228882915351) (leaf 52231030431767)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550798350) (.fork (leaf 122608365609119) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 88521357598865) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 23641983311875) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528894275619)) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 97318121824421) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 128104984289447)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 103915728511147) (leaf 97318390292621))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 130304812884139) (leaf 103915728511141))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318390243469) (.fork (leaf 130304007577765) (leaf 130304812916909))) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62125695688745) (.fork (leaf 62125695688721) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225878437923))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 103916265447573) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 105015777091751)) (.fork (leaf 105015642841239) (leaf 7010591510958326464662))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 66524279119897)))) (.fork (.fork (leaf 66524279021593) (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776877608))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504349)))) (.fork (.fork (leaf 68723570860085) (.fork (leaf 68723570860061) (leaf 68723570810909))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 9298023808193998979228) (.fork (leaf 1564735) (leaf 34638576148511))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263)))) (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751483038) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933166964805) (leaf 40136939708425))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (.fork (leaf 51132458688525) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121509793849541))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))) (.fork (.fork (leaf 52232104534087) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 1744981) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 119311307530389) (leaf 117112149942421))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187708924056) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 139103053766869))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 52232909938719))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658223678075989245982) (leaf 140202699612375))))) (.fork (.fork (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 59930430971973) (.fork (leaf 59930430971941) (leaf 57731139018789))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307497681093) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (.fork (leaf 128108608413863) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 61030211084363)))) (.fork (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 140203773485231) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 1974385))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419347177))) (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421687))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283577)) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857179))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221))) (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 139104127525053))))) (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358953183) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023808625))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 141304359002361)))) (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304358969585) (leaf 141304224751857))) (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))))) (.fork (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3244301)))) (.fork (.fork (leaf 3326221) (.fork (leaf 3244303) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3326235))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693)))) (.fork (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3309861)) (.fork (leaf 3211559) (leaf 3457327))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (leaf 3178809) (.fork (leaf 3211577) (leaf 3326265))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973)))) (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3375445))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285)))) (.fork (.fork (leaf 3359067) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))))) (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3457387)))) (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 67)))) (.fork (.fork (leaf 195) (.fork (leaf 11543830572) (leaf 12080701492))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 16912539772) (leaf 17046757502))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 11543863340) (leaf 12080734260))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 16912572540) (leaf 105562780467216)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 105563719991326) (leaf 105564659515436))) (.fork (.fork (leaf 138550008840236) (leaf 105564793733166)) (.fork (leaf 105565196386356) (leaf 125356405981236))))) (.fork (.fork (.fork (leaf 105565599039546) (.fork (leaf 12885549120) (leaf 13893107776))) (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 123159530176596))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 19 (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [24, 30, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 46] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 27 1 (by decide)),(m.bitC 27 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 41 0 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,151735020720140,46182978195469,151736094461966,151742536912911,327691245096976,433244361363473,327692318838802,433247582588947,332092513292309,340888606314518,340889143185431,464034445496344,393666775060505,464035519238170,94567933251611,376077273894940,499223113076765,499224186818590,57720213536,62015180833,62015639586,62013018147,195732667797541,160547220000806,230921334984743,230917037920296,459649822396457,477242008440874,512426380529707,477244156055597,512430675628078,477242006474799,512426378563632,398961164933269543421546546,58794086451,63089053748,55033827381,63089512502,63086891063,34536232497912903700537,178141553659962,239714206650427,169343313154108,204529832726589,459650896138302,486039175204927,521223547293760,486039173369921,25503961155,21206896709,490440443531334,477245765029959,490439906529352,472846644777033,490439904563274,543216462696523,490441517404236,486042933760077,486042931925070,490440980271183,490440978436176,481642737930321,34536448719079703908434,512434432610387,508035312357460,525628572143701,244120844341334,239722258862167,525630184984664,521231601340505,525629647851610,525629646016603,516831405510748,552017925083229,31947657310,33021399135,31410196576,31409672289,31408623714,33021464675,31947067492,31946543205,31945494630,33020809319,33020285032,33019236457,26577834090,26576785515,22281818220,66311589997,67385331822,65774129263,65773604976,65772556401,67385397362,66311000179,66310475892,66309427317,67384742006,67384217719,67383169144,60941766777,60940718202,56645750907,302267762492004626020765820,274910391472253,266113224183934,266113223659647,266113222611072,274909317206145,274909316681858,274909315633283,257312835670148,257312834621573,257308539654278,556419732115591,547622564827272,547622564302985,547622563254410,556418657849483,556418657325196,556418656276621,538822176313486,538822175264911,538817880297616,279308438048913,266113761120402,266113760596115,279307900653716,279307900129429,560817778692246,547623101239448,547623100190873,560817239724186,543220758712475,543216463745180,279309511921821,274910927491230,274910926442655,279308974526624,279308974002337,279308972953762,270508584964259,270504289996964,560818852565157,556420268658854,556420268134567,556420267085992,560818314645673,560818313597098,552017925607595,552013630640300,379611858025047785011482798,3723878398533908715133967536304,2416744297419774144177620947121,2416744296976998188237481873586,2525699939344351588941450088628,295005647204103767823323319,3367337155829698736959615799480,30506011840789485172599468301488313,311907879299243541086212283,23909610725211147210940,2416152766,4026765504,10469216449,36780085443,38390698181,40538181831,44833149129,3490025675,4026896589,7248122063,37853958353,38390829267,41612054741,45907022039,129756600832216,116561923903705,116561923379418,129757137703131,129756063437020,129756062912733,402469848453342,411265941475551,398071264547040,398071264022753,411266478346466,402469311058147,402469310533860,411265404080357,411265403556070,391706724319651455163306215,31289353326164871090408,33650536567599693697257,394124871286943072905269482,33945864629959086248171,191337842970860,200133935993069,186939257491694,472847183614191,481643276636400,468448598135025,481643813507314,472846644646131,481642737668340,226526510551285,235322603573494,222127925072119,508035851194616,516831944216825,503637265715450,516832481087739,508035312226556,516831405248765,2525699939344351588937154498814,101210296576,2525699946428766109927489310978,110874169603,2476177510334501902959153615108,257527913381994995692802310,2079954478262363281442927644935,302263925118842116449865993,111947714826,111947911435,102821105932,110876397837,20203726429766389912307142815322387,295012141304800008190693652,473913975381508598435877144,2476177510334555939557612818713,494455678061052546466844955,2297839181240535331792960917788,2416735834053376898483818205469,295012731600610359648588063,2139382855178826834701491671328,113021456673,116241895714,301056917940763964056211748,24989077512599129068293972283920677,85080409585215455019622469322819801388,461828554846805749273661742,295010370147117758516138288,85080409585223917500413821525277937969,20852832866560408377498278493196594,278084965896596592349352244,31288614639056880046390,102823137592,85080896402689045516132031130746425661,113023684928,2436495720376259463441191375170,297423793991242605182685507,28042366043830084112709,229723062631056051436032326,301057360662582140735721802,478750269027835068952154443,484784271504135513069195597,102285480271,3819501137640591697,3773396000105323967912179667284,295004909280271238586569047,301050571450086497807700312,308304126367774272855937369,2525627403204806843238224007514,113022505307,102285087068,27747218134252147839326,3783299521305122794240196153695,308303240906006947791933794,470287788290532664729211236,3367337156862788469287586763110,470277161668759962972721511,67797605706495997883648211980384342379,301055294375075096216506734,3119763660248158960297195802991,27009186215327559356784,105505788273,102823268722,461828407236833154376339828,3763492480381354750471275680119,10304702164991478401066422056653178,111948763515,94768894332,301056475002715806500065663,25475914766627096899847914416869760,3050424501049752422387882791297,37192671763905632932227,111950074244,102284038533,3773381483992414502928971338118,284130628156466261864092039,3525797111177821447951515521416,37634727005355653271945,114095001994,284125610047548079492993420,3723878399419406515654096589197,101211345294,308304126367774272855413135,2079960525695456527984223687056,302259054529800367040696723,2436495720376259463441191571860,2466273982050450724810612576661,36749283289814641971608,302259202175839138057359770,308303240906033336071000475,37634654943360616010141,295011697718145550341771678,3763492480381408740881655828895,691534197451538212190534726467527252087203,23204007592449161808782309384982949,308312391481982579375968678,301058836456188620449812904,70456386216624323759461067773664432556,111946928557,372358007887384040822149551,115170382256,2436495720376259463445487063473,297423351269384840449135027,461828554846790351815905717,3367340786149004507199608328630,30992789678531565930422283925426615,30992789678531565876414272769593784,30992789678531565930457468298039737,30830530399284500837729454481379770,479948568225676996370371004,301058541254246842370396607,479958604479581744309408193,70457359891139638563532955323616924100,115168022981,116242682311,3773381483992360453135567294920,28558900509164714169720504127623625,308312981777792938081489354,461828407164757958756635087,302259497341767518455140816,3783299521304960605267365433810,2416735828444972180940004954579,295005647204108173386584532,114097164757,115168154070,3119720129029576518541408604632,253228318989209752806616308309103350239,4129879201086446822857483096545,27585315141253940271372237661835747,276871759909884336914338277,30830530399284500837703066202313190,3723878398533908688737902825960,116242878953,29856974740725743914825768682164715,3060299007143878265344639767022,84566512112,28558900509164714133691705498046962,102283252211,3773352469772257303688145932788,2436495720376259463445486866933,115169989110,3773381488715303467134850044408,3773388737842498116878146015737,379621450313938518376616442,696981374102783336583550534367036677165563,5709671416650001142840271284790201343992959485,23041728506161468258095874416710142,30506011840789780536692826153062911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7285143764645250023590066927835265421610186766219789689610717682662281938522019047836189175203827046623482755482623463122741857920496128247342073903920262832141002349231156620867271696925701622032015077557709401208685244561800232676396458164936984981419898784165607581803486830227151996187753932544165566101610489314859398243925856889113805241508237096489115976474467098113407446057715255549996426705999223712438900602141315093155887291310633436681549456300720822047050471282608674691027474810280766648174666723694959129784428527030045129518848035227908209561350343158309500296796875618132999752537955056356821391597895765844649592338274042427991932464994744292425046509470462578970176909511272742081230638075146613853001769132290715847387359121139858335657293383767773826625289875673767564724259538320178647906044371751595664384271634338377451469247494472565523130380249700895705800911971184995619442091295235234534378761674090564340155448717730422410611119490047073728069127970352448453975857819367675086499686364428527551465910996264064584611209154467540777671055829023629988808355001361964849904307564140333967517456688501496087486499415284712372885280228863075700464911475748954505287693736286656504150097763027736223526537189415565882722749524412144401954082920782226889365459553230084403827802460074926754288917247834296903493569993014653945781770699296963636807326181660956358555029654447121332175889188607808116185194645300801397535101709602236874081654418714579613606784411539996758843196215617380927567055934852325592534162815524940079800553861555937673567795349896407431364305007858776972323795333048133840591324800993128924060249257136150413411307104399184478877736455945959300993458070795851730979250499648954878268181621854377716624217733462294554301777403504045086824668754360744021254133712511120156943323939337997935697300889060500112319419878125834450071365917676404567593079198437761657316474174041145775854504547430048694589573539041032451547587788345885456555402372912297947155564667663802504190681068700455334990503425269075736329768763800448961851806926712794693162487147075143406391766604407242310662479388661483801415947566774507564320953221540807363280794330783778131928301330967181035996410410474080062631553013755660151640332091117054098872241417104393997795109258488979845656469447070562736657496227695706457556824994989834120008026504135415436545085639545859231822660899522334500139367003441375026354496884265079788244779740705349271017342282217344582070940107941489188857125870211021098471757371327931249100677835902672723560094771319268929933158370521244285524766620001226601825102202553493232682089497827909510612788922154304707830200575440813651300095945562138860929592525605217764929606095236665123651724480929671824538833843271835738996720003182345437955957674704094034176075562398211439872395127298777524900678484507502947827216375301568169105948035183768578536227776926381721287844202281887017523826917324253716416418653544382912582031414927322519793715953642898413593357388428868516322887876729316676754862346517653638584147926113953155195641715795781353061107167067989377010499542601290651717651717053213612658712174149289079889262001538823139727249816815281155153590479099844690892595817128698366676672522461454290440790747398856457896782313722574808972518615464448933364235493350517808413177808101366471389044858950058607458835157159852556558995745044127727085032710965036945698001690521607671080167952316384203900127303786626037869288874848457070130391776261369789896986903237270625962275857399549316590005255994376541689160040562266364824128055273833186127822513814927886348370725835085127794511820466297918920001533725230503120643221829782576520127162780458775385198484440808087083878584362770165687581810516085400276952145478523544267615357718943599993102523847287950430013127173279173517133190182154938192546541744378180664810872061999132611073599776705020068240343820932741377083475331265650960386180721694995203192310179148663253707905405897218348573491459148164609465140522710785855696100499259264567657139692594799534433811992935765432956730539716807647819752886754967645527219244152986668258608692154933420176420150095282707591483582203839387748060147485061443652044434531985161128745487639534626421173670674202362003014532215518029340259436732757107980369922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [85080734083956028483959120700346536449,3367345621852282965716307153410,124241644672736649911964044204494490398138194072067,2337458098053444064108645585413,301050571432061101766021638,36749283285420354081291,3763492480381408725488492253708,31289353326164871647758,32027223089113253712399,3763492480381300654490599133712,162184964378319173067663356096038965777,3763492480381408776077034000914,36749337333016075899413,2476177510334501825987165655575,114094019097,113020539418,295005647186089369313841691,302259497341767517918794268,2476107384224474260752938897949,305885979634683029876970015,28558900526089675536221329599468064,2416716485041508486718147039777,249922448552422044946299815446302036517,1822468994867658184605565194790,305885979562621037255627305,116241764908,29856974740725743914863152077509165,30506011840787714231125196656087598,5397335743342004957008384139956039195459457584,36749283289818937463347,3819512132756869684,34831632655246777520694,1328621887211119427156409920999575716368954,111949287995,2466271563903663596975080739388,3733767407458171298338078069309,301057360662648111433388609,3723878399124258614864468775493,454574999821002989960434247,379620269776376397172642376,3783299521304906568672933286473,116241961546,114096771659,2436495720376259463439580762700,2436495720228595412469614744141,297423793991242611088888398,28337117550869238256208,285338963608197544326599250,23041728536384761322409794609123928,3793203041324257920268679123545,32321614270791040504411,696981373615698460698393135481845781008989,2436525943521749829172438078046,2436488466673677744489534001759,34240472037204135481955,102822351461,3793203037191682791817545257574,3773395996563116707419159269991,32026394321216353145449,459410703171527897864082027,3723878398533872701722326569580,232141208409159846461411949,2466254643221995685269370573422,2515764992124405384157941731952,2515784337298990773607721865841,2515784337298990690040006316658,2377133843235266664079709704819,278084522940520851268702836,2218658173032152683010557219445,2466258271770738362762127217270,2515764992124405432545580159607,2278072040624667082946726859384,2387030107042468368978693591675,2466254643222374073399976661629,3763492480381408751883483222655,32174472690159777059456,32173968282603196322433,27451601799733551108738,34535655966782998516355,34535439789602838221444,31583672463447323906693,29517529023204852634246,30107896891158669955719,36750039967126250623624,31436639013189729227401,308303831273912288226480780,340930363831959589640278669,319167042423459685991584398,355439244482730615270085263,423142632894712303955415696,308303831273901293110203027,324003336069786156507730580,295005647186089374683271829,297422908529495076428681878,308303240906033340366492311,279289906697023172663087768,297423793973223807016080026,1257898213499540007081870234267,3723878398533908730530352501404,30911660032861337989466484223644317,35049271596843900279592537636475550,84415795567524424396280674722102874783,696981374102595161235098419262847787504288,454574852247050402700890786,493256788495342665231176355,493257378863210619048628900,4090253029095270880087980479142,4090301392622498481251604566696,4209126711137056274081923863210,4209143638755366494641562391212,115168219821,4248735956100614165207198208687,113023029936,475112864947218479671546546,475123491568991181428036276,106579530421,489619974782594029768020663,109799379640,109798789817,109798920890,109800362683,282920816586847326348251836,282920816586847324200768189,282920816586847320442671806,282920816586847328495735487,282920816586847322590155456,282920816586847330643219137,2317687329479453352420422849218,34536232493511633539779,2317687329479453290847770776261,30255578934535570723526,34682797512225863111367,4863953572553265866,28337333750042583896781,28337333719256258319056,2416677798529620899475105157842,19797969280834683930549271726265044,285340734711818994744169188,308303093296032159240262376,2476148492572930182314990342907,2416735833167861145145346495239,2525695107773648276458404778760,2416739461273719756116578145042,162184964378319168934655794120283394838,1312287004127529658985087727291440072626968,34240472021809630515994,2317670402747001198388252250907,308312981777792936201655068,2525699944067294602927847084831,302267467019816075650634541,99064255278,664272391165903886098524722651838063973168,3723878398533872701730917552945,2416739461273719753907621892916,27156778182317086839606,154209028139565681923057529752102638394,156867889997223168684656616128699700041,2476164203885642158507327034186,2525624985795799388758018593613,162184639830051325739460439622682809170,308312391481982578569745327,6302364053537704282674564739256794558748630426430335226857,264782796933714012697236459,308303831273901288814613484,295012731564508993519981549,2436488466673677744489534297070,411048357058066173695497200,11107099725437737976175302757412215103877551092,10884054161827336728421981017031644008309462006,165508926764048726469087792658439476223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 661611320184008229298950490125615933565081914133053245210929886330202852875205084941645148681531241798543395698489180687964376749525492064037050619484941195292827531083143382403856064897090601395948127623185019386539781731574578118459697146728946322562526654211764337775041620471341071848774872587209309191343077652714101882470430072974927267641365113292309047929788065458263512990666017689982559907981470504766690690668709387437715526261481776830912653470508887515938197293347657286062606863949450135702064279935001093087714614345215349389127008501408907308841019645546711982992772519106419090252815364436737493539326972627679643790133062819641306404976608856941399982426223511923249123294199251706527610669028596264402704884950617202083698454302169883199563625269854693243340843561448061503426176480509469678786957684298960496280836907585527518236932528520360810977266537713733615896088995202936457343510796591487872958219111242031580409059531576060002388988015629675161805337057039044801829616825907099671607447827776229458857481943641553189928696145963776205026878494756420746519983466138073401666301050479764544574514775969023344367307561245585817914861961859373789189570752035744044159997275309411817093603053955479670186998048165218797184878944251804503362868216227954674153451443518380572300707116290759752517523014708631022510959056663306365748402651010617963824662951029844959988488441360194347750747965482866142359889934542283655484135307246285741603633343023488639361827479423954412730506038134381496918056924554689500344136452884925635969506670621126559017326950755936449310072401948491379024600439320170557286964848797268033283583286386424156572664080189591260459280832981028760402365976753848127445437602579195623596008863725481546482418905127998069525596302092652732048392792357997565418278964093482422378836655955459262874555882103899607443790299638872360400930837824778485914510229232773783166539137783722740789291098661038776382149940720354182191741240211647485946157250531854678521095198849145479278262680287080289934577460506018274333870067831118123854221392893891224736684909612714735157366565519485057591256546108539147021071344590485785573897507549091345033408776574700749370028520768335516538415490500600365630674117904829576921773033581509868973467349445954455745410041964112913208312463348098656463553325200407418416945771558852397817820432791781646445777638541244160160451439629089797100321968642751973739711076740483728570886837639903347622001867556416161707912368348174868216095717031676718161282927681319562277111138446231174325688789002449841172040353514644844017002751773330694127384653605422703569312839574000900260707230369671212764977220355324068850156809362822370953415629210952997101380455379231749782400671287376955251014080167398089942666910656980219029928855150500628611203213514290740978775636562150868733775751573746017550630226186005274030213761442367075051018759054132158211021256884212916739530017478584487094927889449527545425099937119647064748598573141614663034744326677963651877412011944434246690784645584851026182722757280253278948000793132046779526164130330973554679260686551847366170632023641946531469893404024951320073038438083679380735409205623883399360327772989171108722193866395564360413883539276600347836753820407411315887365719195944633637678728155164229339697184264548391841849548858376654709155080358343980611077921031331861123405499658694542143647582222571057636453062189610727571594103997983463361355154533165892036756803823070846462524586053827199942206959219814069349277089154588078048802542595385511009522741762577909360167620174)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [373576969906822835255120936,3367337156862788462685952021556,3723878398533656513547049145397,10304702164988673919436088834692151,2416745504574418062178744144952,28337567983399742739515,32173968282603196486723,3060299007143878265346250642501,3109858921414632362678089487432,2337514919485481402737951380553,3050424501049698372588841571404,22717170333585195676965467746669645,4040787420632753455921579234383,1125473186273193690495435806302118689965776031868654675,2297837972314715717163786212442,2218658173031756291474678879323,45677323562231731524274072920384882694458347557980,3723878398533818651938318455902,2238416850724183394544560215135,2436495720228595432264582239328,28337495925805704811618,10527198674531214492338279082615364064360010856,291386101481450518387627114,2297896001934901052658784932971,18661936420845493481562829450384492,29856974723800044570495395249558637,32911838036754411623534,25475914766627096899847911732515951,2337507670653596706381431477361,295010370201160965587342458,286549217611371284277499005,15578742729772703643040896451089537,34831632655242214118533,2436495720228595419067758449798,3377240671421038765167847543943,286547741313379242513241229,295010370201167567220511886,1372184672503469469728330842999769879418001,19554590224376052361844830953804946,3109856503562993133419739550867,28042438110221288936597,2476166622032429292946103637143,222465965398034580272551064,1361289658887129440048280389664088835232924,2218658172441460481117046969501,1285060426603059688532029074533869735122082,33101942368427631102561061720888483,23041728526713354765492759600600228,259947093583189105867265191,1328615239529489181629569740785372501120168,2436561009897618968197820126378,2832589366833873467463518590123,30992789678531565876414268742538412,3050424501049752422387882267822,301058541308287839143498935,301050571432054504695731386,2515764992124459475741108606139,34093618750726335108285,1901693530899485447494716495038,2436487257009826217531498337472,4143813095423579329,461828407020607583086941378,301057360770741099560047811,2218658173032098639815028774090,4050661917871631396599383659724,37634727000958949561550,3423140386208715984,32617194547928806298833,305892768649057679571948758,3763488853161210035830299432152,257529537037775644066321626,94767125730,20203587747835531791125457663956195,31288920883831541241061,93912096600168494583751700874001647835625695876326,493260478438632557954405608,67798741600669224645452894423341995243,34535439789602838320364,232139437269527187453940980,3773352469772257303688146195702,36749337333015270102263,696981374102783336583550101968689448752376,422248705955067,2416735833167915194939288622333,1355848464654430051048671358871071753245951,3050387024349290319090063152385,3367345621852282959114673984774,297428369414349415783273736,479958309151519384916858121,297423794045288006176937226,302264220284781517201020171,391706724553847431879595276,3377203194720630711663431947536,305893211515041631793321234,31584627239762734585107,34979170576848733148436,307100218206544116047680790,2466258269556732706572237542680,20203389670175691212593698755843356,20852822964247396924877779189241119,165508034338026164024539543124255446308,302267762492004611255801126,25533338594227804312875,295005647204103770776638765,36749301299813494134066,257528356446190115056555316,33797732162838648165689,3723878398533872664338930373947,3367337155682124784364033807677,10972968550604086192324041413686962135964947776,27585225986602111447124855753577794,478752777568851908727477572,33060384707474399073610,1260165177169609706096111527340017896493736958324053325,4090301392622498481252409873751,34156845574283226997105035301393757,10385831803404314033131170755810662,34156845574283226654767691946825072,460614315662265969858450803,20284826335851861729320266833139060,37634654943364911502709,307095494705136548119057782,305893211316826068484101496,32616690140372225561977,32616690140372225660282,5709682301696517132684382637595283649372755328,232141061844209301687637379,304682366567314857698268549,290177470341320526220236166,304685908918776304995669385,307104351286161486278301068,232140766624200333775738253,4594082886394811790,36750039923142027220370,1901671767873459075158502282643,37634745028553745962388,308303831273890294772241813,276876482798848542256010646,302264220284781502705276311,295004614078322860752016792,459410703171527889005483419,308312390563164690628416924,259946208121428378947196319,279289021235282238562309536,499298908349725261288805793,454574999820965605759784354,2268179400643084937144448980387,4209143639198070324804252407204,3050430545678742395942117086629,3723869935610413561351290262950,3367348035571725408464978875815,4129922732009214690340228732328,3783298311641415384663353431465,165508034338067274143738734399155344810,3723878398533908750318340183467,3763488853161210071018967537068,10304672454429650288379272804373933,23041778062452503310179474363815342,1263270388984785606976159265425265105311151,1399406600569481631549640049123359782344112,10385792185695245956060604315506098,85080734143368688774363780433075672499,85080734083947566003203784101304636852,85080734004719403193737504735049455029,85080734083962073113039159651401110966,11374686894397918454843882342817900757533070775,11107110617132178985172922802944878480742946232,77102688553871819059429653044181702077,249922448552422045979533735536020297150,696978714186309728532488657483610155029951,128617809089700860333219428829049656055407378109892,1017711554404873293105251045721857102048736365873599941,305890702577699229794440646,305892915610443749014705607,127621060551248802435290570665981121993,37045548195469024040395,696981374102595161235098419262841076454865,10884048715314325628384766451984207245547148757,305886274782577213576648151,2139417916241367092773257385433,2337514925536680037839022495196,284121477454383237738665438,2505874764828293120124231488992,430393531643407235837728226,305894243703966059134752227,305894244640800547561444837,19797890041790804217986280237176296,122303824079266041312295784276396479979,1339473700024912873737001977855053291754989,232139437828081297414198767,2436488466673623688094765651440,274453169950472785764128242,232136190786685404796589555,1822460533715320677875035837940,156867889997223168684656622728185386486,372367009952535204732900856,1328615239042711351141929650579851876242939,2525695107773648283055474546172,5575845150770037316134089783133542673118172670,5709671416650406999043752341493578993210398207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17857501307786431616641012810613733517211959875697323632930050458366276560155773926531287599170994721856583264238403611391906755307638189576961667571540051499716527156942229133086043779128583875735210085939407333064966602256991404549416495068360243206081276909303777205746411143381285689419063432289565268029635970387083053770850460603953106612239114633213342167186476322061458295976492893713834145500203327695634628700869172138343050477214237373235362464874544422248214148474724707664268126766209717766590741762796155455794799929962898994200969408269469407062655903046733139757632407727531785137154651294126134836069295236321053931115252710409547932272405810310332428170063420175069371274392307902651492701027900539664016240111220002368605895276190641373316891946631888434163679309475833363938763534766062986540065594566602128664687802341936920262767485974338957781524788296323249845346672832735758250848397895496162351531510393935091440292802815477013918762330415547461823037323377667093872980661592183310534447735192290494526467734906493031194460985202941839223178469927463200556564964175564906616435115941937098741589605909874230923873136644680405348290062340077926193411877826902843685675053126344494147605490275139357229578506777968152280131007237269098295937580763148810488776120772940915467781038072019484179998836894890443426283822405639119976539023950052980425888138894762244889333746476319065223514107818764636734470608798809390805242503429351228947367621226198649346293967627766380981047442622723515699171185458576382209834615169084286794539816790457844932274315169155589715379725364486841790997537262276120547464506776146430833767736862573011478129722213134440357749349863730467054035978895533890837815418194454879164831033165927633804392430863273413354560099651393668219533054731846196724470501394220352925945429502747748900847134464767016827359210955506600754633713383490310588245015810300289991027326526486084239408123761591583187822629986298841230467053063815428665565614715234115544446356004425292534147009272650892393049415093734745600694863875690059806347958082913592971601793872777865504650320946123693206909546305768321873259255000500529425343991381225465796490650486488580797865123591301965503047231869490358628178079851017541307657361961145853492584129054899266537133964516328636076606944677982417568618761022423834259032778923209057834559848108395425010425336156016807489565878412514186585990496413541573979709619306614453812958449868196418856632988520527701513581148981691397197733168578694975034716965797461981591285138530052478760842369260654432459532382942203591553704600040203865465007684848750224486678595356730749984165723206860862296306578306545719126061811575227817350914469341754794978848979921638609930611066836936011559087944023105854491509913068003549522988994604907492375196847220756211709766030589659009887919571899517617787838357756687165002373650494928142627625990123009692455432444367601101360973673825296424766425712580963021060566128045996508522656176255626589140179336213543582384226601940772897150635051030324550676487117602984669988045604168297660554937406139582000379871342774020405011088364607163625518210565650915668000660097141654705209565506481829574182283534374001416868471630635675986684169785581878118616421364540208485328092423779629737813435537325178002366178431856202856982613224012429946669978818400239079008560775446136589025125404469382344687871228978167181998375363707925711085997428796483108842703483474982949010771977587843713898751483254824539966218235328334071986646612277623389309106274260169397602267087987784179381108141510290295306749615552288633461391753246689476296414871849491125120048984445001948945137844945123982398023085748956792378233729674651682455077930407570393503210138284856238785186283407622)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1238086333625308026694462641671,3783299521305050719057461843465,37340209683300512241163,30911541116865416832086569659438604,23041778062448813961316353404704269,478745840980458690870121998,696981374102545613409348063619647491839504,276871169560024181851690513,10304424795087642664599623622661655,1377619888536661486943304438776711018976795,150218342226820857967099706199779579426,305885389230764286928852516,165508034357877941549763662685065451048,37634727007558166058537,37488251812312496772651,299841940706251253621757485,5709682301696517132684382194459074923416294959,307095495515865831752832562,308312981777786339131889203,165507790582669788243555286333932967479,165506898364632036568592535139112719932,297422760703314519340652094,2466199027616472814692344632895,165508845664166816709109368794273289806,1355847133479134731353691082056448218240592,85080896283817784868445319669868369490,3793203037191682791815397774931,279289021235262444668556885,276871759909884336914470486,301050276284162521898817111,1388511583788808407550309123528258266076762,85080734143383198392956350007671035483,85080733895780679736624040544194827868,11374741344232656110176523140591679838802155102,6032620893468080056648893757542394759811081316034114754146,2515764992124459427351591130723,11106936363313404809832642146229663786092992100,165508034338026164614925425475508508261,30830500685095895032000235791357543,3763488853161210035821708482152,276871169560024183193867881,162184639830051325739460424228714714730,3367314186239072009213235205741,302259202175839142352950894,1377607923699847395715645959524531767875185,301050571432061099081242226,285334240503053958723573363,85080409377227021309897257387905947258,29856974723799454220641849069540988,85080409446566170472139975737039689342,3723878398533872686337485444736,1328619227943643260345179929275338797880963,257527470516030837902382725,3109815400085126236027799639687,3050387024349236269293706843789,307607415238895809009711078248036778548780685040428241031672774142841267099279,285341177433676756256200336,165508034338052766886329406259382458002,3525789855851890215112350799509,3783299521305122741461758973592,11285511104951098538181693921800250080659150492,19148912316906225125729595191334560,3367340783345099401390096946849,139588571568818932842907852239720156177231732577954,1339494970269310793653317756845070382798501,27941626113551533498601157938686473315155651215448567678554361696296539831,1399409260323755400824976887669290593949370,10304583293725074879822016734467771,295010370147117773816501949,37339579100177643247294,4209143639198070324807473796799,9220067906450461886765838620179689699630909472691001104064,23204007592449162097017086804530881,3109849250008075445639591139010,28883349732136901950712539292800708,30505942506474107692912768907482821,156867889868458060900203347353665050310,3783299521305104727055732283080,463037331867347931431343817,1257864358263297914518566246090,3783299521305122770047987553997,84415146411566400552751388912343619283,1045415228786829455761797949068030960080596,3892315606715947087957032310485,3852701525458814919160260335318,3971543769230211425550576260823,4011157850487343594347348235992,4040868417629307667988055332569,3922026173857911161597739407066,3852701531657929866203388450523,3892315612915062035000160425692,4050771931744475763144120211165,3931929687973079256753804285662,70157654437044745314441456207798624113733402826464,33102794100192273748222809993123553,1260188561508044655911585185355918483312165798616962787,1045417887567339584087673761923824240170724,33183923709585428626567723789522661,1053660842088895054864968653201357962073222691227375334,1045417888541014099398050326985730058032871,3922026176366452178438856742632,8337350466872558716764393869352979835125390728085119309545,307607415238895809009711063282260012280334802634695554016934652866092027025130,149088332559911633486132620839815774515560327026411,84415795567524424396280674721834374892,2505891690380153602880512726775,29856974723800339718409384119146233,47376175265213785755133085410894419058748863110484236117553880107501950718,8564177683784798918624673400602329491743905536,20528215261982803525615111791056641,22717259500327315715018478680938244,156867889700095795934810904444203833093,5709682301696517112872505862614485828574516998,295005647258153567938287367,3367337155829698736953710188297,10527155099777028261910758743490699159828174609,92450505732608951964945295504110606528414581167896,2337458097758224101335254603548,1361276362956060558827304587644527376865056,1388518228468414222958128413145519151159077,308303093241988962637879078,2476177510334664025948669974311,1219699623861904806096685928336920454928171,6204290328156309448116222959220599228550020529017334011718,5709649621961220975755141135729154701633820491,416362875848757141495546728100886050186255174210494160774472144718,2337514919485463383940321646415,61151384419650298246720495578549458907,28383418787564530400494263287907780770615950147996996823717865296778663900,1388479678179248478311899987806571508799453,169491417949437595576466930908980156385,8578361955305428548630742833831748300706514101760011365564303240691720119623627034563257134127103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 93053725692692787418515379352378879609614109952017597533814973356916347414006614495251073073738757117457702291228094568980238052439104668762149470591169860805847159061649190099081246383826114699074582873002380460364966264580002877378413595979412086779030865835774935068259576396528644951835119586931744641938159069250129903776391037881690521131766532588499642840545843002553924810388606670573628845698494850111599455300823050515456398556793173442534002295184395456336833238511039733155967580068576565861968888148370819639678525505206469183129875163924297743343750809198261782812349961464540178493592729382027480890123647408572185426198843516692333436367312074954939635696520871223505663709994284438316327660550463056135630270941482389949541692228762803833822142348744522835084706124268255010150260164140137384372354272359791909468084999271712853307605408606413176507702561999994190535553548433803480062535328142530290642792139472184058073218117554127318154158971129495417528613275963437541713180895826683775950998272432499960145000624374843998005153240608188846339495902119779951744475446143216186895495205660289191290141859035905535016059562175934458678809838575408300792445440633933056692141666908484438872678552601862120496859855450015824970819031167867042739801409156703932736418047296952674261854778943651723145579142448432519564689661265189658235343285694623408658131954756799696367711273954819647430720746205679332853941327573117719142233510806272083119438822662137769300951300601313707530996848924593290954798817936745703958922691610755325572600776850630869034050841388129726778841499574883545548719906862931355422737747492117765896518491881916932592816378869587095039981743918046346648149830670079892574252689881525841327458997289488732998626461274901207677469070869064356864828562416866139196822522999517369021898729282313010366416839603295255037141990391511776585437558683331584955791105900485731510673922885167821768755693585005101900707182309879178354685857537875606245095664944133431180468710145972104665118858513287152894395861935954404011214704737566124078869520507214854706200893076093496922383486662179362559365278348330620180362431490689345680611843227417324978744223969554308040357457681126678136111790348540976392894879558805553383273714512676614392565372951145104042217279392931862216878480694538276352290208606211343480672601236431815782914509760225415045330305501233540691475897650632338184922409868641378917370850105064624710431084260646514964383001675361180055514993284497221483863612376867121900691959647823612509868709191836387904857842200150377499887484641547286873168672796870690655150918913109911836166890784397193244011891335662263990355473276544556333226160318333034030910103695926315383652211079091400859970236709054614575537248960280460096888895892724104305656409538726685655804395426803762709348722338420448522607009486998524832705211419314337365063279455959673876660675716842005731478567467452221376292689167790287584925314100917075230010565647629202724683116497617736375758090170281710600442512961907330976696620768991127864693445269774866265087653504581348357191095856127397727361206108828340250849213094105561002772971071451325293420508431381871926857302966921220618914120372152226594504103486289490705506816394443393574655182228734210601192948726358790046188725328040277595356397946005843953049944472)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3138913080782832178426913936626762196948918963252270077983,658851137381501042017714165458304762812464,2525695102903041231291102730393,15578643707869219522916650452949197,658851137381501039599714844176871540562139,763347065986662535961529003424447857990306788461680872,70157119153821113264723622521741071361749238880495,308312980876996044913449201,6302385011106120408922465884938359952226947261705065765107,631625222361400860412625312357990850500852,5174273821584839267129660755574919706605918453,1901697158710196192870086940918,271842703028949223178759743920574503161,6302379018583496550775780060064932511256736490538348222717,284125314881619704191883519,1377619889266828232674764574038812065274114,85080409585215458709097398054878615818,70156628493857308965744880475182223934428438272267,5082265909347024365172429729487232281520630113186123781334235967854872,5709682301696517112872505862614483629014391066,297423351251339651318585628,18600106526753745297284450065803069336270575904,10385851610443909113157687534590241,32765309057824266590499,70156806839923882990356285537266469581070283249956,11151418072988406517490085705297579690365557030,1383056430633773621340859053687014730766632,93912587298209361940287691794744048136858479106369,29858014611567669525966290554493328,92450862609888940672228776192995420291823713655188,2188887158566316363364541307290,85080896283817785163665322033730820527,1399409925262638335228344594871771388058033,1677039124111081440013584648771325381908916,204710523468543805176224326612691851701,51629088932213011089151413768055270932510957773600142710970845,1822460534305670535827316447710,51629088956159715952210370078282861608663285233628774432414175,6302379018583496550775780060064932511256826562530895632864,95651659489673249743364626754746563272146518528511510917595845155064723802459481220289018765414039738061888595962610349452083051617537792501,1860309399591873577323107133198122959936046179728722282847065366189384666447878655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26134423554231590857387729076913121733199255475567561297336629690619991366688580964555938736637415870617952552974938781721180424872375210778786943031128521895524216109666235840642212364458811300513235312674914738271342945625980158432396740624690988668754109793584181602532661227436755923449137558685277208140764107167852424217849555331633754196273072402300691135982765972222625075864253735333916469733633407811405374088411023185166325294072112253319129420512100764057340762851624640579275243955182002961090749083024925612987295362575502461796830609272814189154863383631454025358803626050482090795591877093983910208830929424435446068002956268289400640103869235014004145355970506986788125801560321558811301529231001709779784930772852644847776170604128611183626788172731679385841166997485383026917730999869553969272226773277154070339359115579370355865747059426166056006495213892383545862334875386916148181989371995129550899089176132863829728410392840378744812521897531249543271494454535019490214436484616328461081817356191047913338948649992041942664455769597241923577779903365289497790634301854432796117103684617614450751774945085447100425779421473537259638239938967617239534603864036557446583438643319550859879433278874884802516869798334206176921398500687267854295365499507586055711321107799877756056137005181667679231907142811481617927460443981705231856606397619030651846354413130349105949840771099144726223424791290018483173562620733461966573917494827108752341257220200699698670196097782408939979519148756078401230118978388626291987221376833316422606173070617918414987749408787025957330963115298536770402663413599713470313066000368532590526672257703053465935932288190122907977034425843975615284375272238598661691913701915262644837657174869898165485108355704077557275211286784578436940999228237059498676714203486695512684442999348939717852325945347038881613766915577646643150348427628118598396478996859195874119771038698551255812888414781913679152025448636020005450287509966399935223109812804066169048193681500718516178974399062658764032142941217102994309252184665414550612685539708296520581881703148527112433860246244821766200821856100867030294041954109051019697644782815740237313204816954742450446579813764855121417173756964660719450370311662548817233028863458240049808443523519677655370007512234383774113640354921490849472620805646807479453285279265801230532180441876932771507906456396870650788403477451157502932310543308871410075140272520281012013036763622419069421643489392874666567611932018343136553389675474084704183140575104201666021455109375087930241922973955883224144752207265740100978853702672344351361865278840614572932152363221994570569286813420303677453766819250278389811364661761763911922685205779480556703497290824564023340919803485619313281234647792928746520629538976345291272843077187542468595618822516197472128700284238094537306508191741503966409379733712841178012900508571183394912183186286532186152932658696485127556013049681643833213)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [46773717448173615800722068629143117241716956764769,664292329748109851069134687919590429301348,6106198621187155496208777486192530889408650326899844717271,2466271563903627561579649997577,85079760340128170626998182576533314319,46773717399172954964106929887760680449160205867881,2139382855178808820302982191991,769333376291930731295871589363395081940501985789647738,411052931922660649335397243,664292329748109851069134687923989281119100,46773449790221931640962289021813356734669176118148,1388514240703544823848241367960723944119183,942911172487300885259183064667457416178298559633234842,316485695122313869905317515654746332661265396467784172891256832641087430683121592322118608952984125539767121546746848,232516745622653070141716339164774126554117261187039713326194356899453418249204,1747973826760468811492139384499801925432819301019634314505373519239570310728400213999660702719]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9045838453580777997933679169697406165422503475857933619556770019165055087091717397422014294054134395685060859200795967731479201209583273614272546869907153404749584731512891538439719128349309108238626900080169147075406983878042526104858845042946923514646058976261237815561838120503613202438341892195449171773729368754804922675810099625832609399641503345675779218879779748503671585387830272280777763091237714994834784466699410011294953588291558814242490620716575944383154752528562192121091318768888729083027150670305614028010515405551920183962454296671995179324007876393467257888263471332046747645082393611420245307442309520896438333468698777718077911042622540545817840861290369649373239695091854692549408092329810598003497927245058728450830937749302095070817001534607241747658814136616444137742600286055524912561608303064839763212343547508365244888026263267123493457743067459536898849255028694217476852853267265535558399963028107460567506957752218944502240013564524716334409859655199893576974744701827794082548999817761135913950383518938050347142667879805698096765941649147026806613216049314318311063320713207258599059489264246559671981655423138458069498876711014965287796883634488835475421511204922700140212709116888078645624358853156772573792892684271499499361017358478821699855933268546445066705335476437169689952092163956792135986344369657629146380711172835531944697342431267241020532077655339235081750144135538422692797293852062499154128550255845854838570090097848188405110166849618822437752030128865116619654777907235711138648295351338231652054713237914037741394886084469723719660709411226172730007989862625670496573729313527064876806684860272453758927288189362170975919092879584328310539809448789061346667119854271878020482050762981074568010922912752283999595787913756489889756415731396360984130737218858540421016675670047971227855793567021366461365594848470799945003832377872229062427665131237934692949674578338068006328616274607790573070091740913176540605923849657286511126903723356878344775771952521810073191174275504055857080532857120099099229367253913682408129658090473782019638177672178254122043072575530937557694087066914041162087702953580613116449466114987748867911339598607337415743391738393766174427945399986300672030679452764422600271029550201835504172815743738427119498594828461017512158998060319603848605179880360645094373914587426556352370341108007598010376365909989355247396492112642413438857393536397668749741471942393346473593185472705333520546878839262001774545301704509634850192679508010095358629157980114490005721075864474783459320347942563715564474022874432919409847164092148064740952200345209467312792868212292141623097623764819985554031395125271409428804058687689952447098106769793989223264820997252982894123177644399232434354604823106002509290020230670741717320356375457825031336)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3367314185206000234111855008926,154206026224082752677552954075454643412,15578673418430163597202674905914737,162184315222353895374032518914072780159,18012919148377662056769283984924033,769333376827213971543027816057549681596385681935867267,2129479336930903436314551295365,20643184111424629289685269120551166474299463487093014087733520581502951571347208347022,769334107801040088979793149315323222464379124961942927,11463960660572204243558208597283106952545574288,24989008242365231923630818506448273,51629088920237832048271324658142502858208428853528487932108178,332936270951722272508570098217775762169532254329598849296197903757770708557213,4165627722663902597182493640637927279068316786412137265302348224470448,11107110617131935437775965331297372018917252529,61873417082989709104916313011313499653376683426586120864538050,11463938879175947502476524877179985629164871116,56248937741714152135208647961021112558368643595877614063590867,369130245065355545506425937806116397636244612291589170283353180819278008622560,11676250148437147361857636519570892661824425533969220457398988128882648735626141913827885491901853437570978034894971249497940041161448946,8578353798705813697556575540073590622282371636288308363927146124432925453362324516818298008542719]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 65045963591158863248402155455575754995921226888649481078465288631810514234065266901741274260412848018648385581849254549530212357077206515423189739591068518739718771578181541470057681950760416108506383060469261166567341602335802411175887003752606125718325006279483661525172427085999318479002290663970566755708833527821230236272322364717164746219364577908650646350176316458977115209315683691541690834966965769092772646566571573202119753166246431666001927625736974977027604479487287506269725175191105884432493205930232708040501128229397806823078708660284789522035509359519400546502627228769289659113423430997581582549590867112348706212198360479275715181347029624832827076612619107993943437508584120643308847929122138826315161630532839095186127872418967923354798496304152806282449639140949391347874440628760370701205290543987170693573890244509752983500389744001762838806089899183544165539829176069744329296744716793186666671810992514936215660678932646731934091057471674130585660326515358436631086065956378400949178177822316127554540401133789634030979809159893802285988354328676685137053593633996947260182423652370218125857946387882002801912778535095262875311928442985254356816429754333853856178249711435172514968635530951349019367572290206154033994287121816104411743035684553026754561771856899484742727721676016073425928606848009535353649325987663332573499616718639647587545850869611940789241758505032537464442437596311665016153124264585767134428318725385833527187303579995373822667310068014917224760134131831765503840024552700675584040941445082460979979627678855669082186144562263596039242546569772493950418593042319972845212648652852311417274976647454041077175733126970156124368545437313023715764912217805064409296038970555237743545049929933183208741052655831727353284069733833280186859085303203914592833482784896038234832095343168010151783478765464290423689163599927379614260442877792448944443247771173521138874256813081210344206049348764163115203637204158194956187908451505471867592025459832642340709234612734875374303526960264587161858071230147502205063647574622926742470054905121418796071827697352731967483904044706568532571203009361682504058307051815196762644030228659336529068986006192110488371703873778974384864667762518515092021161405042531365629087334883425277570981300805333937399491327498899641552759652116466419272717594878163159683583136392381974829321677945974636633276224500549448912359604452374075815199694912930867172084448847652755658101850926102434527418464537642424069730583681940536442267693610411735988476720392006402289752174059372236611551963477692888274659574968788216639314203783925811096410737873246227769602065854029078693836639115922637932550748805788967359077037898494324172300548819602947206548386057889612975134074121962114770693732186029913294053710799591917202921223492715698466045840322045655578085420144649262613516)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20203181662396659634396659433086671,307607415238895803786696540796118208073830897204123077579794092416649469828988,1822452069758609631604950998909,513810151120622790387408766,27156904261108635737984,29856974723800339790458168908750722,18243686611516318437253807616320365604525776771,769333376291930731295465842131281283187031972925841343,1851221156783989188807646457891859437592514,8564166801397063637015568182740064318328610756,85080734133488140559410610212701118414,10385831803401509659648809564413906,3763492480381300654490329718739,2337507670653596743769121791956,31436566948994058133463,28558900509164714169729298610036697,10142324030199653918863712181592033,20689959498930699710053617974124515,4708209471102193724609954226957140361238654165650350678004,2297839180797813474023931682805,26047017501462149734027109912660047616614727671783155367458812023738571043802469015551]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 277088755088811509918979088983608629794978053084554254468323726233322383008479201098805237103835125190188877460962379100945496858373745648139443020835222033584834107643376234501113351014993665398671407019387537755151487000725884722627596922775880136152115923654244836265115920302417852919677647645382683232007247634282496397051376993395267485500719927056747937007658373837079421995900098179936408994999205226513736448823446377366923442638820424806247457273380594552301636327439049185121508212205945850011891214829032681670892928900649241296234319374971982400562464836944904611408580525745591040550695784080494630048917879552028261699228173377380509102464827232914562220190507029086348414460799599726118559736613180404942458166363018379131813568403407434320786076586657112324925709377135728008796976125343058535142415332556801381376839441691869723827659286221731964665243098262257342268565104339633585208346568901736542698085298057642936263519577285028147842072641287573857565930231429910938633190826474990177517199623236232508879834758030103687984372780103341395589744686790590952164979149145062808074495028585037507642681751183111164949586243948064221795827986916653931945432926834558147184096681555883313957850242679190649086786113900767028995603460296158039472469717573370302503635046100002537173470525285087522040772737739046282224265106033966149437420185260658658130797968141128430268138426829227692510278260736241479283808297417978879391585275029803949397320025270397011346786558977536903664983812367309840545825033154943603977487948944210908642558585138362326088329428013264746616081723367525388661868827004715769330759331721699229125793755665512922170356632848566160829028607008261769786028860368172523323451671057232366909250561469913199944434434355488056383948401367835273485307718262231998080393699521600411745606460745390875260608426742731545100427377713143813547758278838478094638052025245818646294999333492553543083645594114220932372935588046124319290129962234063739709615172537635437248284300883057386949789417054781895991923305653249347141111490501771091605758438062490945617748695343558967995311726171217627699913045689825587570556134087478895781342205481817664667696214990946872235350009485930179836427183917099429015140938435504344618601238134069435839348789917208812284029013267541967286173371314228296942739080456647877072697250774063462526125799143204567559297873899498828249501065220327333518848720721493516657200594130960677509037507797398154027097670937794235603575365438700745113451059276449266956751614710816687269050685636830306827140922819442476636218922396254895345504127458260850563954330262599579199775108520386697263485238248491016358593989688782601011430747267010101034037324442111690173676421310623599936103385431032161884811666408625087972966889904220071333675052712800)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [17282514680680630446739420717522975,10170359510149038715322265375209370155999862832,308312833789489389597859889,1845485295641541804787738869528190969477471187400422413302407877332477388947923008,37635645818847963881599,46773628212513748399704158986458145880950144901292,34156538516786857834124728406253774,3763492480381408787072150282447,3931929687973529689284308771025,49820670490514476902762321203498994885804412669788167785586915,1399410589551543200930965559603967788327144,163510622254010374931683968393425199497,1339479017504862911887697150365171695231373,4169533181028651826599611376019,139584468580188770025276184602791540187253245256089,8564488063180522646210619222912511678871019932,68302419593763978290010234327114137611393940954057364430070176,36749301304219057398177,20203617472903584475651799695499684,31436548934595548848552,19960307762851802840660115499065770,745380460314522058372153079536384213735163449879568817,4107678717906166195,84777398954943825408946958145251611643999017378230,257528799204083280590971320,11151418072988325348231544622017760805120909761,257528356446190115055903170,1901685069452108117576234181059,769327164374579959639127683538153742429227943912710596,459410260377588336681722309,17282514685516333725197937416348102,769333375756609400691186921441531178762812039246029256,769333376514938183280772073546638465913515587985646025,769333375979720298516037118149781227369954911842116042,769333376247329240898404595848209846641735249913881035,6302292210865442960214705509568079317427463148602347397580,31731696813386354172365,37340155633507915407822,769333375756680179423506476641931560681157847034012111,37339507038185021809104,37339525052583531094481,34831578539479455080914,301049538270257989645083091,461828407164722774384026068,259946060457416992473522645,285340291827831633759871446,6302343096333325319594334336813821208432429264119679328727,154207811155368126830118547035684610520,162184477422205975481192584299027636697,1257864354426267012416873898458,169496042942969776017127668005491188187,3525799527848742913905338261980,1257893374253856096694876152285,2198842669479695075289219244510,165504464079310977698883593844226531807,10385831804610435641393031767040480,10385831759876785952599403114963425,10385831787685473950608843332297186,10385792168770284481455795869622755,10385831803404314033122381105373668,1355837828396178422857967470362763764703717,10385831774387289934847916773253606,85080734143377149040987331453011141095,18199259345691526726125044881401754537798803944,736403917659449070209781340338796135266901747587621353,620393787762087935201043542103521454606099839816690817199147000298,2466261898843615327814699459052,165506167989909960657036322374332457454,9817646992405739255553899744895472,27585344862694772468870785960681970,4583707678897616323630459902308471247567559150175874156180404971971060,295005499630151183516180981,8564313808032845013386874495321892194370888185,5738315887414045007618205832997224769076402834369204363770,310731423892980920827290108,2545513032424336043826134098431]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4456498112439922668606431544874311761045262784722072267435303199102971668250106572289738053885867991701224558030938884518588662570809357300211585918413233490563748056393653076525730923383590233196369828022605324867366158999081169912653531166630973608792242459472268875088374898718169428523259080338495001810366685115555744353863514049456207775319134916944722606547042391643089284932553186945260408736124383203967387459136977808864697319784532287199236195819294602424899663922356363176673253217126011586166747442038768333102636984880880150915630054865439049215545363830472993099888787795341775589744243637963244488707375373559048412331408989833404938958215119960123304463767741677428753543715397293554173125967948040181539074055942415012218351104125778702852539106129264913892724808228316065694286481735891552069067663576195815699604035702272405452596925367666180148437621550712585657831027467170192979263962439119795397403996678959261723246608597508140838913118657295300672041082350654941822523604779514508191872080792336821126159612952442086632000522258530515922584279102049801409282271605809813527149220866536771869228783364333451670375605938333090750800946497518897579814828069285441571763255702787318213297194852327793983188717936415356068706016520234567947457999599149420054170773547316197083502776520583871509015132826769533500919894656463166754494869497992960904101189977606302316685582306596783452727309293923059274326267854725405532688820932440637897505067819888384790292721211942474175586347036117374284194273744636910808215740076581716827034122904741473604723928670633962454646272770533974818335409443163630026254002710729299865944577421957874930910050732785473872920431592443548635343171739025539679723170549703199761177080932327090777499869640016097873971945508035879013510272221382191097214997031185622892499279456408857730169429807940653524802566639977982480499400546667104115156090566780796320535813829502818740043819918089559999239829404100061173409079934466719758830694832162053888982309873581705124551782359279315818056173307401299187289903642229717713745500992600141413297233114722737650080166533961419185570405539990144795012769526217237435243869751867301123038290754374835030702915402869555272573702227486149596383329278895954735419225233153568608162397279408032076684510236402449098529069720390372813788748258917453772818775422332427724884274074931295582157740784561611456239189136354918028180848601172620877656677737647164060428103503906926067871967309584899494576330973577162098066904068775215662694583776944418675328375501073564932887555063008001729370259285205716677717191506278579244219437629751110474216910817484361016055089540240880170335936543424054694493724996704349272120775820263720138079298357108200588231568995150337926980768219043957916647671832880293268064449061451311238606149631445844581642183245022025099294342424884318748116486304321463315634157646472974990622057046437318642870620583406251695596199950943281587449698864808315520169728345970635128622280660710342954321832522317938237258991281664397897643306489655984128217909383742493037501228943363785797195297076425038215947972142369324274199386873875798675846043093450752)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856974740725743986920746115441174,2436530783947971301677950771739,297428074212398826846364188,7700002963153427399637205855409535474381787177400918680095,2476177510334555939558418129562,19797979183146072394007623774643077,8564101457212512303560775245461622608483263419,696982703330828668123036808334367241249737,769322778442371266917111979769558611859589048264729564,29856974723800044570508589658514397,3109852884902137712962876285928,2505859053367718844397699212265,51628966284663177953067432624984617891041345552053883378770924,7872221336562512459022979739184198358952891743434058518116750826428170902263067392454016108344611361064690687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27084201691188750537486536688629445442103898344749973717132163062735464498742989771535786782838017778512748587197303778796079181729340054351356981394629776873955243500799791706043112462595512355038574019865861718626095860402078639636347477379467250177276063450308192036029888718683579907124333055073101359697552645490991363824418624994768265271695183085811982662471088117187761087059635627289163662376990917506319924188651396760748426394067790639504393990311021491963632712443143356268127856503100058343616254614483678327629078587787310359272218198534707081909097226226012820107836134312569068491618428063344673193122873506675120513036641545553525963288214207082052172085091271646985559828921191459373652500221189599959019309445719897309263932783575011909030903526630587657371573671894927611286501810194587743155172496881660852586997981152791902133864874630472586682981738515560300157854264421066827661365948253686316925048930722583223108954847706355697614525168927473414737566618717108069518903169418555863839681656426923522497677324485753063672077165774187596761934178558846185342565253924477613517838665774119656481666369585793910696992542923088571255987350887347042952520366881301116803844270100700186888058589977456153472137502906107298745060828132284399423724481945034602760233890870622964332478358501036480860067773482124482243918676238980165276731439062276302950239218269359031140812047248999983581615130009745921814984463079203926796612807205365978596267979314558660619602809825913207031655120230050737172658589647594639867746750491134592607810227942289261960233320110761155196347588039179119953889969810254122031417140116983379477781152068698072607940234227162627543326745535961739734724160935110430136611283814441063750409732164327634994998581606780176609685118029487591157988260105818635800818432492779612187864905024430653262892016158777347696017639888845464587249466050335671693264962284763820202823553614956395767539504166603188978206691899546354028265784975701260076967821610961307004176967113879565248613178279036647759953018306115899480546543213486630953360625921161058561501935115381913243297714275786485788886020917354775654403669590801568106939485804450507816433998670016835848899146912300193379294310818779924504745835100773673651706905390517639428250910927147984972717487798350948139290731992200927425445883688199452348540747396682330951016299596698399962919189422292381617197174759193515982426607572796395024821392520610705286736912075126791788027459523517172446803906935844455329715208653624775819225957078235707516555338119769003301309331992559913642491104586028292683363605928757637126896920183568176296029570237635870192560637000399786190786308241624027993401408464777959662070857984034916374293584578964568206456729432513990151447424348780053327958829906209421313651504510543254385593250455430209171165589252173243142010527265369949733710088464112958261259320344226175557738154528757554325312033002596141209294173384701675497)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3723878398533872721526152504579,295005056854223827994551558,3367348036162021218834153350407,20203617472903584691835576925562121,19797731541939723078021076520543498,51629113479081525159713036845642568750074040525055528107648272,256321348637542010306766098,3783299521305122776650426033428,299841939787431176589813013,297423793991242609478182168,166173459780906356629642006788687602970,3723878398533656460770491016479,31140950614475461436704,34535710009978527065377,20284846164661863190820631143327010,3464772801015015646883960658738029268406014592528047472766125742138662,2466271569954772120498770584872,3723878399419406447471489754409,3109856503562993133414639052075,257527913670269359289574716,92816461081100220736602829895634927973297193428286,696981373615817339209939120385329359103296,1267801728500530170732697527618,85080896155065975120181635654026569029,93912765622524450502445932436520701662608040568134,37634745028553745442119,127620817192044119705560427697861436744,11463802731668520931271384090975329918984824137,2525629821499131894841713501514,277154422952923298767151708064971564365,10385831774383895787981550281205071,19797533476369436059726740266034512,93912765660636075597591040344418657694966080251217,20689959498930699890232769186768210,286549217377184074394117459,276872350151616285113722196,232141652212138812049335637,232140471296223737095267670,232140471224095774313162071,19148496354543554003092665999435096,162184964348604982543017844058986259801,286543756636475724473443674,286543756852674894866294107,232139881000369397924504924,232138700336730668893873502,232139881108508565539530079,284125905177403645358384480,286550103253245176680162657,305886569966517757754615138,93912765595289233482810898658658146900993920378211,305886569966530951894148452,232141652031972836721960293,286543756852661700726760806,232141651923873251525535079,232141356848038860350170472,232141356775963674126198121,93912765655191557726856024929004663976057788867947,232138700336664698196206956,2466208699613433628452416005486,475136182460442759760323953,470300479181984243061499250,484807589017359793157973363,489643292295818309856798068,2505822780280269986890482328954,18580588900150483408262286074586491,2505822780427843926286019208572,2505822780870601839240346477949,20284311306857666481753824161047934,479971885738956260898907520,19797533475160657814053705651463553,17282514684307703107542651931862402,15577900838654786720336648629003653,493270070439323704448001414,479971886423562783526233479,478762960676014545556219272,127616029998616332367294552665055307145,18778272889674375294321554681001848232334665098,15577940457572337426774320805455243,15577940472081513693895267054527884,478762960982228530670445965,9244587835104583728328996034019015050939442744123271554449,127615056294389252417695153436982519186,15879176011871552341766974770895520158800487827,2416734624242149630103517406613,162184639830034396645680959728705971608,137389718092239825230416955739588482111775009023389,301049538270257990450390430,127614488228438632829233309186500208031,297422908529495077502526881,2317687327707719158852453016994,33797732176031713469862,20203181668442174266257310410483111,302267762221753456221332904,454573966659204268369421737,2258268626773776076794390750636,3763492480381408760679576806829,93911471977828523468945415927927180907042147575216,281713514368987754022610353,305892030635161947978442163,3783299521305122719464814519733,85080896194686101006411829217623582136,280504588423245939216590271,33945864616762796942786,270827720044578493034309059,232140471296223759107630532,36454369591613561251270,2109681968446854117084629050823,34536232493511633544650,232140471224124361615484365,305893211515041631793325519,93912765595297873464783500611832021646885742618067,301056475002731210129548757,1938474340558784110688535874320283033806296,696981374102783342633197795423546388784601,152214456147506048331223300772145931741,1901697160481371889523371288030,1355848463680844658961300106156012340258274,17708838953968984527710757901307392011696645603,2773112635984218767575747274213,11151712104870540692489205022251258199203128814,301056917940763960295826928,301056475002685020172199409,19797533475160657814014123232863730,301056917670499597967959540,32174923050122514114040,270832296386564773354939897,304685908342177009932183034,127614488327484718075958299018947339772,297423793991242603572078077,257529536695482281176868351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4336429352526080287212576552806655774238604751173705536446675982246254091181394296573981651329785965987140575794132738627674879007392515807111906239901408964441591008978652904627997040238724987015017675844350494859712915879235376688176235069597841663679242743658641634307679919584015823800129116982138858674730289108253773040387284411545418117726811239470909745048156728857464835718156831451750202716316343722540723004885523776210159394843816512307563066949623775795480089331729317387762327780822663940647672806585587911837732622726892085397145195014305543017647075099238743721567192157464621058907279972968592739811382173967272813067079727486686510106819053921597832227022236474339566008609183718179675097849555428911670836367326408958427756517736292690324856946778642792733163526467183866771913105788796421268832852868985245134788082190604787765391737765662964494982460806183626812240586690584300965124143199613004213818755893019914427627163637913869148825655480104567031560795920967333724462019235438596850038379946810601932611763257242064027217344509321389808850320883852096917380556599651498817176336607353479776180328871610353050958381734558119899059957326878573017885413215333506667245798544323529143762848639313080526903506256503087540251119428121319515208553669345419342303921432093399325914347203944098455964371600343496097196036893791811835768648085537511809467690769967987243876129379693623326974133404751341507913839921174762503580406038699712355655124967611027402935566348986016301594080650844255820724331035971009571158934696150041048750769118111137316930143482636204612402189619557212935777860318088412507766739458053714056881645978959184886616810963667945606063997213924886235287695605156804300631567658166986799384259626191759448939219942038636414458397320082407289398570237986986682075631183040975503793465228090348124100663697384296304776624319600640998711303006786600601013517108761374488032725591058608306488947742867711026204590512192115751394186038464818214113694373125004865238967630980088353478849363086246640578490039880229568959918557841502136304404779158988983124505482322779356965525490631364528234141195636955922099553164973015385424453971514688170817881440837632776241022105488573531915962579377881462454073147948529226065091913299495185434429870099965722443407056396670981305216015889091907894205507064993695307058536750089657036573975548444441526923292206577156684991017289603472950830832786960659597932732954526912049414933793204174704797492560080820136683588584455990529040748506528909931010766964098600393484483037373369140496894611777702509825196235424815384844267235626047215491920587568603793258578959709515572340587404872897954636229637976810308352181976297534140065428674347726887215399417908483924994023093233351724695680640242354029392481010302257970630021863842247077196978616386369343738995422499266036273877822825226611874415201532427931864648786966230997545145285594641617720483566010570598450545787018385981685290094056544792669909110151267785826217692489330523106027146425545473305048532966883168959637870520221857906352608303599257367576636874131186909541280396535709785499738582323191694186752581134270019407166932440829269501223017266788611274140359611271620095327748071401427220176987370396086970895011048556378572880386352782433479398018607848949080753151535053369257064379257926867070187785528571037403669380129609203145575173322660002211413947167636996135155887291240900521496926626470122098398317545887988099395375154742312)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10883961592393515176935653098496457722015262212,28337495925805704816147,631625222361430574600788342190643834660372,696981371668339543485387276937086462895641,249917580774117165003100735619352634906,275667556979220712499291679,19797533475160510240076926719239714,23042055352555132662802367977924131,83083646369913287366921568327295608359,1339495633017069500164731461465054791083564,51629088908263382330918655474319852656724582891972211604629039,2416734624242149627904492611121,85080734083962072817891212690069268018,2270613857345540795815612733941257085953599,2268172147087842946219788740177,304677643984516255467873875,1350381345688569809249090585069086472709718,257529537037775644066326103,93912587189319004525666611647649389621710618011477,1267801728500530117955602392918,85080734083962077393206224299293124441,20284846146524433545214508183234394,20284826335856732030056890752542555,150218342266450655259886865157568472924,127621141819554637985848484439170361182,165504464188266627740965285293586786151,17708838953968984527710759524620870498137188200,236630168525242201011784164345737684844,310731423892980938812467053,310731423965038532850394990,310731128745075759459641200,288961608167623002966468465,736403550187758795133728071025411068847463435308377970,169495961347861070788236532334697916275,310731128745075759459641204,1399409924938080157815483147394946203953013,422945697620614899097669965673582478907246153109264221922338449270,12489854733686632744863739597915809468383668089,305894244352561382026782586,154206026283515965592424922625614030723,166173459632335415518696378212869482373,10973213573183211160505449563749071470517561229,4799387233753317582904988334612264564833928386161147047506119425075090,939920938442209291912350044526231836372641509143619477,19959792755616648672322384505612182,499305107032317927720134554,33832327020620519869034866661992347,2505894113692605580498150893473,28383391816099331201498438717089974270654832813733496563088082956754790309,232140471170096582067496870,308312833285020256876308410,6302385009644306561158783456881050367225650900123136206825,51629137999004332427364600053060563719206399263495716661536748,11374735889080068963020746631996946453389912049,28383418782629021310070461523517174489700596530790091396367448099573901301,419653884963381589896920115480595427966066905242142009782725257209,81852655960782453298589176520140071074729567234047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12233992539860706104536931868742184614710736320781914113324742996178412071413014672054767866826423025189928148054332052569310983854554361643814268257250197642286522027600224935345483767576831430418585274571412136864812219250864166793914420752140774829879821128776812149124060401832091374926527300315504777736593069918499896360277415415140117843048865126904352377695741579233983769114258636905223791918245089157582808979915966391994541406282510114159412072061227339665006795629297295775295591023044672991078733599617558512339722391499527621620654966997711526303319750228319285520332117274038393566499040556572301752726393365518042943610008178445937699604204219307209914331948316711259634448024730786534541595400564182558527640267224539898616920000404393853587866695528427330943845397228390492904950080176804445417462757847505593262671064397105407748913445774157683643705793708528973203852982532003717401223776036967356991758365511356646207331911733722068846778029392992386014668267791145903353220157293079905601966078670782208747232742683005664869365518700200429092352801170139322158240667121058974882131616554972357988354636230401097585041956628788308578023192081935054457356933641181470425873339843999310667590254184659778136249869486076011172612534995954252234618927485031969203421700235269066353070047480099814605563910787658579482923666467509228418143413836420875607786333749202700764586007090410830931969150150571895939671189299592748813646563139048862923660075594128943755414860759303773692423423093954218361266811184141699949152453694276491307965169555798649935871596107738460555220692967610684658195085789487107010086922762360735710794154065225980987781042661509940880284686229348602479781690113925199262429080437928666388481796621750321180375114678826597420570624927771536646563541090768870933450352241642088522416148535977584749647022997541303633190764597508982276161643347633262844140537132720669905666896274248368053687488500920726370942536011879266258224442477672650362354508262804049321626853028941615912685157867001750411602319765561830314012738628883270174809714064631868680227565149533813510115032595054590148668323700105261092511060459146550481433862190385951742418127016340924382167677507486205485655408449477758389004894808274915432035617237334913341656193779488293392968908796470367850271165353090801357336692645953600566114308528949911777519801428104254734661158964547531970472888360189420914459781496896105493191665007519960525689372874703437839233604715642481735789863548936152746908229403884541895589076166430949451351661179356035689384195704682657929824807367891715483542738847251277129904036678642459233284019710880015787279506792038117627718814161341719549993361561575514432057762088206347921558189198426498764488769899854168319558870369110304667600274105643913711325016210257219329448467820187065798176546490248427883844000788491957578592083000855316156758137612998105656759770669643025009402955311979711435435790675348331281441560628722973421647513490878489976473978154396623955081944341400358629214983554858636245984909066)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302379014198634941197428556870877198581677766342096103533,93911471977831183060880721314571428606659414370414,93911471977828523468945431644552465161641134041199,163510622254010375817307827898324232307,51629088959147023336247705693861391379646816087435082185222269,1377626535569432921160978983993820818974852,15578703138663398518964477161908363,6302292200999905462145112799436120215274180856328081025181,93911471977828523468945424390997547460671946270912,1361283676712061783007394327969698007754950,618748283204748769496553477211855001192807437690936510396206557392,1938375978011664104218568106518141158893781,1901701996184650253465426471126,769322778442387607116864134028617448744044230991587544,20203181662396659562303855521048799,163512650514777780727418548307848341728,1328608592821474020621880139935701079697633,28885518618802798897955009057827042,3464769508801187890806452756301068484455194731556765434324366184589539,85080733846228018282989938826931906789,236630168445999530354504638092465023206,36454225456618975275239,37340732041460302489832,232141947287973219868354793,310726848091571756826896618,310731276336972361183013099,310730538016849450333939949,310731128312659809039591662,51628500406018754722854497004806094563989340883442507317160189,769322778442371264257600985935694108977284962818369790,769322778442371264257600847227172196207567160841513215,93911471977828523468945415921285596391784819042560,769322778442371264257600985935698684274255784448010497,769322778442371264257600985935698979494218557838764290,7700026920088667995656593065389089032609450590413337307395,93911471977828523468945415921285326151617920674053,93911471977828523468945415921285326151617920936198,769322778442371264257600847264649044261624247875250439,769322778442371264257600847264653029190733717857806600,93911471977828523468945415925270183183698629601545,769322778442387607116864133994762654971691428790315274,422939670205163315286600959565925970390919489727562653623166871820,9367382068550755073550474630928625429256669249606825978126,628634369274411299328208799143105067699410999786418625346945329423,28383000808003157023357620432738980770679013605188813607334169783963330832,51628377710591225010571405531424735522338863868623189078386961,51628377710591225010571405531424735522338863868629790174914834,51628377710591225010571405531424735547727044058399536422234387,422939670205163315286600921446324209196887452885276652876432582932,51628377710591225010571405532073931125876035876016585647761685,3464721778320697878827835016140799077012245851227742814727885323938070,516740059376569288461670894727210254977497896724611310369276274967,51628377710591225010571406197012447557485289219332119758547224,579269232554775118063559723666383416487374093557771860977390233881,28383000808003157023357624817868427969804005196014659899734767428092864794,422939670205163315286600959565925970509761733498959166610552563995,63078620529366368220418810391018380247820208631091295066958108,628634369274411299328208799143105067699404951320397817854833895709,470665931771575519281331757607627531400141919574705886470945155358,3464721778320697878827835060774954586482283549289131430516198476654879,28383000808003157023357620432738980754726249365291857722412632026850666784,51628377710591225010571406197012447557485289219307926476073250,4745373553088717767176681256275022253758642994033388711597818722036005,5149772758922525599057680430507604827637243183004348065736047138351398,1904773562521584115758762583323754081343306188734041601081801007617117250967742774,127612054081768068171110572416739453239,6302292200999905396798267276904107622026284195994389096773,10323464717799236672552021392432915219130821294913808410953,422939670205169306713143169426096139084927091559892421753292368291,769322778442371267581725947899462792307098035461990820,51629064364377793236139004672758014113781149165141110073108910,6302292200999905396798267276904107622026266181595879614895,51629064436225214128750494740943876812998245104871292046813619,6302376021043147768696203918309857901823147943239065971180,6302376021043147768698197922681670070999481219855250532845,51628868243871275345866352236979313149459866200857337729559031,15603912434869092633874188526570692423920999852173639070511362513333465970152947231231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 395186825918176484920246539143241516077817887599384101355486156338516260259722071345247825469966886358401076670506246879689841818423618287450042351351202872834906225315987017293443769124456008430535640525456186054925218887424382726621575596913416076587448467322560671404650743359826913152506984587808445722742834096658121521438638474266469052373368829611524259003423359545386864973212753640413934129132763111144997603904047034086486027855670250165030871205490448227301400653437904460552642081210614540196555388808107123166693190889462174431176685304750750999067146870190907188546903191918644851024554021675400982235332269721305219793758183614417926453369800863930039326047556525325472984837435075226607002835234159613909005246090625172920807653021832042435894659405958589709255380717733871348585821118380161684017557692815843807045185646521230812705306574250660454329851147743609038219781941406985387337547674709025848662767714122823049280613149828373083650201919024620200426566798830450622052888818083264942422419676406986196151721077160861818896997512270668984248348635314444973963776143697132579634663108852836585151920584891592095248173176097047637533957149589294855572583183506718735279994904001286116372416326101964976688400858141261629178021933823994233343132782516747215561656728071557804381949257436831646897454593126058962282515388951569919781726182543734188687011176152256868469987649420382369523854916265582246286014202658764582882510767109633415814001928128724614334357066705402791171806284998507606764728952346556371056812666727607728337621126444323157239949587464812575553922093394936654152022600227937411116097818780970000838122929124247087259097077486834211497517332820053436235246562782287982276284724454426593474735369760975271720124077911208094781266425965011156314519618466191711162824937151365515340771117037516994396830066130479800253601478014138238883760497716643483472070779841288965121310560148650331011182876469540840295350912942929416294692259472058064975930609054868734348440971196309307687080695114833366935990879655435283959313333036722236475395920544781077689952821667019553422572792926232609352883068074505709603468671392938517612492036516471025740651286392885077207299751186449751130827263395767651339650857761077034536129856076635398652481208486224529064230020310314408040107283611433419396431852763877658552554748306008869728235914031091381517927985166402166472211234800001035354059368816834014089687584719961319084697636574272032177703839228692902438063522234929161634292277709868846221016855697157747136163538480935937269711938565490804879293571599742741188327756878540484429377669030581705168408063445960836811615387295371327427619489344760883331085276517648325116664172413143362577354217240650580676982698861360966394636905103698924244144182868007488515171036865068402735799773065624050395025693851676434364039110933299576933534905958822337152770267702063817124757848263972041500430009164977058948168123275790999096048586492377219787019673474924668076116329343263152808737566212238732503029346960845184052154379401834330708191247492687277747155831488625911643935639136809823756173922069553620709977786758388776162433049309757646203526993192)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11463802731668521050125717120567982601047812994,6302292201000039277505339724644970039038083966182529870785,1047159841598660739768269145812036562854583325228868151746007598712358426180216168519383526367,51629088959147023336225917650977814282083576979249260642872298,127827432828729623450221419980578408524052914595264232319230156666316624151262138290809855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 101610552769916220282734218084397047607050431482675544867211014056612725144069022476490454373576438476006963140779263922585827739898136574423638902652048806970191124364930656541936156819477459904397169229497584242306748449002910019942182122865967480616582217658956585094767683608243459590619671881806672373386768171908538208950093485113006243530697237241682856651364993927177178468625617742701594707229507032676570291375424026116525935753246025676031396371074766648607652498828652074332206993152695777075158506593021354839749255248264179102793281141377431903369678428770203131291999685471622603850208714093132853884429481870351586992973139375197096640672724055845157401321542414102334401812757292544773801442285681708252396511087848083732942489649916271491871057335788528974108701553293035427092012123661593578380517916573650486764531125052978848709697780039065217781911518209840292843041702956946779094078486095968544506714491936472743332171732072845774739299055113668111595171878468344878596917102789935257811012284075017104254382067690792606468576913615698637618220697580185476248756795837190165606723617260143049526552224707428142550361117001295978912209141220971453725726119020515433875269419682697985966228417336478223915757962795802148463508928403086216909227407707633121314551539982455938679033602124493242658608233108344981443237267088945728870338505437501602846314768177951698562830056216570754761654354310142163750884343996441170779021383266303250913429533164541595949689214654109279721883396803502443557645455290059163212220322124232827782713960613748986671309763677991336960770965233072027875544928534468194020229398989321635663308803408401892178440875138243083495335227314597276724194882336987325536543274327877222088270208651346264622236258778811166719110267561013028451792170468809748889906850708871115859260837836224752656657402047629520070244936147894851189368736413101399485157861245671529121146219741466883769366141816278416897948078455557967431333001469071729769887782310067790784053090030865682227337782941884388416599816092463024252450877347980388613150955740649143201051100014786517335304606227957713338813707571613732079478580125690882221513481076263919699028730261104504605216699639567169916864985622393750216938227284226157977452122724111139677350407885540772678483513067052821676141328632989496856686482008391949157061694155621914826247930887608169567642728458810800374059469154145106703358378329315834042423389216504932367580040261592249947643258112138358320147749111341014231725034090041217249254268168680541282693260118770650397699600575934949309086887684992711248541976648792626934073345614274923676978834010354924427600021038126673093350085529131018936797890477550395986982817391485201326120275909219678100226431343560934814624303475939344753796008)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399389981893129996492645381708224507325729]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 290 s14 11264 (Replay.Compact.unpack 290 11264 85243777724063883363187833214889657071702735650352206997494738395251060995719834486246598466892852298029655743815059297473146930494314809965630096091025834598998593247592939683460371981224475939965211182364360849542975910250311132384663542714794335787240412390457626983318154209022756207793800300375401691950122297585222009076170097360891342245428288647005282212700285918864379519503002061823864339711628123907775717253747339496666389480332443432936713397966682212834610863645132037810495137094285960344102610270134477858158665927623940536410366664388070596474640754628515905855550973572505890607495019617190068895824577993807192197173216743554517535307618277681602439604586720430072476240066701747477651131953241497681654586915610229580460524533148084267395381643764724892603003963163019534770620188340192152797909713565835757477933054299537857456579669579028795001693105632002207548176047648591834383115626063920016259429066942631591699965833345050973188636595387209200684211146959562195671793251383911171550375014091320398554348117048040659863579724025297508820564019211335277998976317757639833337717967007511168582488919321169675511122476432950684587748426521347726943272160588611021213564860831335960714794638762594005787418632709265713696979628353110356053659249867741289877606861007085991118438881112320327378081618508489994227136154848781949234801903194636270367296287045790494232601908876038962904431196608178896003263151250637623742048679784781420808938110781393269191337821789623194899579336794061622512246974456928408872216666649535939027122476140351617031995901)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581972260136620834017742141611223113482423429596421554176 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11553
  rw [show get s15 11553 = 231584178501592337520581972260136620834017742141611223113482423429596421554176 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581972260136620834017742141611223113482423429596421554176 : Nat).testBit i → i=29 ∨ i=44 ∨ i=64 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581972260136620834017742141611223113482423429596421554176 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581972260136620834017742141611223113482423429596421554176 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581972260136620834017742141611223113482423429596421554176 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=64 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
