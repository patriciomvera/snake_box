import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217805837) (leaf 112709673787525)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417992841) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 47830433718291))) (.fork (.fork (leaf 47830836387863) (leaf 47830836371475)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171)))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48932092846101)))))) (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 84122774184073) (.fork (leaf 119307817394327) (leaf 119309428072601))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (leaf 50029859676187)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 51129237020685))) (.fork (.fork (leaf 51131384569877) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 88521357582479) (leaf 122606352326807)) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777241)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671490523280) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128104984289447))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59926403964941) (leaf 33538393350181)) (.fork (leaf 59926672416805) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812916909) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 105015240155303))) (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688745)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (leaf 132503030833321))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 8855301943827497320616)))))) (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 103915996995733)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 101716973625493)))) (.fork (.fork (leaf 134702859460773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 100617327796375))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279021593) (.fork (leaf 94300641436780481776877608) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (leaf 138001394393259) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 68723570745373) (leaf 106115557187765)) (.fork (leaf 139101174472891) (.fork (leaf 139100906021045) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076))) (.fork (.fork (leaf 1564735) (leaf 69823216607263)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691405471)))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551866527)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 9371810785588751483038) (leaf 141300197744829)) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 141300197728441)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 141300197695649) (leaf 7121298999747529801888))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))))) (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 114912724066449) (.fork (leaf 132505178546321) (leaf 8855446076609906966728)))))) (.fork (.fork (.fork (.fork (leaf 8855446076609906966672) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203))))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51133264076869)))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530437) (leaf 119311307530389))) (.fork (.fork (leaf 117112149942421) (leaf 121510599237829)) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 139103053766869)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 53332690051153) (.fork (leaf 53332689952801) (leaf 53332555735073)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 63229100089443) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307497681061) (leaf 125909316706469)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 65427989127239)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 135805726941383)))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712109)))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 62129856913457)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419363537) (leaf 141303419363505))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 141303419314385))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))) (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 70926621024313)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956299993))))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 136904835801273) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 140204713140467)))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 141304224768189)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358953199) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969585)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))))) (.fork (.fork (.fork (.fork (leaf 3178761) (leaf 3326217)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3358995) (.fork (leaf 3375385) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3391773) (leaf 3440925)))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3522847)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326245) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3162411))))) (.fork (.fork (.fork (leaf 3244331) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3522861) (leaf 3457327)) (.fork (leaf 3277113) (.fork (leaf 3350935) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3260741))) (.fork (.fork (leaf 3293509) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (leaf 3178833)) (.fork (leaf 3211601) (.fork (leaf 3293521) (leaf 3391829)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3359063)) (.fork (leaf 3490135) (leaf 3162463))) (.fork (.fork (leaf 3211615) (leaf 3277151)) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3408231)))))) (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12885426183)))) (.fork (.fork (leaf 12886007872) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 98965710602256))) (.fork (.fork (leaf 102264245534736) (leaf 105562780467216)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369580261406) (.fork (leaf 95668115193886) (leaf 98966650126366))))) (.fork (.fork (.fork (leaf 102265185058846) (leaf 105563719991326)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 102265856147496) (leaf 105564391079976))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 102266661453876))) (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 105565599039546)))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 27 3 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 3 (by decide))⟩⟩,⟨⟨(m.bitC 33 4 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 4 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),(m.bitC 46 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,151736094461966,81369497767951,151742536912912,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,59379265671197,332092513292318,340888606314527,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,94567933251622,94568470122535,367281180872744,376077273894953,499222576205866,376077810765867,393669996810284,499223113076781,393671070552110,499224186818607,19596021808,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,178140481753150,230919187501119,230917037920320,459649822396481,477242008440898,512426380529731,442056560644164,477244156055621,512428528144454,459649820430407,512430675628104,477242006474825,512426378563658,398961164933269543421546572,55572861005,58794086478,63089053775,55033827408,58794152017,63089119314,63089512531,63086891092,34536232497912903700566,178141555494999,204530908565592,459650896138329,486040249208922,521224621297755,459650894303324,486039175204957,521223547293790,450852653797471,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,32174977212080062009459,208931102888052,208930563919989,477245766996086,490440443531383,543217001664632,477245765030009,490439906529402,472846644777083,490439904563324,543216462696573,490441517404286,486042933760127,486042931925120,490440980271233,490440978436226,481642737930371,552013629591684,34536448719079703908485,244119770468486,261711956512903,244119231500424,525629111111817,543221297156234,512434432610443,525628574109836,508035312357517,543222907768974,525628572143759,543220758188176,244120305373329,525630184984722,521231601340563,552018464051348,521231599505557,525629647851670,552019000922263,525629646016664,516831405510809,552017925083290,31947657371,33021399196,31410196637,31409672350,33021464735,31947067552,31946543265,33020809378,33020285091,26577834148,26576785573,66311590054,67385331879,65774129320,65773605033,65772556458,67385397419,66311000236,66310475949,66309427374,67384742063,67384217776,67383169201,60941766834,60940718259,56645750964,302267762492004626020765877,274910391472310,266113224183991,266113223659704,274909317206201,274909316681914,257312835670203,547622564827324,547622564303037,547622563254462,556418657849535,556418657325248,556418656276673,538822176313538,538822175264963,538817880297668,279308438048965,266113761120454,266113760596167,279307900653768,560817778692297,547623101763786,547623101239499,547623100190924,560817239724239,543220758712528,543216463745233,279309511921874,274910928015571,274910927491284,560818852565205,556420268658902,556420268134615,556420267086040,560818315170009,560818314645722,560818313597147,552017925607644,552013630640349,30507002302834934255472677865918688,3723878398533908715133967536354,33649887875507965694180,275657520292919820109484261,33946116849130403926248,295012731564574974149791978,218841106616742743149580525,27451673835331179581680,295005647204103767823323379,30506011840789485172599468301488377,311907879299243541086212347,23909610725211147211004,2416152830,4026765568,6174249217,10469216514,36780085508,38390698246,40538181896,44833149194,3490025740,7248122126,11543089424,37853958418,38390829332,41612054806,45907022104,402469848453401,411265941475610,398071264547099,398071264022812,411266478346525,402469311058206,402469310533919,411265404080416,411265403556129,391704363136410020340699426,391706724319651455163306275,31289353326164871090468,394124871286943072905269542,33945864629959086248231,191337842970920,200133935993129,186939257491754,472847183614251,481643276636460,468448598135085,472846644646190,481642737668399,226526510551344,235322603573553,222127925072178,235323140444467,508035851194676,516831944216885,503637265715510,516831405248823,2525699939344351588937154498872,26714110299565811962171,37635807919851809476925,257527913381994995692802367,2079965361398734984301899256129,276870726549865660946780483,116241502532,110876397893,1399406601705811616492400286812954677154122,20203726429766389912307142815322448,295012141304800008190693713,114094936402,4209126706414113260082641113427,473913975381508598435877204,2476177510334555939557612818773,494455678061052546466845015,3644784427818549221701916823896,22068380863841420033864592079065433,295012731600610359648588123,2060145022143449308805405741404,2476177510334592010144664064349,116241895774,1911609144309427916660282003808,102822875489,244588337016604172855012456372895224162,301056917940763964056211812,2416744296976998214624686018918,3793203039553154290014651683175,291385511383846930658562409,295010370147117758516138347,2545511824531299817781335724397,278084965896596592349352303,19797493857452180194914308276294001,33650536567599694778738,31288614639056880046452,2387025268239992790898769662326,3268312835528038054057002471800,102286266746,113023684987,2436495720376259463441191375228,297423793991242605182685565,28042366043830084112767,229723062631056051436032384,301057360662582140735721860,478750269027835068952154501,102285480327,3819501137640591753,101211738507,295004909280271238586569103,301050571450086497807700368,308304126367774272855937425,2525627403204806843238224007570,2198811231504886504404969623955,113022505364,27747218134252147839382,3783299521305122794240196153751,470287788290532664729211291,105505984924,470277161668759962972721565,67797605706495997883648211980384342433,301058836672367999631790498,299846663739403247293075875,2416744297419774144189433156005,1881890119114936044387171766694,24015571433298488652639064568369575,233350725533615477018628521,696981374102704108421036125896660724355499,27009186215327559356844,105505788333,3723877189608053071708579172783,102823268784,3763492480381354750471275680181,10304702164991478401066422056653240,111948763577,301056475002715806500065724,10304702166201142054406405964435904,102286004674,3773395998924588214412358717891,37192671763905632932293,19797543375053751772243895710323145,111950074314,284130628156466261864092107,3525797111177821447951515521484,37634727005355653272013,301050276302176920407773648,114095002065,37339687195366940021203,295012731672674566863458772,3723878399419406515654096589269,308303240906033340366393815,1881880445346907620353327534552,101211345369,308304126367774272855413210,2079960525695456527984223687131,302259054529800367040696798,34536232493505190302176,297430878405763610013012449,2357267557714277038278685790692,2436495720376259463441191571941,2466273982050450724810612576742,36749283289814641971689,302259202175839138057359851,308303240906033336071000556,37634654943360616010222,1822452069906183584195434549743,114094805488,101209903601,302266581756288516842918386,3733781915305984538622387294707,691534197451538212190534726467527252087286,36602664210315653419512,101212262905,3654553756333927461526159757818,5397422868257550026249611619783533401472406014,29856974740725743986936139547644415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10335215726056611325423335185013477256258020728058417008082325859676193973870621156886888944080027291297922590247561908457180466319797566356355249212667987305228195418931025737733673463084472028142072526214685026148139068377074391712659061783679882982012990889546293879334379096143706408162162576655913686171035349589269321383394270443929858237061586249520175026948123047578740044148861224696634854615516594617546046385328967621445900972605711693682603729050575879142711050201233531218070625580058237350499272024274365218234460954066494886960418917910062181684540965345610628674273395833016362202553970758776491962021976734173389107893627449152033283482255257610285846394934101803970690535822071121702940968741896308637162370399485677793537612697946075955800085529478611722970617274711458273032673816004727448367598599269944652177067424776562860340062719183294002673208354230351724667311968068154165981035079477376857931037729096775965468445598279018636595977900965283741681047484616804869050990697633933694682997545637990304768506115580422435210931136884540689110238395535848058027398830255005563485128302125914094108729276330712262142570034317742080840128053279146417267399661599528592234836532791541949015622787099043714210894390770057270830885707338921844116949892535309924292429566544082138210448096298670367353711681277348128150393676370463939755600977851817080263830512535304468012530433680927423053340028351907702361209402709375762626434340733282866360607057663726419552806097676783154726057446516159786840259518169705879003173670427746566070599387206424546627484474930077637622673266631340186693446138414154021191168480255602956918547015095247643578088582015165031422218502485275878395080175416622904407659709963834973492491947162174195107849884794587955324895733737564889191566549433051966995270876803080638296547537845205649853438733999237207089732551567622633202898221348320014780545439565480423177910120541269858184860685590233392081023504061188063830292471536271416565683950120078933671278653841239255941250497917110207367218643669226989269744133173530208624630119160447013893078926185950825075481194726638228120858170172217750815584435432144025488860949530473566084217816800041418714141344773467345587645378894429988125989251799005637088348676697517997400068055017088553432928859355931191491701409392085432531176281089859297824936381495792745477718144961515264217464810295518109479923228967679725371416302662425598437580392377390146742274793432392086459514687218592682571776252039248732151006558602028535712800380277222581074104418611707815321015147075837201528852971349883977332357004070279996904146943940153008266765264380772106427623534377536976853287159922981267213499671311311989508377948589307570057607234304858614601778608406509975554400056885902380394297378871543027743825763235953958546442336305244281523153406148834716784037981220526685479281846295034390657427541312116932213869522913639925395681056361890859360815170272584295133913768847706842599493304875168826446487844467869713719054148680751768592419035387247196779030079420787046997820524912226423638198101585501839337857752567853763075375756689565352289764666710353723258637180428156870710825772944788345896583310878106228900992984022300822287306627196771479073702333639424725082466769676812331072809603325273198258301767095540322713914841975000669744339923622582075955720979730457754602352321425109634475678019246015068410983959387085783050491361120722552729141634304507237407491664684696896926731664981334964147892190082253234508378698829299628727091414283967423427154382727616337388161734015675422431892041743864728913069436606297290782691275369946444138333731388447635661405501513885726334568974364634165579956964571068016167574276862361754347190859673717002897318004270168418876364652656218515155662164576048632705106425960641655551831973091615358135361186968580417048483803620442334244424212376985374475246809637760479174212555878261543495115057323942653253801976389043799826348752244518659850745115476488609771649582135756132387886506931479439053269486369258349524270302488835286364572725689363717726229532289774051221658568348758897942261333073381374759993076058095362273247326283779223382473902362225591492223092601773196574920092656059124792025632139687257293851115006193317634145322062836892010726542711047156478328226058042608852234475732379779237946845083016888322)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696982703330798953933988280747377105998340,308312391481982579375968775,301058836456188620449813001,70456386216624323759461067773664432657,23041728506159402222755218484400658,111946928659,115170382356,2436495720376259463445487063573,297423351269384840449135127,461828554846790351815905817,3367340786149004507199608328730,24339961177118580614623374885818907,3783298311641415349487571767836,30992789678531565876414272769593885,30830520495764186554687255288386079,116242420256,3773371812585659403319759999522,2436528362258832773967503987236,479948568225676996370371110,301058541254246842370396713,297423793991242607867564590,479958604479581744309408304,400169500385016218778800689,70457359891139638563532955323616924212,115168023093,23204007592447390939370031166296631,2832560357779561272978568679994,28558900509164714169720504127623739,308312981777792938081489468,302259497341767518455140925,301058836672297609680687682,3733752895034952956850416652867,3783299521304960605267365433925,114097164871,4209150892753042071183292895816,31073919316944844212372974356173386,29856974740725743986936139279012428,115168154189,37635771961429442105935,2047375332365407694500056957029573159162449,253228318989209752806616308309103350359,4129908222390964493305439720025,2436488466673677722497690833498,2416716485631858346873209000539,1257898213499594034883698889312,195868859424670205243167329,227305210955793596409877161,3723877189608053071699988222667,27585315141253940271372237661835981,276871759909884336914338512,3723878398533908723922275439316,3723878398533908688737902826201,295006385145928715806053084,29856974740725743914825768682164961,296214868243694372581610210,28558900489821458297999871284515555,2416692306967892101700038824713,3763492480676610742045980365675,2466271564641623431916009689964,102282859446,102283252663,3773352469772257303686535320504,2436495720376259463445486867385,2416744296976998106867177788381,30506011840789780536692826153063390,11463802741637730770856864886577604783279870943,301050571432061101766022112,3763492480381408725488492254177,2466271570988042082564615312354,31289353326164871648227,32027223089113253712868,2069166696128345225447508863902661367043046,2292419178002394448254877134422637060821994,111947453419,113021064172,3763492480381408776077034001389,301050571450086497807176686,36749337333016075899889,257527470516024240295744498,4209121870120538982411681272819,2476177510334501825987165656052,305885979580639835958940661,305885979562621034839184374,114094019575,113020539896,110873252857,295005647186089369313842170,302259497341767517918794747,305885979634683029876970494,109799773183]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38646379864978069095697900351142886118108067141749393267975372652611095090881668422769340316237494699482927763664942009586507475449289858934802514983067439865388552803710027698891150358988013734606702202034275308784542044298519840350644397236922492956114261731102495339753832684103513016946389825559424471292346785906400089054357402286664210039043620494665107419416567168968686124670112107082704821968146380251127689356889506781859814755208517685092475298902905165328892192103237193346141620001169081676106848053317539733327268966478542586936657831052200984411310250787442864688469632356135460565634374789047978777132842001616756515786901912437338545216266651970013926830884315624263641481267860581093490050314007246327822712175791488241759416153080688400481596797479624488504346853612558255830226526280352679832390519179653553886538471942039635391068429582351141071078643342667948355616958642442519698837589638828053316780754380236497101030731447362726913792540819007941500328243395715751744294963142671913798959518480070099199735362100340058709480810727878942665703010202823784522562183779565144225212187815096479917588700265318899680573927776774782401154787464236877961217444141974347491297418124872713367265905261675856189232744719356865972382343315981095315177365986900572521016662841118409652586426412914206860930027740101775516221184401381907598033268690233017443091739770114264584028358438538788447123663705869103054296679571820110898771341316607280666311332097324326892232726769707735420143681865637026100822244465025670524155531236725103588514220914896432796572390518730377907319588326687514975129358778587408609625523539148346028846279798635590975335756596184029358089972695765985031994684926964011854002749646840820755778577378740996129132311789034599385909027117184547916710299892756822463811145109570491199765695446785090653227464166521463500138425392391967330782763256589827371763828840476636165367123729240828325197946378819832034899055994396940935546288006680846956654419686572532061188235427601278687919199319604596524236030139316974879465438841816216100529869622304573938460550653510262200792671689697802527983745834090183962603782862897056880880647067310854067252067471270024565737144264315934849964365069877050010077899935951216497747103493494080857382824059788749698726320865249031384112601663053689549207915115452798394219175320153587186235174897177125943014678567793594930246436180281998956152308229803959765348524178247776215832413938770772424199999726199941348931554502693442681657776952585960681634346878396478343475882694196133022790439187184879115400252956329014244131300251648401806363596145373612217488938927317348091976019777759983806779167752537663505139054495912999484887287705319149737980774329653431078981072773834934475043366374287773430961917847048777887429928128704055722477546968829893354305850324253674879506806384196932577442889025680221486256067644989826527619325325902184304743331685346047154768997502239257585927666281742074685562446094903599548640109447018629818067529028843874876321519922312114357408686443573062984060388253477602728617775764847928791248223833865168172878760775616682662579680302283336814350364592506501425573133423231502358)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011840789780320504639868670976,2416716485041508486718147040257,1822468994867658184605565195266,29856974723799011120428926998320132,37339633152170875229190,24015571418791378817272311907095560,29856974723800044570495402229896201,2436488466673677744486849549322,2466199027616526871086307972108,116241765389,29856974740725743914863152077509646,30506011840787714231125196656088079,295005647150034184015811600,36749283289818937463827,23041728506159402222755220095013908,85080896313544063617944993504364598293,305893801864919384413312023,3819512132756870168,34831632655246777521178,28383270486465297392460310039586423229029059014600664661685950899261707294,3773395996563080669823899800607,696981373615926283982748220930853237167136,111949288481,2466271563903663596975080739874,285340734711801393967174692,287123632921345234632269049637967238183,301057360662648111433389096,2436545287220325404174139561001,23204334447303388507430738125689898,84416120145519756447639098199015986220,30830530401702795198825277953578029,489630011036498777707058227,32470161148251430589493,1377629194593440915545604265296652741776438,454574999821002989960434744,29856974723800339718409370964759609,37192743583977506772029,3783299521304906568672933286974,696981374102783361978372380764608531010641,20852456466292380310581495604712530,116241962097,29938104371886057809117016161916044,696978714916565614411619260658350283691164,696978714916565614411619260651752140182685,696978714916565619247766071640161929794718,138859426403806446360785379593646256199461228418235,277154422952952319776017004200585204934,3733767409819642805337719968970,36749391385007697302740,51628745605302004663282371214202377033026755461631458530989567]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 149101377627622227220280509392634356364483451818875088684362131447976145538861293840486890217075318724833585076265902978715133715477012202502235132093328491176115971158865959910132232433745743809446485045959185212664546800618644890159595605744010001831899621269647715115213884366339765446635997822345872446227189026367336370830891708036582070369399822900624233258338709501099807258127482283962173839760281023177594473322778741929017542473407759596314699493350086526594148154117431887069660659747429487897222841682669906819404987168805836560551826990595455806332095408642367971520237678699226602967154770358865250563151951194907992540966790044261536816943349557868340709813617260260636980190378046561250575836790532910553712290169274537878009576299567432002760605385409757904609026757199352120163961109559703333735194461413373538777638673737240083470407198142404923339778162869460982800918393074528540688961107025686641224223320540341805900153990851226388641714091047800872613719323765958224298136769173701187682697824372387448379258604161460520826390761785013854315637672439643930754137351982546319039542739289299403348424292868761104223775753543272858410977631396246985587864344524421021992706118932728953461796424113878651664152069935665735635977404743960427769014639882674635847115426954867590130914663644758570167713068569320780326055331202693228985363075771777898294134047535028359927395325536398103528470633552476482383249738932050191445794103950003495365749887034674245806664844819217631699048382893603770963926607494623201708733155320938965573303382663646521683085533975307092381255053060234109317287070157835277453527823924661645313900540400413185413659120111927989262877578128435742526640382543516020066474913069555611002206365510728789488401563822850308448325615730563425892684351146268609146794856258280657675354769288099604784603004398070519744367617932828120266177711489767576804952343274334133099544747952702374734852297822668554067710746380336951169043833204752568526402673862137040954462866524589388983308775842376464248512304965794320031569492214294230878609861372929810600370715974100473631240914277408036451699782006950773372450366268051156325375206718561630491135545192158013249110211950088793789095480519809592197151599702221880701672931120402912796140167229933101951853906204935036039262534766267845496105077343997994216981943952171163624416200322395226143072908516705337823756088166525093480546850964731873642635603542863677503820703269128260962674935223799522153435383066285816955664886311301067879609007265961644826228622997041050091919013763855472608571293718865822118104488286961841775423223535520587606369560610538946015698984023420749919364300303079414553061376774598329663492535301299395935565860490603383883051030618831866934396810588842185820347568418122466221511076361517528503116200504734798859791541709823862616893553706143153663411578050017961781340582757690985191908265875841315615043501806231582525438690074281761311286)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2436495720376259463439580763648,19959772940113096557003625862895106,23909826915584906827268,297423793991242611088889349,28337117550869238257159,302267467254038449236809225,29856974733472189105270564448540170,33649779844097590302220,85080409535713575534448343484636206605,36601258895891119216143,20284846164662158320711406885869074,23909718829193849738772,11285538356791257764309948971861605870817875481,166172485690399667443894345174160053788,34684040540910610683422,33059484033738884519456,3773371812585659403318149387814,2476113429001218344082526770727,3654553752791684163433583875626,23041728536384761322409794609124907,16772098722737419833344466591986353492928370220,4540129834176255534,23909772878986988361263,32321614270791040505393,232139437269527187454072370,15416493386690639906371913330038326,2436488466673677744489534002743,37191554706249824998969,34240472037204135482939,102822352445,3793203037191682791817545258558,3773395996563116707419159270975,3763492480676610709047746139712,301058836672403184003356225,32026394321216353146435,37486702611429177890373,470287197922664710911759943,459410703171527897864083017,276872350151616307126081101,295012731564574974148908623,20365421132186129965482570888615504,22717170333583424789525594193958481,680637185043761743939122031412482794526290,304684728561435151883966035,33060384698677232178773,162181069680248259861680166990502434391,3773396000105323967916474635864,270826834600862953365214811,3773395998924588214418801170012,1911609144309572045044376442461,1911606726310358863196350617182,15659872394787220599591808007345762,2416724951802412891149093475939,304684728561435138729612900,51628990822562457322556139649931909747858950958144729876698725,28558900523671824005096054224492134,51629113452142761515822965254600507218509475143226795622307432,51629113452142761515790270897472016789510136517606509080647273,51629113452142761337384309309227031657224390336419617032803946,51629113449147779107083956504098130513780547358389697269110379,51628770170146625147979684234364048844523416760826328142222956,6302385008913332604366933752422259440690172008100193539693,6302310171625420832580859331624805864515485294102261438062,6302340103178730383810010948481112624679291314316614997615,6302292212328104383297913312947162616320352578657573574256,51628794672114519737969231717846470197519179854923608752035441,51628990831543750571743101586265945437094683053531248253113970,6302382007354300432556595328241309492963903757474696435315,6302340103178730383798710319897861401607806661610777253492,51628524925956544166549772985196935248706445439448197043754613,51628794672112692414738874759997496788474974916246229721454200,391706724409732243803739769,51628990822562457322719493130875292221929475016194659418281595,3763492480381408751883483223677,3644650234838908650420291540607,30108185147923100735104,32173968282603196323457,32174472685761461819010,27451601799733551109763,33945143970446965806724,34535439789602838222469,34535655962384952006278,29517817271173190391431,31583672463447323907720,29517817253581004347017,36750039967126250624650,31436639013189729228427,442485446296811935570007692,360275538129070279925765773,319167042135229309839873678,319167042423459685991585423,355439244482743809409619600,423142632894712303955416721,423138205676134613663028882,422944693235285405837633990981881994899283778957849608273999599252,285340291935918021595534997,233350725623694065024931478,253902021312832249476519575,406213243949297436000261784,301051014243997462827767449,297422908529495076428682906,308303240906033340366493339,279289906697023172663088796,297423793973223807016081054,1257898213499540007081870235295,1257898213499503969488221247136,3763491271455481050856539723425,3723878398533908730530352502434,30911660032861337989466484223645347,35049271596843900279592537636476580,84415795567524424396280674722102875813,454574852247050402700891815,10385831787687244639828752843970222,493256788495342665231177391,4120007120223468589941995542192,4090253029095270880087980480178,4090296556919147956344774661812,4209143638755366494641562392246,4248752881947676631531862562488,113023030969,104431195834,104432899771,475123491568991181428037309,106578548414,106579531455,484794307758040261008234177,108727408322,109798790851,109799708356,6302322144247012275077224984344123350308082264209919743685,6302322144247012275077224984264895187793817926616375793350,6302322144247012275077224984126245903393855335827673880263,6302322144247012275077225552261495772869137176932148745928,6302322144247012275077224983928116258857481557687679686345,6302322144247012275077224984205474065908119673421217830602,6302322144247012275077224984225281106536685757819603818187,6302322144247012275077226201298603089722590743244189898444,6302322144247012275077224983928116258857481557687679555277,6302322144247012275077224984146052944022421420226059867854,51629113434178348051395408240786602312446151349834788344075985,51628623005671524557432627070854632463163136409753983436461778,6302322144247012275079221016847941438812126803302672144083,6302322144247012275077226931465348821182726005345236195028,51629064394321040342951940773681713695511646984098480082818773,6302322144247012275083208700835296186430838224483513177814,30255578934535570724567,34682797512225863112408,769322778040908842712459335888600181593819639471576795,769322778040821729096326024196062404610160578467370718,769322778040908841382257784442709028509663111129503457,32470161148247404025571,422944693235306359752474593212277472399184589500969168567387723494,2505892906980683546669371758311,2505885652097600298778958632680,2416677798529620899475105158890,295012731564541987458782955,51628524925950331446415736306897281449225155665067591968134892,51628377683649538140393788261307315956241868271553418519025392,24795342688717003560694,20852704107499319129676703869441783,98525484803,6302310171625420832580860224268705872103210876163563886340,160190553972032906426717360315836929800,285340734711818994744170296,1904778990938429125706558603946701198240117251976578450755556782353773792588633915,51628377770454331763434768910826523855980362955860496708704061,308303093296032159240263489,15603897608054468227555133208293594318582932015116355758979301550874589476786856171401,2060145022143449308805405611922,2476148492572930182314990344103,2416735833167861145145346496443,232516414446687964351087908269433530760644386075858229066808647469754808702920,1047162827299052761110013911688454584517718260315622208518969830543784629463949250479392724968,2525695107773648276458404780009,15603949491958580872814839742059337777677318792551607480473643939631616080174608455659,1904778990938429137225693156034527381152785144823021454916252033884874787483719661,127827554252947891073482491366136034516052087011677509263083947106719930248414194584950769,1904778990717600204201030241950602756064125829168897367782799747431752218318903287,575684125701257991884513998623338892674751864058012266226747941516945225559380298025043271300239630178303]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 97554255205562224806086650424594875794167759075147837662366673890123015132685482180323429516374404792538154347689144536189875926112912432108093397792554705611274703790248595902711167864268801347858853211507820071245186565732173995094779943552638857914805815159324849236157143562232562023913810476875020215032024033915297093375909884032311256317112038324054030533831073905403379548401063442294242711152256216495302177776685809842029491944592701037492545828757071898656130194279094187282316090028857275361400592070234080242607819334926035101369382716507291408517034456919048087975370006251280844630044463773260131544409561314768791735581402273491048419536403797908487136749295232560088914212704932025287145490954343051701212385314577034018497457315451321027269065740349944510912988490820561960194752678150781880553815025066482075986682007530184999517494350174554868011335405301672256603148756824070143592579245873554539855312485124737627747541619039157450053899930447818975577005588574992257223717330378434384799279163669432629604120317177269100168614137258070358809194046075794157475955185020263206141345929133983614480494030071433784947191955574944703463348630317632364395798940545524965396071429113519715471155290709143697849596750903008439042063910663600997721662571878594380411194124399765210446497344525802316475635858511188886293378440234167073188435903007366448820928229480975343611430461916422636860496520243828843348792651816214737421303747882067848763008449286442044010127018136013499293048733557162894551330736903675385568610074428170367737467426670404317645881833314811655750126066972276758728096936853173970644478376966697121107120478037732822242317115966225998214698645601420698615700946698778674026749881448008641509814570832478923193953308420167361428750734983365809290844588774216640864171186643802792464177492916694595030323061469347418578931776352307615527062036356736202650626910125108470353915638907062791987824309026388636312798067446068128690604131754427493162534662161512041953885365127340287597125245436977819598446088404779031586179870567591879037472654010350212561979405933061920083762664170475548139862998218804866753962927037617403603505355660429937183834948446371653218805685003411469016576947384043971056165407924250651875353837775885511855348031850716110621673349663938947954385270715013622790002466992281553403011329125414261618389946293164911608658729656241933108998301229312747669461235278087473522600517987716546498480082051086532494765122377208004071431753302868508853880467689101534710791962256542566550485816384399188835892232446004193680918908763222570722791393904616886481759402145851054968186612163583925074272012502193076572468992177357469609247441407498235052736353676736154996469494382022726142951803813709201794030645446435315262505334335766080951523480879809786361075010135710801336605719423000509323618990453125618332383081068563799432426955923716026428862524466349066860991629912305393904915460458765025192884892983415564760545728665070837084807212965178118545687641531893830191821998891553192219859356223773439843688778430846727303262445822554290788968207027674812409388480816602964858719445074886760679917838572095358137078870907347352764747722205477078225852725900601713825359691953131905572165536568948407518694848942416642835386329535156140284343770981927779543673471879349597532347593957811618075405020920925063661260108511053806406907876927059537667083841592020769377191343418467123733867756752275738721943132665655283174010426651988026492309721997908882605390998174714232660678618592732650369189450)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37487134910811498944560,3733781919733761615448401385521,1312287004127529658985087727291440072628275,34240472021809630517301,51628623005666408543476634155415698099474748285907477191366710,20447046011897116604632826269276218,308312981777792936201656379,28383135660396857166498341668813859406126153329415776169820186553098967139,3763566225299181169420174006373,504140958497269177328212074,2525699944067294602927847086214,37192960029468036307082,167502525477800362327216208234809530526,3464738239794979691823871121958313480613984859215122630543001282058400,460619628919076135833966755,302259940045597691345868980,20852614922617408839291871359670453,302267467019820483630143675,302267467019816075650635968,1377629194593401295419422526826369738512580,696973397598874853089400212353379520747718,696973397598874853089400212283006481111239,3723878398533872701730917554462,2416739461273719753907621894454,27156778182317086841174,20852813059522141571217234651486551,268409573888093161519683929,229723062631075843718978001,1881891329073773311748234582482,2545499727155761662119159405012,28383324403065613710242038478329666114343113639174439783988691567257754076,154209028139565681923057529752102640094,80271874527,3464738239794538228335605744591262743905665879716942989050710355515872,6302385010374834263475908153556102414748146861190098622946,2476109802223759500195002423779,308312391481982578569746919,2436525944407211570107343935976,264782796933714012697237994,308303831273901288814615019,20852704107498876407818934840203756,34978161647371867462125,2416739461273719729718365952494,15603949495576200224468609728812598996321470836622839239546918436876144466915687832054,28383351377824835179982517835996580538743673517423654527805551218405579256,2436488466673677744489534298617,1904772657233211453557168367366900339489524281714457727161002317182967492887091711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 104103152415286789165815654139951221906777843835371713907538006617186155455369494755967355826044866761554181115464967281355842019141125443700251357803608206872660362585029488049061822949182138378740360669777102614298039086092687192215161667743698090631158795477826190802109093429975901812376239473822748522081521611934063540865987734442686870513188435886285016396918630410101118231779445561147727924275794929718642101327120498282445183036053540301458030032187120165092286284456287618722619758403200788930641992911617313776619586366607154580418308369604017265952283293497224128594577286869381603888015619820962359593566543178277165825538999980544229925583607773482058052885316568597290699120381511319808110752283504144283609353508708199733640127153587661717501756263157988411720065119547245598360216467025484676723238586281320345052943882426036772496195496428906544288259208726975674989197724238678471523112964781985334442652604609818022947420218642421466958285857310020515707969215423298945762438485244285793837376390424877680469573625220557653975433024476893937951759940028881620586945600941335100778115100603883012164724199873304159853883101459238424098951197369576702845268027353320325340744694973446511340995262768092985662558302596895948838357787943178935922827110434505589915426046282915833810531579086242800096884417588702417756075115667296320774927074533841045912373956453383858763938780217281482151590969265575576288227130201551862594678654566625718847768500801301888355122680879339382523896505096542645488562281984168333611608949362552864955851338293346740447146145450343803349275398560862368778957547408144674471670649679608218362196427221370268045355239850951262366995633010889519925772596444312636953074082354554762567829611353428220352687225502020880589239361388168925841612214637829454428331951893353381512681319031824004970728928168792543597276545064048843816442010681278474200833292147682117608763688015112700576884330116709968590557541549700953194102193596108301108070013926227816094668026476004414213600891807153724966414472789159330305547910262328942011121251377821231837488062450603252664304550278500106859721251792343677757662953438970899684202020301301911076141302394886213017450914545473088932694986555670902696526412844807805233057868590020451116912297360984462332812921006255199101165182640983715739632606710011107678337683553894688206184117463768611709599814059523459493087878081237348717012748365976287778933720483177740665482038461136208036825596793670278702308368781007773029708433680466707217684284632207955531828915787044000464557197154792715463146235204640309167360923434045598223164695848338142708361150095692864114103212023671056196545343749833178316311640590519728061302408163138982581216124454671809736264422451111832879064914444411192274491078652797960043256806650847465406858300256585260734886254085658186139882891026861583437433079122385226778156423991810718506560407042525460378528167298236504923960094552147994311326333809808098594263769633447549844476765403864039255023833772135879761161134673132230384378500518533365788228731568)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [411048357058066173695498782,232516304018739833683788951697654759498579072420109246276671425297911831763494,166173297343346817027320409715485776434,3486308759976618446889656785620,257527913490109977001728726,297428516934256593191148248,304675870953345364148525798,101209119463,75729799970727545523862041316817633639645209935001110085573370,2047364697973484414159784232609026472024828,3723869935315049452601081600765,28883389355890008650011861386042111,10170294133399294109311005329425288599973436161,102285613826,3723878398533656513547049147139,31583672470044662274820,24015571418791378763220315990956806,13381498030712307042785047651804324161397889802,24339961177118137820708011818654476,10304702164988673919436088834693902,304682365432396758633716495,29856974723800044570495395517995794,244588337076039802588686110220977740563,279289906678997778231401237,299846662153940440689711894,6302292212328238187769104496686011830629988468826609457943,6302292199173028410039623682015036349016969555087652199197,769322778040941523776577592783985873932643031040564000,36601637270827585772322,32173968282603196488484,36306615475246240865062,84415795567524424396280668124764609320,84415795537818699746357208496049625900,305890702469599640033041197,307100218566825491315858223,357857391305911442713320241,10223433859156517706547049635322675,3733781917667456045622029196084,51628598500710840167950248185653435399287681220617190828317494,2436553755900015493231129434935,85080896432399607344587011642351164217,6302292212328104214501243807905578859290471101673061129018,3464744821812424234160447862305990721360796240048997097159589884762940,696982703249649489134464017534816590240573,37045314008291889781567,28337495925805704813377,51628794684087141151005772478970695555555349026667097955932996,295012731672674566862412613,29856974723800044570495395249560390,32911838036754411625287,295010370201160965587344200,275662538654002191240338250,422944291231055125896330594485788641766609511923875580839661050700,1361255759516408360197053730528824851635022,3464721783543761483077652841944584169340573095748989505621510031579983,422939670082563669459835942505809789806432280951494971895894154066,27452052210267646139220,36455018197933184129878,285340734711792596531977047,28383162633512784452453941294084245091463648030079398861120115567301139288,769331183504126175763739073262883545165248380917422938,34831632655242214120284,2436495720228595419067758451549,51628524925956544211227504577269803759201782143292316935166817,3464757987657644503542134572679175168987641715559034936712160013622117,422940876193427019384429278369239282374042064266473384248936930150,20447154954256206821151155791469417,914746799889189085788320324952080806714218,696981374102832883207163850541287111138157,28383162628575064547000387921420075833724057187780676420878674992441498480,303468423089315756156590961,28042438110221288938355,28383270488108793130088656006772130692860334187022682418903652493081615220,168822178809387606603971444087015480182,85080734004727865674330674356862458745,28383162633512784452453941295422393254533726228952739976255254313623788410,295009779833293012843764603,3763492480381156550297638574972,37192905966481298561918,14118221077468883868728607644392320,2416720116099134423836301368194,259947093583189105867266948,28383351356429258148262634736500308704458681660870766318012912841608043397,362693684952231313743911815,1034583358044311649148153289762184828099471,275668145689535280325761936,30992789678531565876414268742540177,29856974740725743986936139279145874,2357324384901914691888170343316,123626479682905264308842688850356738966,2693894148418124077380078541721,28383108700452198712996662964449878884178188924531976315744732888423111580,2287990063768852693607158782878,34481304692310739782954165007096736,29856964820279730287453196325002146,301058541308287839143500708,28883300220580402643788181124979621,229723062631075845329591207,36602375944750834129833,34093618750726335110059,305895130084535885419649965,6302292197711392870220920973594314145933952965830163471278,2436487257009826217531498339248,3892234614885201898028365323186,102820191155,3793161928547610526922280999860,4143813095423581109,20284687688992545070144558971296694,461828407020607583086943159,273244834714925284021345208,301057360770741099560049593,1904778990938456110338204570543764672783122658745760193927328774162680736446847932,168167626213903181131345639724951935935,80427868191265314913304215336900893636,3423140386208717766,304682365954746121257393096,51629088914249694331027152342971300270377485993553227255028682,3763488853161210035830299433932,257529537037775644066323406,85080571794990405781694210867874372563,422945496459093280824809423115963584838786968337863210816007740373,10323273131373531958878941419881065943535282471914682129372,15416493386690639870343116580035552,1911609144161998110052523809769,17525824341162468728607610947967980,261155133526676654541413358,222466703393909317098970096,422944692891991436347942631994170565177716183631704201743175687153,2386999880797222384549306309619,233349840089919731243097076,20365421138231644363140675460996086,298631686324746573507533815,51629113452142761515790270896904109320607889745735986044640248,422942483254100853198043754569884544292190159668236163683028212729,28383081740504527226079200581926149544451463772179436498945236870991092733,34241282748907394604031]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20950412067995418388665746658345173149782773279812461254301390053094352108030473546463730749885133025396676394537479583049750505415099994760917281197439606082389173038691804158291182281884534023171508398235761858630638894833569257062353322835001757578002083508475898390181493489150943122717965806284083462375582695860472422657742501184724413850894090993350127372116352042006382523518490864052197009561130353986648349730918985892739858719090076666468821328701397888917427132772788120589395127768069231138114447792803248151307363511284978856990546863684785030247870321864980994233173251510186356868773514130482939989562759917272800587453470176778673788058620627576050627779427641846050038584007280660931339912059288788261233193984167797470819244604493128706894375020620788202741125033014156808093415770305000918188029097356948872283882669051808764512884942897580968283411290969846370390193305789663378145219388984292455735909105308274560756709688516627442735049965531321104561447551047052249008883635845970125888075994120146900901778344210150933981389809131327843199984005792402352646518127777414236440604141607991176414934918361989274318861366838881941591672849258343404774712208772319602343412620765147388683209412412511065609411855072715671148955508002974495299302412319535168657069685526264657897617157026069428673840991094961032022991668520538147029221911510380683166496001666859679411530950378261236199295498886861332681998054639308983659057779028759013822456986624625339331351706438726844502447453666787258247909110473155127357679051340817449990385106355834242834010128605992794511745476694832212421602900011737664143813984613585980454710659340667921245878886966741364158473749706729437067817184333945026357960113874324736391317364014263838978725101863215597078763339492721056921166136482072511505405014602188050118809914401515840976507501009502654624640185759264350200923739442797208404728893477557384552319903347727978750503030688421510159743332936778633043056202740659356012608944474191795185176389500563993011989777953676713922029243642898793380674777686192678147001051653508008963882824288925450283944157327296024862120876608889995484613098518001072063772091090390922841981864146969399456267006062945512072248111819773546633350387085166120091855099594473478012396360454911233007172593612730565746981053749784262136956322761095292283575234791971376745725339859833702755020388743574515761854371335927672872784652527502002211237178918724243885054274372158818489344660106825516586810050434474225659374305009511117736385234384495195126655603302828412696870189253885076014610460171080296231830761346945314094806022330261471123081274625961201312467535424493206073607677460072654539601613051706215167052895065342246530461767037808418614815149720245814144696327269243814038545488962388661304132905007812090949415418701187488493643131162128813934138158884543319627541138750589158218561220497385970658280051179730764287482458497876609829829244655580992478096447468018380489883785607831270387782255562595919634027448260942704440562155343236121515039379682791426980266286154428599481305747906635165155513709362080818396397176957257660710504570093261154864590015890272209167238342178290724096963050449360388406692879206766218174970533876330193146909923242598630620335707180450643504320596116734540112763325001037611586416070346457032254413529958753975191365468939092285)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [658865096222845462188230499495441822292992,696982703330798934589699265315005591985153,276870726549892051369925636,67798741600669224645452894423341997062,80808418311,2822633862414487352197232598024,36602447894566155885585,275661653210269060995619859,295009779797257610433043477,2386991415807583766335438625815,270830820106540948193811481,3773352469772257303688146197530,24352620850743750106139,19797493857452180447155474391047198,28485195987994196286495,769322778040892507829537926190860945762822471767989292,276872497851704879334333485,631635859755516942799583184777927449517105,4288330689821401220373610241074,36749337333015270104115,36749391391605303516212,6302382007354300410757918620856440920583231043904853679157,28558900518836120726619945607928886,305895129976429699126926391,51628377683645153367867408652476939690853121611120519850925113,305885979526585640750292026,308303093296051953671117883,295012731564519988636261436,2416735833167915194939288624189,297423351251352848142474302,28383337896205996949264693000270385594635265615592676550306896550590061632,28383337896203787335876079572195459750478869600985228288684036303172312130,51628598503703995521280169916920842646917535083586678718110787,2476177510334501924960393043012,37635789863667294772296,28383000834333038089129601769281525846910879765075955353012531435966209098,262366568391698090033552460,4209198039530868558936199535693,36306507388855183973455,23041778062448813709110373809429584,23041728506159402168703226862935122,1546370692859918862853756888927043240729683,297423794045288006176939092,2476149696628070683185024572502,23041728536384761556596974963694679,422945697718706586699875418252752334974627165008567750840296578137,34979170576848733150298,8600751901146032489903186796158044,166173459780896683008791194393155673181,2476144861367676229619079421022,2003805897119490486601946643012169627081825,51628990831541923248512744628416972028050478114853869222534243,3464762924773918233754824138552532096043529702551568726768053144951911,302267762492004611255802984,301057360662648111432375401,615300976753017211059428764651775691267179,305893063778893483495562349,256318840042486368486104174,34535601934582855081072,30830500685096632955841576960924785,296215310875440560202357876,295005647204103770776640629,295010370201167567222086774,166172485720110228386743467371007908985,422939670842681457729182957325875428213487856466489847825048706171,36749301299813494135933,257528356446190115056557182,85080896432399606901774991719746804866,67797524626382444011397843746247810180,3367337155682124784364033809542,24015373314535170207209913720806540,3723878398533818623342425709717,28383270479881270343482625795997284783396651651571292772995270827039431846,2436545286334863663240038784167,34978125583382422363304,19959713518990767974763075358465200,1911583752734730963988171496642,28383270468362135791397790940980928319680465448592491158861309610298350787,2416692306082340262380816702667,162184964348604985494857252019271507148,1399409922909492514990586221479638410370253,2525695103493445145635467238606,308312833285020260097531087,256314707251099346485910736,33060384707474399075538,30831481242412103922122629107850451,252571494337839955330118649648293780692,3486308773111258684720841497813,28383337892913380823006263344091947740397885850706167652326033504439540950,4169525931606219190899060120791,1260165177169609706096111527340017896493736958324055256,13630789516704225927292148277976282,2436499348039234091454317665499,19797899940475415060339222150618336,10385851600772502340019491095223524,51628770170146624880147508643360553335665339551857865405668582,2268149173217337386396398689512,233350873107537253253258473,1990830052235756898354532097259,243021246520722781740604653,1399408595628895303685807754112341753765103,2727367802352627532151940353058129597821948607279496294788074006125065610197736710,191801962953521580912269315234498704036197741949945982040675380471049828965658,2047364698541441415172483304642159219186972,28162144926551564750090298257764762833028934216051871056978409168355204421,164175317381546085392101686828750544207,232516635356497535996979991198845939020503197179451038879699018116176292879765,85371575361841182555217638514555763442667092974336391770217879,1034583358044311657611519524814524665929112,1154362086261945671044212693770660098121122,16772011610451812641178751372551548561714355619,232516966532456060975024172869026713107701406948785736698796505452444761628070,9367630496060525632611872686759759985385760652494128324016,2436525944407211570107343543729,3208861485036234814373688155573,10385831803404314033131170755812802,127826643434194053271002751425352078251417094346742176148239695094721414064276472213577174,1047161832348963798473360995636543434347294441692876033476202961518661368753304571142002875873,1904776276840427814887260112453805141380946130043325356581046602004987152431881704,44998679209578984015137793156465983399618155715592596146560511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1624167498792326300996251005697083865952285402199177987478058346065620867031295221655008504685240414734241091403139980707368830927664570677088378680164542670557369349422592825025099962858934357049530857496344125338190465403542391178260973031749409326012218241430307152665940387813170389135701407350847690911007193359210449501583041138138401624621032826632939520527314141573199597749857894082412809016513076782684678946177441237671707617726411327948692787774344696618805386956003546924693902850444507682922910849443270850355325856471962093500619621406160304776574979081319252846990378737528597286291052118087183528009141539707200483381082201692258865126378694994159646062848730345605059113348069136627831180433157527458832484223167991854731564898983256749098812792587742899485336442769936513553458356389690509195749847794654230007853283303677013104994366333183051803354276437148567980317179216686082870761184663132043404431467957961592665156576214377114083721601429697949978030344270771752717855683279986292774894165996060348931523603945756084707846346641103454834243218098376798997765010413333719592997111556850736096492833254608930479790523765551349919276324855154266802965028998351524445194856350418920725415873560947818228962052511722140984667146315967380977050951303409754615980839528051803653241757847740480715915344422846874719557034638001623982221008293090867992576582183629866432254409463726830417672110947334454938137473022160297937655126292788293920369639170583466400501535724281592344986893918286660731347967659910747094152748592962855004451339370314147852913756172843046934634058767771358811615756962011802672920165169720661324688383503708441008558151692970393917812196314383274274329575502906609929062607435421126180934246499003630641457106746903959616456732662626229712354129565577347521871008809834299891237392736412157481125029515672023313114827469677716111441422299622562211926859492186977148133471705278071214156596280301506597296507941790623044564038740124912854376985088128858627706682838336054204745426526037858927083696468169636125910741167253520486879302307464773235120685271818759102581822946282451476946767257432691823380249095611955572220933558302634628589656554160655193738731517012858361218087011057448242330525843518019869558684594232164524375507238330146778892385481269950146492478776426077841816051641884172173967560162289405238669988090802708617246488150587577177677691295968907458495158420620829062477683388793619165136155605889351575251435582345062595804462667285103723600636419687233964370469986425038073104590822577118682698743533183923163883131888919528269919649581995224098322001152722499597111883255709206033083821348823042235950317945425155971031148546248953321456934220271283976491302786017837008777869159858480050698652229249263387783619038171633784528989503949975521396385344787624014360040601921311265741910822382907687000633779243522977230496294153457163689484472922598480079779172392760851751463981473222484119036256120305830084227819253558709987568319519693795888303398679607072107093380421837966462516178775054610717501276560093313543773424973294747153994816963769703080041399633807634486828037174368844825667547418883482461840839490721947405764140798313041845489918680910026489237747609741689031378938)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [233348511491954676949622515,1911609144309572031850236911356,85080734004727865674042408792043953934,3464767863698266982987224924547164723582534138739946403636492580593515,411053226980487224038825851,23123185018779166221138430469644163,2060165573882382757501375750020,51629064436231061562503922346035914236656800775262748594184071,27388731440082031173663664760570830188024103764223624194366706757495300046,127827129101417108598950611072988638621491643473189189998981840804822822107574787893534719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12973034801263284737828822200793147094705891078478999947180752655008911154113404629714530218889281038270086927618229887121320869844772803133578249019028047939443863322695003258154590250499951646816666595928593970061089473565636876359989192798501412226935854174302703721055535736284264186233571127678238449124577413279659365362668157711471425214286938868931397518149988339558535901152368864007202929766213700320057654173083560725168000782853831337206399419120122743579812017473187882967964058311074365139329266483584311847249543837629697193323939560054534567517592044131015469996486053442649728228369231421914261920017936635546942623601204963251461548458528242943103162582298944882965174632461698343941900977473780081128061136123129263848178306234203512982470201208428605454636373442889067049043237752324180516553153855639990399167385727157956902860433456598934216966598899624750491000150015354582226702625741379586761028249454239607883404791102502762340321661905135826197184059563884708603691005480929488897832356297296988935033250712402016368301808456865098021704301754247127655601920081078194494460287110533123509911100676544567787640096665207980764524033211724867669751720748422722272676855927682698334793206461991757486229064490469728064869522589712285486439333255413688250255427632340549491355546712898830216817051077101597602847520951333733753617372932723925129216807300907963311789713439194051754845801914796243043421486622592979502650907563519241977629626582941328738719171072816628852958556640242126866951530076328753779296055421913674477936527247558451873127626840167838747481560046634306119052967088786985302764871855646284142630839416174879048820632599580767892779582028174366806370450249445280835777969396563423128843346136972635622495477804223412703324334651410844135052194587812172054995370510239327856872225655690226219114197525645947786376789237037223348163673592882978730335869718876402463308243914281737071262356976361235919984669787578301663098950229740646453305749811510981447499262865920474216264783025794259316546636423558951559952009255215201540453461889863262501763604217690157366700138296495770114911797357894987422684449280895195753750979548423537573147704265539261697157758140452422903110421280842715753918716806078157633190230085547066236427527694177229804494020863302442767157429571929391418018132559725981742791109607824943762604402523471080647981165970023164236088922031364845046949328263958311603137616703129935167342696096665361389024724225205712920534510698724685220250726773650543134182836235884399294957466163485231802785737135472884289579038671963933497034476738516756000560186331899920430257733622065542462957156419380451435892546167510339122745395185129354692217990755594855633877652277253600347208355556177841133950231510435194244600804936948)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [34156845574283226654767691946827801,85080734133492976262689068722957361180,196735561181581219042491285537764319270,33797912333214169735225,37634835091749663350897,422945295861604856321682730047261318796696061857903602728161943691,251485055405562098671296653,33797822254624552362134,276871759909884328860098711,273244834714931881091113112,20284826335851861729320266833141913,37634654943364911505562,35273525725333334073501,1911606725867474862646596968607,3464721784346887226210378659333206681796333843421802802484837966848160,32616690140372225663138,5709682301696517132684382637595283649372758184,37192960029470452228266,35422018535405181608108,304682366567314857698271409,6302340108660030431802702420990757181355651656799275098290,3464757989063960491555289605995730664295050490785508714998151227809971,33945143977044304175284,3464738239794881507336759703695535013639747548974073586614079482405046,304685908918776304995672248,307104351286161486278303931,3297028587833335997,769322778219363818918434782962517862094986647962558654,93911471928825203121415723473384172252649908773055,4594082886394814656,3927605124642087105,6302319153284179157105517567496397944178940495693058318531,33649113238778796220612,51628377683652095768259121995091361529132392463098647218659527,37340443892473248227528,769326068248444532223446649360965724240838578104344778,37340461887071689810123,36750039923142027223247,51628377683645153367818404668570335089824713408132694527615184,47815762257045511872721,37634745028553745965266,276876482798848542256013523,295004614078322860752019668,51628941800665908922891908966945770804831023735192158225735893,297430878387744801109090518,233350725605710460357812439,51628721100354108056401825509019109410667744100126484824236248,297424236767143568129859801,279289021235282238562312411,233347625940143951204360412,264782796915679820830974173,251485055405562098671165662,1881896165367509754192568361183,2436495720228649453464509325536,2931588307957733810748174934241,3525804362961725590651708678370,2486073775323033812326495166691,3525793483957514632296224039140,1881896165367509749794790809829,1911606726310196707220949704938,3464754694839719124535106332449144020262399674859078428268295179116779,3367348035571725408464978878700,1049896472307865294177635115245,422939670401343701721144695952764298764211917306297541417304498416,2268167311384726566704895467761,3763488853161210071018967539955,10304702164988674459868046803378420,28383337873165919941724495316478688742421759669100157028486912883423092981,29856964834787577992600490628915446,10304702164991478743359784409112823,422945898585956130934425861251886460294855973620334398371668074752,20608176124192823071773857920721153,3464734948785668788207600459527573105978782802306983821421864324866306,15091123008167146522075523541246211,20040932297552012376965537136320772,80427868161551126159978609706995720453,85080409535713575534448336886492700934,83086648750910034172654521025814077703,166173297363152648434486575964558795017,3464762926782688883773935494652766082822127611444343681399806636237066,249922448552422045979533735536020300043,2047375332365407684828060050250197219025164,1328590646215161207247715620122427906007309,1904778990717384514752255236768825607906910512329874301550372764395878708782473489,128617809089700860333219428829049656055407378112790,28485141944798668988705,305890702577699229794443554,232516414446668210461645219989255786424699083368715519958690079529648144687395,37339633152170874708262,2773168248785530329362929557799,422945496630732771170519277709994270463812177356791572270955798827,19797493857452180447151076344537391,51629088923230987401666571297883417242082481068618283614118193,29856974723800044516414816594993458,51629088884305716517964377403333174194843431556872381219643699,2139417916241367092773257388341,28383405286197628613102449251365978760702478425547746076905929302936035639,3783299521305122785448399151416,422939670082563674210251498050228938849150255436707018277940797754,2060180084829140869595927847228,28042347963452552651070,1881890118967272017599482241343,281713808976379604833345857,696982703574088819461061451322748981092674,696982703574088819461061451322750323269955,28383337859998869493434917634078129440073277106437350425009431672605548868,51628500415009914044648501006879870461167182592673534297678149,422939670499402459863870200439021404907424345388997565753456501062,2139382856949714265776266060104,251482546378121309394870601,51629113452142761649627436445784246067723784779116964658192714,430393531643407235837731149,297424236695074984881856848,296213834703536110908842323,2416740668871193653455987450196,6302382012834975983451173157042280822622391231697147306327,3464769505385954118249274659289805717657424572702765944370240265560410,1822466577016127052733388955995,6302319151091614305552142332510085743989681989783925989724,3464721783342403828977317808666204867114991778785799397808442977460574,2525695107773648283055474549087,308304569071606643158720864,680641838234351290371258073467804696748385,268410017024282097609384292,1911606725719918924455430037862,2505823989943959364494886543720,285340734711847580704874857,3464748112821882155573685462250040258569076259051590319711389783859564,1101550599175946048341196394358428996023211274939146607,103776518815936970660737555431400543907329833083252,304677201316954599441965430,1388516896968739030321044711732955412308347,1990820378467728456727159546237,2030464684493664487332731298175,3763488851832612035582506213761,3763492480381246611295070232962,3763488851832612105955277447555,15578683297769009288208008463950213,2436525943521749829174854394246,2387025266911683102404143882631,276871169560024181851693448,24502408684908899866776931010027914,3733781917667456036819493724555,3464762924773967288592891012217606224921139055010346627975586780193164,295005647258153567937765773,37634727007558166061454,2525631029834655677144770388368,37488251812312496775570,33650104048291151487379,51628377683648442014165796067024036303911294805982598401008020,696978715322273227605948756215245447373205,32322569069099636367766,31288920806856328880535,28558900518836120726630953609339288,275663424097700137112969626,163512407106055497606972960848680133020,24502408684908899884795727566807453,2003751402991008639111279139738506539573663,20203696714369596246749858442813858,308312981777786339131892131,291385954105731089848115622,6302379014197608965354849820726859043842742913265101087145,232516856104530974804572495990308993472966162466613550087170575166605932536234,422944692891991423924554239370758033389001122078363799884657500587,297422760703314519340655021,3464762926782664366838438019524448498856621939557755928874640552665519,302267762492004617427722672,85080896283817784868445319669868372402,3793203037191682791815397777866,769331914433481471233395277917302836600367794667561421,257529684737870812538511822,301050276284162521898820050,6302292197710590010720019370769037859512021799077924938195,28383418776045194735891758373937461526411875989466163846572508423702618590,3464772798604976382409669223774834968764974149773648065956101166637537,1904778990938456103753374003420279796940569187863853139922941148460650831719342564,2525699947904541684425098732005,28383418766168953368756432217331232089194437102121710037916163302434447852,2525699947904559663630645043693,19960099764746243782605984515334638,23042055352555132608752573768671727,3723878398533368230394339828208,3763488853161210035821708485105,460616676341022876380799475,20040902579736923990031048924275188,2981070844629559877958497608181,769322778219363803628823583481910836969638938735387129,769333375756511393385796615556567387014611717841068538,24794459769861428322811,28383270468361733174079495244092974428570132503750499777607395938387993087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12385060976465185501965885228305522601747459463759594977424977852083231486641345276083797421695992740053496534686420472915054834755279382114680254539910968488050796162634189157899304130725377103490516128030230884831500708012079164459211757202682351975252189941621294007870805537046671089121058983116770607162149603986682350647833199755507468281950298905167002331744385772486872891354096023967025686340095881867093036777761731751190627423169358392097001645720429626074638798511873963517606285202004069817606017748535396278644863984207885235239414699065117750428823445742760268595106767436181261233590273107213241725610904928738378501357659891588333576388753788777734431769192581323291067505779388001623533836540987772627231991113140219251630867722880929458164368127903040022921725993211847269625513662743043874015469091598676471799584437154225079619966628692894441920118791264619445462695486331241749382519886166735292640780817870701342934407063615180695627336934471092891962372504001323918086051079813993255218461704558308342284042417758332086652444094993001952419886867715232041497091366952706356581004140103929003755008567622925344771113024051479101735023001621017321190002901142905143289087198318965057527956191756773415801151579840263834151965205900770115069116183053712322071164488556360932693470960268115782935050905213256025633110073725590823654459533941855133933924627420573485697559754206681901759424195703117313133698384661457884790252952334817112798630467374048049840393894884740797903085482620473592252030592651080405453402008817028737281546003981445558008401608990249032542678070916544120896542728927420454800197213905120434633542437503287776754394957296038730261767454485067646661750563351405096660957633697504640359488705803609270928450805046855626357333598748802513127755014966814928776438895590567613615384421499203270542572245331917125872464129138400853323282463766154950320877062775391248315054575101395850723564186787064892375585402301101515666608665532371093480644529417781889168094185376015736746450857676302194955877881831736984347174761591271223194214160377615185044776659238922033378602786738709854323321435239425642380407408206241135581714306509903377721639495485133379303256065831044836937793730502418650939825242680718427784239100368272033323456921675163315303345559933591968624923274579818456494114058263486551993541100099398399973808866657276386828196284992608709516887365820357665973737513243562524648174638228840742473604561509869270921629594998257429480598227435960709692415825021887648999088827377430140046508703515744037694838087643763502695623074130047162617481516736594591830663966227443030249007483832158833688706262400331688054816369482672198210013895757325473391548721841137134414252475904999290821514897899508788130464351353306604754037947317903301093149644634319460478325428829672490445387269164255056231473683755611601651576543478661241197779438675172517859804331736018300900208625764248749480049098243756027963237006208901758314684766960670682970863359132227906685281100409248832871084479989293211934401419504555218793559144162896975685211326674382848111184381706668742539862197630637994906277576136055644895587298810543063726317349336320912918219378347393451599826481992752847950911340617081948822300039551173309515609731967495082846626787726463598993909721469233951163953751893649184891838651488652820989587860187874243541958948909518722303610778892494029174189039549703054170873241608260772719985461506226498092067358080949896397429965735699336025602493288284804180374468079341530852823373745891824373026256828549317839685821)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [276871169560024183193870958,330055640400696184965702255,1904773561196340970804077081662211493987642945282573036126911455561917125253571187,162184639830051325739460424228714717812,422944692891991436348254924112664904717778335082942868216804713122,3464721784346887226210378703951031961697780957655354232745346133303971,11463802725684803895290068266442385035343798966,28558900518836120726630940724339384,51629088914249694331027146361201930323012237881334088978047674,2614665985904472213940546446012,253902021709162212166836925,19797969280835569518415182232167102,301050571432061099081245375,301049538324314381729178304,29856974723800339592247008747102914,284129004662733820374688451,29856974723799454220641849069544133,3723878398533872686337485447879,34683914569881133916872,19959772941322317524549829649605321,1306839162537352082585361711334026641810125,295010370147117773816505039,28383000840913247850893957979083558783041791765695736208888919631471977170,422945697718697605406804778827813706366482623890736725510344057556,3723878398533530359980925166293,3525783811222792113366019252950,84415795567535306647334745246839349978,30505942506474107692912768907485915,297424236767143569740571356,233349692191672781339009759,2060165574029938664904874795744,1339503611224640976504080513083081382503138,2436499347153718307328715694819,2436495720228649482054496199396,11062498208452790201900005015114915295308587753,28383000793188191218289745993428746649012917980500108469888149204576117482,78143664694291112470395515604298692662266224063711324219253483,79549735483017728961494760351481527380983195985705489763574508,25560142364284890047759731298023189255909278088122315658094840273252931616245045994223,78947133716420607608231863434898619607084165742983423254766320,28383000793188191218301720076343420514693243710396214632643065893066253041,2608796699880757048167479791231439658979739928416894082512210157042633510626730738,28383000793188191218301724461383604846651497129080977608992822879909520115,28383000793188191218289745628276377440697117891486487079050724598177997556,28383000793188191512561822953270146472922893362025630350152862314419921653,84415795567524424396280674721834377974,295009779797226828402893560,28558900526089675608294316799992570,165508845783010271029999256279255360252,3723877189607782855722345997053,295006385145924310243320574,3464738239794023246972131042778202204298019345670035395675251928474367,305886717522460378378937088,227304768017763045266858753,308312981921908126154990338,27009276309283224036099,217629080518937895750247172,5709682301696517112872505862614483629014393607,297423351251339651318588168,2416686261453242200233012405001,19878583880573357099700322149081871,233349840089919732853711633,65288160340219190266059818865569391842088600113448981536842514,10304583293723303614053386203898645,10304662544863821337421197337338646,297429254335577019732665111,85080896283817785163665322033730822936,2466273990020326920764349260569,32616690140372225729306,31732093114755835896603,1822468994720084232015351915304,232514205618181822449451756147574184940532795379579377365437286598057040716599,233954513050315172841965647566342202168,3464772795390462653019645025340355594195227889642525077199269739275066,3464749758326684676066266560893537179607365380699164580311891388048188,29856974723800339790458168908751677,37193104116044648719168,232514868266775137058213159337361438980012516306938597874223538467948020540229,28558900518838481963915570269692743,304675872178476213652300616,1208826539343171935518875293334841816458058,31436566948994058134349,301057360662522765765616462,3464762924773918233766151400662712150975583189607390319062318498882384,232514536902045962313866222207453835062321683133782370580073756886809644540757,29856974723800044570495393638949718,9024387426292149115675112204876121785485342576423749034840,308312391193675229086327642,2812787174748600644567533790045,29856945013239101721368796059968350,17282514680680630446739420717523808,28383337896201979138155659906606380089661538157303986422528895299833733988,308312833789489389597860709,37635645818847963882342,3297028567968916328,3464741531808479639785798715936456824367832982244087514698303969076073,3763492480381408787072150283115,22717170333583424789534391629161324,3773381491076774974134491947890,270825949157147413696127859,299840169602647393511809910,28383000804712147737087696105923286241003464954769611720917045398926697339,299841940490078471507977086,1663987281216199845507476792192,422945898267164120571920457600129902062955482450801896963334644614,244596450564770259536545607847633003406,3644649027684030510063299109775,28383000804713152686432420913723038771381424543775166020154271432304403344,162183098000445252827989659291618386833,296214868171627981108355986,1339504276001264583296413718627334721577876,85080734143402544896157597950016791445,3525793483219698919139366249367,232516303749071246780843136313356317156270340516706917162950056005421075702680,2297859734160186512993977279393,3464762922362628327210314921887604784921027231666014471649744063996836,15659882301934312215355111972316075,10304702155319186526508251350573999,502931884887518183662232499,1241473706849006494244895249482318752293820,51628990804592197048850462444466268977739160307970190676501447,3464741532411204035958109586440520929326635986121150720771444871963592,36749301304219057398729,422939670229683245767867647317814487907191722075342934936774419412,15416453767772203485967539201745880,422944692965566190643899430975650890630288289720058358147914310619,301050276284162521898296284,297422908529473087269970909,31436548934595548849119,232516856225858963534887750610726649078851151546445123551214805659674511057888,85080734143368687593267697174912050146,232515420325528984360295501442218563653007895981554384882480115288892857295844,6228816243121226863909629223116287410403103902066188362731,769330818128624268287925153543377453117532193906664430,2069085621009909248112654954242737271907314,4107749086650344436,51628377683646249761709793730471732444264567426839429585478645,33650104057087244510198,1047160340257867416983986837451796633721684721573343920135220477093259737554640903718224962559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1322719648200893606576885573829584979654174923069014665597072876492311234382699369421086275607743358733923399484286215935809012249202887089599000499694084648605322507796897569349363946937344115050868672537380664985230356387091662135972261471051779072700635257721779151612983469558079297757751958711938849952866870953131218982633554272512716477412892905693911610173284555433198653420774211376118318088577035272517791565292437635637720013651386368176672297580617485105023907892337100100642787285467476334897551355718471481627452311492328737968980536959658156382706257896669053993346223639503222175145999515175393753093179629085703019726830747636676460841153850414915792871962471501353822257245598857210608562987476355982233577370143245385472159169303630822868138778520133294050323525540809883552285423788582383992033368139216259476363030563793998433870813048798469528488941573707279421967145968770614557790103877930362456292326965457951277604948108053803151861209717449880033931226483689041600980249254912198147295887069544762809030894900077149919559934355118577882035181824217995711940203117698920614472177965282589043253149966502760495517655524677872495683657763494434903892620075249389064290181405576076763213881832817469257722390076960611485406169917542486597400000346590493035541665669549540056474025448857915300030635358326492358898125492185839783654534554401238160392124021110767692199482552909592842969303454891465320651299164658964815707643434024906986519786979032668592842619746456326912785326720937967380719190347199082589416174934025715620421536326446672618700684152197689202457611624577550173927554025272347756364648508393795306455760721120035551279775503825214209377448167347919341698696953727232388593673098597560618579770413743032443879168102190117110073001774053461633769731753847529814177649967826345815433241289191607003742329647474461937987752766403606093321518647286543336392594767672891088545739307009135273872480876767215582859130822598485482815141383942498152861408896685843521423820106945125495604935938071968943266632080946553901389992043672643327561417561024100198382262859272305032144407153218179606781297867119062732513562058209575684809649681900488536914380515789056495602493498011353939726805106831062048858566290614663213976285681206066724719096923025918760840572419699430653515077317958376438032434154449225761157528674874145237460002911741556880989636651836030341429102470945989130753343080679034435293817102830416745161873379713963337199266468949058064649530911863673681001708328157894111869019427351486241188255355980392373059661508309442498174769719039575992656811436087717927559531823698878658969313659979891042485201885090235532470212141427029130022216223568571888672779994880884047777899960575647088081353191456132259590586413642477645108340635239117695039839360165316980676329446245658362053195884213293274083835766687801644470205266416719760835030159828287746910169962253885018868640104063602719407679594159467224613178320469856962838952909247876615300441469120387722017196798443645287940569884700408932263026294829180739314224878858739427366326937941977012584927761174289198312111885677726459426797973061391851909073968464463299043847327327109991401873537683779261643641438914753484131651886761454650783619252412064305015567758217165579486874219620733050431552085835140608109377627723496752787776266498490730626824458749372577299839106051250588360)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [232516303978306495701292190027951835586830827784093869967862653055289711830020,769330818128629730752077771998549056478033133465150471,2069081633325426739111019915499439328764939,15173064852528383440886769256277009,307100807313386578793243667,127827007773557766619350861616949606154737525448493652020935799323190728769607293840827416,257528799204034895367742492,257528356446190115055903773,302259054529800367040472094,297423793973223808626893855,10304702164988673883398495185708065,297422760919513692418057251,51628377683651730392849784616415025972948196337289736911496231,422939669984421096389569811685743793788941215677527922613913822248,20446778552776890976761374972978218,10304702164988673883365509836874795,1904756372424455538765809401519881317451899754121566323414632118575584782834377779,295009337021345646195942452,233350430385732287898362935,295009337021354456516273209,17282514685516333725197937416348730,35126762546024131372091,28485141944798668760124,37340155633507915408445,27747164064665387050046,37339687186570310460479,28485069849815329580096,36750166096499361031233,287751354254497071139169346,247859458268092163785139267,259946208121448173377922116,51628990831541923382355336751320285317395877302748925634978885,422944692965566190645282153401209979357208913763213777293504586822,1257898213499882300444222694471,1257883702847082958498436785224,2446402867910741228296811521097,2931588309728621241824291497035,422945898267209031055778616740520617654723747287051960028597494860,3723869934872273547237672100941,3644649025912980940604503008334,1881891329073755308344841184335,10385792179652536075982462998848592,10142413177600879592782470374499409,422944692892006404682649052439784691730390980631308885446821323858,20203696703488673520364641367893075,28383162630221574347926411051924003781739809119473945887374619341749134420,35049241881443711800614141754647637,22798626846204369433636498041349206,140908553385004486398664453036908520536,85080896432375420562882314982115386457,85080896432375420562882314983457563738,84415795567515961472821514555293181019,28383081740500710748224091326608176872623632248458416040110672580287833180,28383337859994048654761257364162825308515765679580179796629483877248705629,51628990840523947605384731731831323445994974411974518024086623,37339687182169042691169,3464736594290226136352040749124017358086412855333665099130365534970979,422944692671279143889232842835333908364736234385963895805585564773,10142324030199653918879105344382057,19797543378680824523145540501349483,11062498208452790201884288093475628087233881196,2466237717670549623838492697710,223678285904762791259284592,308311063262366074879845491,28383230020207380076742961995191155480592337252752740013259318650144203895,28383230020207380076742961995458780756528316935497414874512255713090118776,2314088921622904517789876781716279148422265,3464738239794538249292077633092439094956167350555308355050323353445508,252573928345897501444495918435180389511,28383216540236858863679875779621376833479793754436192746938735085990356106,37487819466751490958481,29856974740725743986920746115441811,422944692671219278223915379402685308195973937474276842022940615830,3525783811222792113367361430679,4468072241212073114,301058835699517911549027483,2476177510334555939558418130077,29856974723800044444341829394277534,308312391463996776758846623,2525629820908439719337287885984,16876708004474027545061297603486881,8578337507392449909568354919099543591158795041599364327036892532493116467878737638385733809906854,37488251812315718526123,37488252021224001938606,301051014171944261736047793,605616388474349851964053469638743171810067608412127941552086361269,270827720116710870238635190,36602375751213432480952,28383000793188191218301724461695837062819726483876997731506735955463840953,4090423497671982354560352724154,696981374102704114470388257062384223167677,3464738239794538249293905714510026495393470998585388320820766417265855,3464772798604608490691314664142528578770522229604382838559221125915840,33060384707474399077570,3464721778521687775916789499003149203985977903358861646804624090244291,10520321574518044160742742027072053963873802529840810206405,22717170368644487167647482842391750,9024387426292149115675112204876121785485072290073067562184,769331914433481471228851889376798561687911046960817353,51628770170146624880147510637202547013039148907568455826187466,92081026463444769424836391492198756046929161888971,299846663072683562106496205,3464757985848882806804498306158697502665984414770524925955977358779600,164844231250270890557362369942523749586,3723878398533872721526152504532,28383068260527979921793358750828036295186805658022367285718533116097635542,1911609144309572031849968477399,6302382017585926963785992860934922289542675764251150689501,28383068260532197987036970963927248354730636995781944663650749042717009121,15603779028812905707201377092556565377881019806844402879471136500962297091747740558568,1101550599175946048341196533011340173444645951165179113,28383337859999673183145387403591363510646763136971391097032582118811542772,1372178030014710492963013197013640875812085,232513542511322077073132758894078721372120848980330829694504500524653822780662,20852783346543937684947298684773623,307100955878227854523049209,180784176036588914836150370941794526459,22068380863840977474162800867190014,28383378326251564064238231171719297878909999945370699200755990214837445892,83085918346412105287718057150018790663,276871759909884330202277128,51629113452142761649594742088655755638724446153496678116533514,28383405305946696702249459107966747002322471254472993305095563731262154003,232516856266307111862090041768485430336162184327202790578343644034156708406548,167502200929480525285523491353893479706,304684285605361614123312411,422944692671204312447684356064156990885727692194100987542119556384,20447016290455841378974566117942562,295005647204103772118820131,295005056854223827994551589,252573441568004149662038090118461302057,3464771149886028024253457949596509137276666787307209695960472054834474,127827189869120923506927858646206195414185256666713859066094091048088915212236405238310195,1904776276950855777829879005977183328891352317506978798919404337027572296221369664,307103759549111285078336835,276875449258699078823486788,10884026937243897532080031589239174628882163015,2456276161389608552295063922049,164843095772086630362388716330688980357,1633520203991203478238590009981674600703371,170825352048587274055880723568262096270,232515420392994673219333705833197001072949661424860263583630534130031821497761,259947093583189105867466146,270821817014423907130975651,20122418451814796624212279523321252,20852704107493563295112960751707559,251482546468226288100484521,15603942068597680293820315632516727689898854887001782217871018623361835760263422191019,166173459780896683451999504693614683564,127827372031382133599380118072310927583532142395167305453201571345196282581392441125807541,1372146124404754448302574346879327861646776,276872350151616307126085052,1372176035442074700882658120015388145296829,11240904170040872937658983337847238512256394686,754345309395400682593977508552512076391634971374560710,222469359995307095705200071,3464767862091255378935330953579015189501635067588313109880080872416712,2297839181240535336194228266441,3464730012271481906087743234402249048108948663086366321569177680127439,15603949482005820848040859383149897836317209964311568182186432190989463378936994899417,295006385127916516320355802,166168915966501173867060172761350677980,16772011690213524925641199232271284586276333022,24339961177118433040670785209411039,34481165978944268252644410852419040,2069085621009077348776968584234575009326562,28383378321312438357813952194835320663639905584615883195291524900173293027,28383378321312438357807965518664130193034771692853325865963320032682223081,28383176100313242281915325278013137329929635638894601366570675777829774828,11330128928905504656101778119133458512425166327,92815524155781963286791153286590672576829790791164,1344958095546936676318839194546584691090943]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 13483545305044204063388728565822939916303717137485530156196730577098351864895201161385404055873313888955006737682855328753663072588520581748105973657352206191715312816926388923044603977053106708378849777488699900876288567049711668887164953668565087528754756636397417472400589971865914873405588437036250552908092139647009209466283617490282712102139178049153970114655425030608809307173809803282823928379200082995067042493246761290890211089970146471990455448889850183442710557519613845764901971589953997230113943905993257550216419307503813807907114487927241625055864580688218004323034321968221778359953325816307893195326894333345870971330740428739370635913425847619213660065581028359858374848620396413679018341938031396572783850991056712066864804833265629531858285340645932743005448858104805564698531014841176862226198552228621482561020579812225587192476191373150221147831581294348804328228951059421932058780288984124716435781021691427817734209791425408105874283454532138623544986822880856206253190668588398167112875726533443762478827253591283391864094330149841395285229145459639992651268897276197437969649174358618618500440225738855082080248879940802863799844309383493852046150728533667910754187276911736381313288478089165021384737928923846581162770877972043115537141927529845967537751481110904260373976634456077575582401900689353047532553092575446278466731498917761601265667833032929816401579815397998851997827871572255281556805001034289498459598243440000958022345458310684973076791235976765891705783417239754685417152547392655269596397490435978740087826532563255785985097777951039477907692097105386258875323344324783787324846053204452167112904633918445751964434485788622630095438901196765469967421511407875364227539363021188281350544676196698797144798709104497022167113669533354702296013605811376154097556153284862206376512909903352229035339038339775406889366789995625092042812227091498052408116420672244075181693527210201919352352126252001497185340887379408469060543284346312632975708642601134593009942974728050388155968051528329855840188410134382359721467711521899570815708427451291471519803926713036348998265305420200161463028997302661815838221947888513558776428491543224138343132335037198685923600535636954067062128717563239976692675872787220938701040439251643412440456033866629426999275536639386706943847737875008927062398484948794419992991719066119446047027078834255654090528942910407997803143938088038997724625494025163011723472013550540730916906078395204843570965718452677994221073868245146617016317161361559265267743817451045921642612098119927971830173634903488009093391933690240269233260318733660335952606648437118053371965962959464867490027568960833836423256525708513040432638535025113958904553780422085007517053480787154330402307507438549194942214833548248908236297031834752840978552339926921258715945054141906341209781908046311160440586146190471321066176982019125525778023051979422627500988766002279555138912081310122180474676113455131341278954644770467508789995480115304257354804733468126173250048443514529348016739644121527832308918675973457151554086553908669745862052730029156787616621568903604438455216681210241577320760941394028151844482396876513328146934077694339191615014359411462682531728971225997331277848732169047899684147866168451945333846317721277205185503653428669831320661723178041812385421431535572448312019676296929420857135774014314790063346634891258193177873328109969951623406483544743151590726750046267617152049860522794603007170107675158368886411551973463396528055191529704394196027916799268654537095991739286085)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1904778083441201015525583514216452747434628076214395817689628699407134411822376460,422942282264122957453772679662810187385390600080958054920501503624,2416686261896018120989047170723,422942282264122957454174109411931192800661863061202592742903818100,28383270468361733811633558108006489672397885893310896725903541989903607671,28383176100314648377229971609391318223801690326320278274473360262972745674,1904776275956963842573045540314158334834508886812019745822650294797714980873349079,9456561437232544067942531163206655629841049573,127826886364155456124454108155637168015945178118273924155887885591737480941528765860587519]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4319334783616668495867297118575764911597807008559801307552377186862626382384810404289688818314502859109212430558125726775185442610912561292070983534506864685739806141927229533213504476159885239220849971573398342020172698996549700595797228903261242514577695202555388594455596257715361921789614642741648605944893089622750062057446751591340916005229685157996057766427825168798415555043760636864809266341632831926338979541646990135219740442802863583210341103443898112001616639160853618790789238891812513198631484364104076517309646218619193142115044923485641527139216431086695879698671705449914106894897384501567463663242229016434262321878782215078906814574645452675707924531869940291031535843182178815503758062039485336332663022538805354456927111615944344894725913949683059432743049807651472700555390381365336245170794125549198200264179231302479921391362078613290338330155984148125235146954963723805573506646539032787313958891352722461453439385899581689562287919233060337290176200459014191017031332103514964403817180792332601119668422150521966028548101427503536155201680991446390851870362247221759309039730113158019413948795423095510971822921114177469553021520260548089312754255621121616822844077317686930352350983506719829914185614581753145421130086433960006808733115960535090210488506904418619723585076427851529621094409242207205341014075814826410528104550143202996037271386497797266865525468804213295385805023107259234063925152135520091103639261244019080513440252828677950649701503311815160198578325832391077693734330194472249400012354445958610702508266535410682732621791930660082508659267668175198046036561501571381594466437885424919634904232491296357152324762001995186121932121353577288697053612861568657992602623935130136053420610647916560279202423775989771118963214662224581155513691969785611997168195979347170039804417305405571360556578973134631355467046726453137571457235426792373730106003341426560954517037477601501505555309249735129071705786839858326577364936736199346356871533660361341729125662361807527679110370828691974665979062297941735690767905166765661721961414442645545569112004198395754738261086614776385987650531877097129423693816317382646614609641504949008521662717464082101703952155001613222058038503244824239554606165751916162999921853155396533475027732805594453585141433588625510235282207641227112186217508909407813512877867512927347229550331732591228926323184785501561722261099303742261267550411162582282184099545494199766660449588590136011484412534511632128245150079379341869187432182719098216797077751258585215257614483857725941533962588070615327930784590337037487347072822282251514943009993940935080034879869183571238556384662631241596692605822765909507754696361209212816458637715963395533517489819573224445332335783008309373)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [418008179538846756386543214937698008378928888048660379306589857859,1904778083440783119895389447898374617361390049045460652762734459510060576278489178,6302382007354300432535990103756888500982073750741247240475,742384380129267240306853126209515494936623726331865384,3464754695844938209427924573731260281155509291134031928600142904469869,696981374102595161235098221051679571749234,166172485660683059953377648982088296819,275661653282441019546446302,15603845727770625298955547330793522422318968530955508476449656437327518473524817603041,6302331123711510738959606007710240056700307710175754496490,92815524139460374673817953194574139801339157195248,1904750940915318112901114302188625271772609066274020933491357210103875629680077297,11330020034560405968438722663359575729166526964,232516855888818483340525331325616088745518915809957854892906338926074516122102,151546921076557315087465407751392012791,270826834672990930912225784,422944692965566190643899496313188409439935564370242502698111773177,301051014153925465180252667,6302382007354300427091472233061487166825212200629727832572,307098446130153936842041853,127825975641742447917432001933835135693236926714573447785498953854934539476743405247048191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1660098159104576802283142588072317007740988167807890534200792929421549543020411072643287654875863242400722950662885300144046423631412350001953470454163699645917574740460423787384940672581053226765645529348988830636952906749552236652315726342722114932706076885117407289302253133709695824360057688568972373793071303288478317575336215050962792015960920674547313234657913100390488529839633455457515566102806521535373061363482115164245850398379339469188201766428359148742728267182083917869065627879672995540809973916994438440718228758022170467565700009725799284985591735894002054397804829857721159444293974252934000013273975655418891085404892807309377423891529290559855714962251018217223716066780971845237763795801591301971481351277975100848511641316409974366340468195498655985721336644903858831683773130611154166791314689053471440329320827134874828734956304816979623776404587976064110352868629953643497768204045187927276842975395311823613153508603617944823421242438915312792584444326728396706600961659588106257288587246266794963958182560411973621238968558920597038931443727674013056589836603585758418506779801350618066511457865661670181316375207373907535915052412198673667663631221682061487497002430202865776407577535837260393735100940895639530185583091148995340515359370959386491909658913538209631115167883751849540041577764664127353097036561646096711242510328009005460279415590440952577435933991314525536323415858454039115835181626468905663141685921523192284974105825590992866262566143380209457381246057015780890141670354149303640089194312542587846324112511155327292664555519409622353817016706856674133855870629189164745498370256964294666407251939995350313649942252906474376037238732561929942842164023056788183255043816618405301899297560717296975720687967324402909728401377749614265683918398266285263937199474834071547975370309695522907194207734795449467158758716039513442470305004902519457775532132398954380463342183911589021346505057606356336719920220110991076668386653703814570018776609868562591717817594535478140182073118333282095842829341210506116707588636465654779676950473557541515341334558208741773681998250275259448873684719782244870567258087397878369610063297490154390269028873153674646496959969423289128683206385292254756251325441923097925263596537769806315293579758034064346645271967185231116446687323199689457336786011415480729421233737862219932208412346110377772609881657533902530165768029424289605821277100901544154258237280011690782707449262892869954502114006977220853553387135771898260481467595693696984748130374822690637178669530765037907604509075482537138764207131323067098939660972761719169857246815634007818526684080457799363594622914979249867941618923715976982470876603250290078922276867206569614989590640497719768532814813118445122058957594798643725098206806263409547381065067268927739873391344635250866665819591882598013369)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28383162628575064694137919142887885802841637033748227736140058563894487561,1047157852548785860681496462408897728127482050526330796611545767304938269740638849742974921229,2525699947904505627032187021870,15416493386689754300513593473182257,9342835202959152557812076980853878475382398006608131959422,273244834823031467629718174,11240621049794439315077403641923938325198449348,232138551825811649395600069,24340010752750362258767647353645769,24795018356953785477861,15416473547005324375427447540624185,83085918475215905487503445102160292667,6302292197710456206253479917107966948510867450486840011584,35273525725333334174529,257528946796050267701947212,52913178709268296361440214226712031950687742409986458734254280864985244794432099549461935592783400885392442698592,680636519618447659082907559281480765582177,28383405301008375126882389759198938298950477021677936897233471880741956453,93181702675096647754299024281308478741186595236714,28383337866582896615957419138702213648447023988667289853226364508153228203,89160208999414404017862446824713339685314492574636,422944692965551209886116904571956581113584018267772454286155230207]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 84669527589626945257254993497535343930105439288945351716561487271836203017803061959119200702068378919066863475811618297621588952895781532070990899432014048198018764379494976243449530360897601498464748543305246477007541264412774548350931039519338724475381964379203583424039322453404123013874653428625570408677547187124308316279133809181095044267894763751149314643200941067536364340726621558864436675673278328311187724698357390078934326957009789454867837130480693510035493537370644448773552552545010651672887868347866931829886005342061357052744737702971123869998801611532642585908469506360640659404477675872728897640246987547171529126435198441072782028809914119437702426988153658589430661430169585339206916882805526404394586136977288945334036845755780732684860910479916811224368220405725453898907250321419717152976559749333930147824526853031033129609913412728029937575366363229706182420343419605207113562486749734489207064571818334432201281740298559872620680741757681127802689835578430927902169905731872856704684994608829278391022313664143000129873746369253949296918203551340933079451504622294445348436754857467301999186993218891336888376110126503905827746190511638139772423315811817609785901810712553215757006557834837532624250624033416908192751306039242433558219100874206048394252080874619226318233715101529107955246789842332058942101374984220235359880048267858066213407406261558828813294982276707297007644931600360386058130827980856329456130922661075521154857992666743402423573271994272921854429518047127537039828821438230536990324773491857845554354245374994218417826589030883630930175026896915432670931422971787567839713882978686847574554022048212436706194180403556059282003942352459874711247034877614742241361244757447517152165125078491941915789781588555867024825162171407951049966532272388776982916546440167958920381591850818994495041385780218697064694893248643802338551353393343717683031952606271764255976068200978521013425582299920342126194243742799659487721796264335157753200314013545756512199733151381864351325235549696104871129534875401407767912124079284924115137928815490644634896986998273250350462423032560012923856952658784846337354102429860835924946040897366529681217014055893831877236699137820705809776689589469797118681149736973722312024195372684259452252690569883661056052188074735418964710023093548946385053510797996700775685202116437080592044826124137173001781189119432428544363052943115046559111699491600032502684459224409239272895145477357556948167743691012347630187580861464196121358673947622866443845492980537711568552550891489190212154843588689198462494245827566468706371306914408620498854976492368962789520074279031044250742235209400679690999220842448593542746139778304304391817258455082017444020374507435613117928098865584915028383068183078201207373884254012977048722030327815679625898412402917701055517579240981797063603722613176169367888536473918358919126784525507858800168395687365500)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [301050276302181319259106343,165507384944386073441750008495074454670,3464762924773918239756117244013065909675985544602475059979828933340419,165507384894864844945265952432606915847,6302367041575749783229723781468688892071798774373930675542,257528356446190116398083415,422940474458850105219311835514999465891111497088866175415634275727,1904778991159338946797338582250789377453156969109034322267668118643309416505322903,232516635356497535996514124531429831132468672088725580482893405904383830306200,3464748113625841576277719810530233300550707863032770828576662043405775,15603867952610556539269981257283220267543608325066778026856624386585371559548936957392,15603719728785450105707978542209277622837439058346016699731167908736955305062963260881,224884997610810762959039955,299841055046362931838889428,3464748113625841576275527335066784960867170920426513677563563084787199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 671907065518213298212690605247026184105562762309155575964866911382107342452767182223965756372510195499152645810482637366945629473672269225264636892910557600572109651150555824324373731191862836983017590650865717122481950136013687163984055834834217721122727666634640421528778688693730030118684160358701586511756379256328590965815963804063124785455254919007358848761298527760056030739182597189761014911554648531665634283179021797604741503344028062263349308957140852866850122381483937822987389913301593139843995671746289894265509832475853742233898859144563537586574503151433763229902366047750887256286838289880554419589470542049088057727010931252889713156450021531816244028019601258452380642110644730083668064801028053600432915395088601741370535189550710207873911351794534889608699262042815150189453197305129291044341372797466315095776170227831779632097959884715700997549413241878407993047349998574031246957196840662012388016422188170215280144167006896996748167598328674860889067345366366206987030176157976500151769435714769955622430250771991374062433114910653605101906874311135921981121639217158836512354216756382005274202924925713278389257067196508063362113672423084464162117121280748598705393205481311284662582214934331021395817494076361701617185350664875919722231189769137678541446643471893688064267894309038496626777224821968997100547799576039298834212202131277813799648416972469929070643774161051936434962427922309155770720710737071094133061932824331457193841573797610113385052009382312749087737612673923311369259333585814751475231207106112036214791504992193351876869977295822876772035643993717718520680745281708458831556799054028241725231236764882394756445771694749646047717629807848547615361685858594656045405754044869543475616525237281811708176940574389977331572848047065489842818880593417113190874451889150383537662532315215427821610503699179472628325387576688608560172322442562721098549636463936491639900903173973287409763987545713461668958109740706345911451259301162987984309183773860367072926760146069969914845365145167962122157464258465925649202240417821914493493598239252119945641969717227265611410273654162360571243259947589022888075011086604290838953210045210068569458244484548746849982238943555836928555984511533163538722942814612171993111953870189338750980425069507655096800267150064449216677137108230182288531846559758995079481921147990831747574664254630079426500689429417224922802353646015276051647097728486798764430038383468133594267743954077121181934442851414074104093806541114686888626248228019474335811660045930990374879255252615328592075777633834380383885824569988525233228391037583754994974152419769141786653937012555583404530824165566795781713484035452298198974042001608611582423588882460969385948336694766502491949529901256840591772252397656540403278200276050021512996423907190696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11062389302141718498884781232484150833413271355,270824178756166681798422332,256321348637542010306768736,769322778040827173612654998916752612537546753742647137,307093723817714268094738274,1328590646377420485286150239290585586642790,299841055046362931838889831,1904776276840427814883443708161473176637265031513067879074656734908569633246064494,1050918240884522394712243288145301529112431,3464721778521638739053367939238971279753259543608627887595929788657531,15603942074025434153270531798914769055628890441172440884034275861927817726907315564416,1050916246799129896155710023237747646836618,19797929666752245684287226529296269,2416739461273719729719708135310,167502525002367305317672434099403534225,305894243776030252389773203,51629088884304620257926462186077199736551950813884143549460372,422939669984421096389168387378481797260890298481404190295029460902,5709682303027043301730011855023843929941487545,422945496140241409181223940755635050258595455741700149089244458938,769331914254852268460659522391082540001119095384616912,299841939787431176589815761,28383405307587178425596036691683102959150219627836497565700912267712704486,422942884865889554210196629805389424061875281131887285191389917164,20527710124412432268411020355022832,6302292197711392853887365251830442995696247070040360136689,6302385000507869419701654310795705260067900683596717797364,783579883286753745471387185443125803817313637443343299165844337701402581182348045632838079507079360797835654295865956461423439139250075081256959]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 40770125620222944415502803114133342855724040259047026060076902928267502085350738523256560265066908864067410264159824353549426537840486422625234362198422652230208426373562081978144846643624391215245182792333553218476711087848210165378708387372499623125698774907948055559560869118574988178604551842537635866245450177885022841521606782392913402641011341718637284866101514105691253100385958631358848354993932138568215953300992578984876334573371322205218214219037579120686606675846825667475416232258050037828291477265201520129188315129176455746677450466878277762235074876691446750472907650320851231281068495651845144508887945876381352891370115970973072631417942581034243849282604800027126304406867246725289140964879277781980282632595602055317995824180603205784270373702187720698102257566420267438852067853032352146200447466885270286807233960401233501223412264916326761082957161466789116703757382068324914903452749029414573645727552849968052961751407077461259759347759064321146073922428987111584129362064180883320644108680179971396927407234920467240785409164135454284920639514695984801280666713454565021912314204227933260637065633430272585484342689973041795387801445582953254763414973927252173308950344196707228648382058927692840290645717358768866992674285024724565893572280543176663578608529359082067293705248137931540440426148846301348679070766237302354176139897952937406789529438658725881674977288979411484033185457805646260211892721460957195039526280074998596283704228548028345398208537085458676221240784314759206729712491829486918397627263373271445298369111413537968772088974445010405055370193462995535979976540081319618549334872875335802177955872279260162180712142232770590368768614957774313105812171671208668966411581927587231000623707423829803207784907935103078279097969609040575688314640124524652545671108246721339204346700816323181617790723267547312961515313352081690042827439273654364822292922429073184769723237727514800443036468083047746170620336681203474903968391121778339778983763018388431525270296454304727058996128913206796115172690149298602203802158184499316705308110050906875616292198450989074213974981777192739538783702927996875864364345966679709298866146651503044165031225744509121593399849510371566738836833572705006992742454305730682443385598654689177511987841883112595644389478677923637020913470170403951436456584400528527751599420709997153997482886736009147463832266965034935400459340451412405491025408184859723079230069420639888585762273649172078741563929853133659232410575782989531562035066788629253700126078650621748925261234244679485872036907730462640315825981297070995543371084453054064472865766263191505901932861753277733327400648701378863713341866689262642595189570070604857493808722779246730628063848905444908616882119155382424571551483902698221230447008296138607114270134066001262569590094901612072118965333629440942771629964318766421232621983037681984928837961952502801416447840008017)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [691534197289249229637114900060025834221601,270827720116697672877879384,28383135660399669823078114849100083041963946969505931911252141648271814795,20527710124412284532313448245932205,304674101705382902470848710,1388516896968808365846971919086901710827758,3464721778521589696202174126717704666837486566642546592797527351668985,93911471928811910841269648190433133533496309887243,232516855888818483340525331325250579499047891672257991977933669967541748805900,51628377683645153367818406662249881264245087309715766136811789,37634672962157171814671,222469359995293901565767952,19797741476890780271250157168898321,20447154954256502023191889649479955,307093872112330767941447957,307100218206544119268913430,265995560126475720693297431,4558181610442862873,2456291878458515397782695325978,37339579102378276303132,28383391822681349577920793741088486231464299248577906177156174377412112669,252573766086606163349544996113931481375,252573928345834637301749856926650249504,699378208901155592199980883337446942212103155411737222302963511595,3486185447329408450459689595181,302259497341767516307960110,10142324016896008946254645647946042,1241498961694316937003740187314163186315581,304676756397074096346542398,24339961226686310160317237124542786,24340010744287881575528233358897476,232139436386788674066755909,20528274684314352480884928457847111,29856974723799011120373950611501384,3763492480381246631096749011273,301049243176385011509768523,6302385010010440304741216033553454000556257340604761452879,167502525319324692124102191981284438354,2545508194211399592188182311255,297423793973223811311677785,280497946928776286155485530,15603942059547999691973141330836587344675515300838953032339868952328623807652927811950,297423793991242609478185327,3723878398533656513543022621040,165508845267977643415492144741516063098,3723878398533818643129607958907,31731822944967077966205,8578361953813580315494506398084961967640374083028707665440759820602149360614772995958223095640448,422945898585923191244880635520030936482086536783902131787796492694,422945897997444903552379313910425678056367810274306308869293257124,127827554252946083478655571111621754900332666884087524511970312221621896864543865484259749,127827554267770183231997552429085734360563529336321856641024803406522215741945774485713328,3464772798604608526607351758487625908495783345515181629646798146417116,783579511054594077944006191951988480436554996734414458415528418147901224485364613833791042591389747852260078359090440178610185188036866317660671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2753328148627511968965320319595363068113157694670091530024976050350074820462579750153165148145133037329481862745570827463532062799172701533900912578856370296328713709305120362820023995477310612625147158424312415115345635800187181227878626807812172695124386922781839617915168919925983108283812210516387498895960901373549420081198011214343281736023448693978719986708795266303304266812145336228607297262290848636742654101078306628152361086833284022058538238821423539746902086330998724005836096861611362876722073137990785624975373836301551949005754868437505116084514695662052378458273412493635095261669309844756378478423606142020641315968793612972195490818439301928392173834351879638470318844750987310302034358245380946796352434774012600224602216284010368892741482807931291644635103984962221561610921988843555144623334845999336426986541254311357411463298343457259267792382038806206083165727492298946746577839539629804002990975968054744459055670632351169133061387859787607659708873878196041363006510204646572450878859898492843071852011888403706006981304643048954605802572494580001778669746730793694811829326312956076461174813519521175767935329069105413461348307006719662098068599166326214292547008571148883430695843822713578253827057356701040067004263972633076987542977763285957209793668485596652063518252256143461617553184441527891453028482710608205786539280242406891710215168639749630357469728309103709539603719487704543415425504204788050165158179394352745789344440435395857347533206465516661978484207693445654580074397731295535233325847392584518185716570278366061421315025144511034809989744130119418166641409704557854939876803688783461899969556259537695955751478579097338216503648376797801185515018757945686165984905297712425036861782972746676615540861056812086002446323827468928286225448523992413163968000038353412889311773142090819467671044800932694508442930206789767876869371949038327250754163498398829075417134178231618409436223970488825931473826575449021667466062276735116548742426777133470675169962216114890555988203325722203794942792729246277153799818677959163871020191175663008895852398237495522706423503444224611840191346347110153980589322186144638493592117734491222251878895898619767610291273345917255545760846762733673752875074410732638832528860279073866797655992311367369370288202598814533652345490793338507088896990047476133744728795974327077483983210620488410462377447387389860384171302222019904846212155805285464648594154661976020918035926705844912869043409397650381279833249552641131104198361291110830978283526721812875501286609987158471537016892571086082946960769707817799448789974325924718616768055593386927503623371403994146780443216148216670799306496951281226533108234511463075580479402243117036864322597936834629253479834066902574823522353041503457824389659609011753136338186850645159954229725478923620963689731567096557711159528472968413815907602701134293313680340553175803320829437332097540690063674100079896877559980305484840649145102903637839296)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [49820670418664496419591222927762675390859376941805096831726145,422945898120044559610815648849803883967298222410165617903878976115,422945897874734513534190286966214954797812167622941073541635682935,375220038533202011790514121881474072750044850362629919821834138280,6302385000507869425156806005893200053287069393721100251890,5709671415984738177134914958935709228513506088,6302385000508315450953801585306256784569022566537320379301,152214456206952561939174475619862000554,85080734143383199721626390246577943468,696981374102832860234769138515367879947182,1350402616338675437877422097699664854397874,3464762926782664348875485744659928478978968278200214144836263146861495,51629138007983796703006154025917146181887225364024204918174648,19797969280834093634738913020621754,22717259500327315715027275579339707,11374757677786755202008910901901701267931214788,102316087614380915584058037888102841990663971320779,199392962289786090319054471134194611148,383168100681519850050100724655469582035296243514389469,45802442470850863545016859810803759145257480641151882255709150,433464158759426936991504461502303822146771488095160494251172948787354265637817716255819825105679250102426515048018919,6917854860543681446919170916371017026304193369322318658928228835152109826110303759058637781541526489545880575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45349065409846048036669114661378612764171944332253598101986535714178834546558040380728224421089454388005943664000560750803044838330262017335772197929290655184189965824388030511147636560446434214550024530361034561635046624944944462347466644948304144732038480310418024103968412497204175208429354423113439633208261669215104456705450743615363738957329676804608721101823108677128938175558846937853571984569269045665402477022857038026363282200506358377866719232479013052950963501290414077758033748777777482882880015395133306466871230911730244494854990055112352761180845452171937278648154845034712427286675771926702374859508074807101134753885102045824227351494587234164742809451961120110310732681477764384602187190007218379675318314056583196587357263846249088350523529987585275493582075936783149924374137291660167293023061108699929871710010921956078735653575338977168124496174243742808241241938166045735664031167752809351040903571869320811855499928761403402487779370005714193171683528018590047079188355059179601394591401405473906989037214967701651798449273389714668219260328735919242571751344284895341972650331559793651705197828027249765274158012291107279760306150111511469819718508101874425994013322477563129941801215827511319913710248006686417047878307114465569073536395543177551004719429939267394926419526835511076573400500731175491942941202065981178373432676112925259075424077263630899698757699820145948329983557374020381146564086379249392174169775054767125460390518683190489201872232790854253863059435201048226767172805572609953828663733236015154898263542237923707636071671467941140943407247153363240216792807022845658583562081562840692512813325492385863137247653818528538625328084989461384274658245445077777462732412554069720189902179065268691682100224186546215010812387084131023107170342643537832696071608080223313343515209188742490215074356975037750285689299071455057576089029659618366005640675713556554278737601454576224427751173776668296294364245465664809325251328119706462141767462358896101817105248757125943474400780808419113447224575791928900738145671947352838057820598450303503849011369028626858279421597478288655345090977760838148299544610425216689422147309552076164840074497830853974408861738813237789969565543854420912665182399752003579564388198828712574425056560444695877469620168141408834107035810170868315200302272230172871942753503834386224798248165969541318723562876297994929893810734491040905708631636944432633576229757098247413856347568599274803082748821776022806450518651000625030311731751451997581736530815713796956081568932245021662866300942865302130641367244215374646216529590851936885107616734427728124837864231626900423911093206937037491544463994275382728060344879615798019453278896739944028415235409116435926369527477970743426120660803276789677635496401218547248511947058536018404)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28383203066849560617550175779360025150849841538713577418388859078323385533,3525789855851890149130914542926,1524605917551208840868332253450723593500015,29856974723799454148540266781783424,232137075798055372184139137,197400175209253154515704488907918063073,6302385000507869425156806005605997964172861169944503432681,6302385000507869425156806005497000002465034771600199562731,8578337507391235541396652902025448531192058736367965272123817294787652230331154430239229571151354,1904778990828028135874442010952667358952414974990386599663876504906575426869966335]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13820344376927230592316345574882600869798402434707252875076889306173132270199739846080033538004737643580405183589484775406612693065717603254858865350216112379005659525805837272526136852088786625999556281321153340494235677007064580636448654529176707622472524864583608366205776468713470411979065783414221010700058164087840489139568683021924723067572971680749808553794653789970171783211678592111071667278325682125916904979633063929501865189380823133517445332145757620384290020789806910951881023901837146455645090909402612362147355989228364440005457546689260645539782982308046129443697724378002551875455241872459725093198992407474886558977706200236557510059449315607213679320200816096044693799994984854091820687899948134074916021954991917961073176676947742768163150641134317568816764586014393516126351409452190576645538273656228276883969416101285588848855387961247863349255031580651381291627607241797000400099893242322740118937263174005412127717182000244713406971134654926103153313693754544320142975296365627301014505144902132619610512298969264400215452340024792379959467907276704866086949443983309475380990815194917623753837248153473589487885536505367872224994068063212384509339371057571555803770930735396774718602050034877054733195667592727695852792720346935890475761619817249140652538914873719277252994740495391203235889155525730882998982883502298652598698993682816457108558462427571524724374974188060924870479690507344820550321710828936808112782925260754334266828642392081085665430389600030106255831272896587218941591059390483624532220038168289714420574181457302969172474733156990403060760765976673683542345501738581113335144564302341640291580798087803888694123162414239160891426270913213867511437113322385268317961577269752523778294777220523545143733918777604912594580839150818183207577351507761362205506826590614166652729273369034259979284494165672411858759796944732286726666593660216204527959037318250139552472849152985494568669672352930096708950214046158418310861856346165595089503868307666219990805088597743132615240893301141765473759357301040587245746435474630336002535928816311792329266571129998349538397138628449876952584272431097441844387881124922861098248940346900776078557232023540945524858180176667828111355614172707230188439184349351647087237192874782620817432652933083852308827798499734418205634075738586925826637298424149507652037744702702427428741114019756829541644618256169612198156546491690590809735266512685404760156810557485098879799462063405725812490678941046215970264838065554852869674453824195392558279884401150697337864358261537695426061012349728615055030007610707094918622475524879928965613541380377675931243456414028396161969046427682866528222104646621782786959755515117263340392374327093671705660814715049137159299655308890831169523459372853026607583055473260784649820803766035302336)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302385000507869425156806249311825858049963607685694666317,3525801946881189971848659777102,769334106507308279438086670592895508113407564892255899,10973240797101630572086985925557503430237107870,92085665562964318677784315531855552928450935174823,31073919316944844212372974356313768,85080896313541645766305691673683801769,1219710258334838891068355997659837873010348,2971186667128732985183248463534,295006385127909914686830255,232516855888783927343185217510342311751755085889744732167785048730447417095864,51629137924171062753016655388202648562846727045691475061814971,308304569089632041884661436,696982703249649497591336151901919766656701,279289906697023172663293631,279290349526967332749227712,2287946543324916370087401502406,232514868334176650235277716572963258097222537588239355070344044947722464048849,696982703574227463913890872693261050296018,2495990595001978371718526416596,2638439474725509994195512425062982526558665087742251569517943475159771047927166690,259947536305046874896709347,276872497851709278186157796,2268149173217463502580470626028,279290349400862145136539374,1377625205448634740013510307810306161194736,92816461081100220736602829895634927973297193432818,51629088884304620257926462187375273951185657721016767631767283,1355848463355920025909220346250006740285173,295006385127916516319835894,28383418766168952755743249728700206496056307219540599363592592596734490365,3464772795389972269418922356702593568278337861430373840472042311169790,226096285172231957805479679,20284727257128865654763462301923074,305892915628477941418538755,28383418766168953368747452751271476482798376633823755176547222590275368710,3723869934872201469844639758087,19960000754931576289883107172824843,85080734143383199721572292067951687436,310731128745075759459645197,1388518230497209830032462206716756895020814,3464772798604608475725172388660263493086119716309540439600031855458071,15659872394787220599561012016985886,3464771154908248880924375823033739079656048739094280117016000535115552,2525623776427347999349089089314,51628377734540122215234919070103494553025339224598911753565995,232516635356497535996514124531064366482050173524944439128384984815130972698419,51628966284663543194596061603689097664129367105438212621776706,422942884865919486860390699701022560071999491586543748597905536847,51628966284663543194628735357297232123176349821393501735008113,422939669984412116922261072755538484309916196038431470337548793719,28383162628575065184545471320522802410234080459592062325531803344970889089,232516855888783926338677273407305621380324013336791374127568452866496705509301,232515751676819323183961292706473168803895500867114838504457684541042854901697,3464730012271481903093491264249715501674375631084755078996409665370096,3464721778521565167289669261759004067442853421488065392470304584808443,73923882920973465661965445270744289773733422183520996884461567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1231849674967907285343332941713917102311056542622724272287224258076654295064737963167806066054111304626667691010854473038635456293487903515689798571547615083493491793358219167864506432334564603038125590380207866965832998773899059428291643673434101614541822343112973890376531038692390234293261624661994361261310223597027710459100577515513465726339406423366230848878927719736883427886955573643803504523202692570109601225073566970310558450325153028044574450412953087211321835490380191230503871437861320485438526858323950760900060303670450993071302596793751050747135815708655006124457082405579384452767697723816148813646955331302672406158031466393310471265605495193252723251060351963670388340495330017725993717744408764543725453758851518999174066994862585393161825632588228446670458761898937498327726869212849713899126708802544508045559427523834579418865889653971161663321340931016176945285527734256535036670434586656673034404355369876940413529933745367191182282945226626747426307171246173048958892303284261497521404790347527432230893149080085900144198872377011679098793170246668395331389718959459239449491796924500061606989013590096905665778791869752948977323805265682274119319749989569451216449007889870477965235652932245487860011114328080494109810742006569154652906821087980987303965116802104103516797151127809658847122647366778966251726726748197915269547189943903506205909337489228886064606392333392838597067757038795238896028977980476496055400305066764297838017512549581835980184299481706341889101062264267607274749357871623175176647906679228503089574124171869881476447459578532314354847753647634102368747495046310114832756751702266578595376383221555976958120959489437338175750146713874718084913450583740434264191418659824058419490226412143998187808372853230369432343943378808404247464725267277307622049146490357022093183460623654539636904175989559245118005652367266223616197734669094641229455587119140036448964698575839833849665475816444931251176060139679844629637882903962848471304552710744019740767874874088216607165144789097899197764207980693179693769568823969029642384400005587981185066504289752562268611676486330791105844809573509799269137549562194513725458740391033027278371107168777343945223684999420714454439603102914261183143401579193600049843415296313316026073451006593988918095979185103292311864466144113771929390728321926135969011684213598475072119963517894211571650240540725355651927570962730918707676931315599283441774476314601020104782685061132227674227411137248102851917840670873723663531642051497344484409812193385614204577578823098887417494418639497029491776434701927296404432541378511187486302692874025747739887351515228057426407942524121763118552399990285825636137441688532745558265868947323927092667328421307143014471498345315564632463674192526647990956336874008102455297310458133587778192436342185252178977379003607064764842137549197302823231067150616235835245470694036324753937077241899301010456614026388666728858724)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51628377713584380854512289079035891128135695097302339155835101,37488323869908682717408,33502710378242754951393,28383000804712349119261730210646401728888483982451874352640324267162908903,6302292197710590010720019370769037859512021799077924813038,276871021986040802896427249,15659872394787220599589610325227779,696981374102832860234769138482382531115268,10304702164991034832428563350665507,51629137924164120352630397199797798222299097536000963426302254,3464772798604608490691314664147974425788123391521063054389400692504884,10142403245058523408724233443064121,769322778040810816796578826693753474112748956672047418,257528208872237526721673531,27894845872721562417477,422945897874752474294302045495921904151191035305158551874449619306,3464772795389972269418922356702593568278327957910059557429843118176668,126291913823769722112944677404126493123,2426592200504716304403579648453,422939670082566670288028190689834633408829096304751291928087345657,422939670131615507061707034332415124452184746420696089705190767103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 143889899989287263467489666935863774741274228824271918193904839774609081425360250721738403163981772644007005520585199282438567958902004900500402725951524064708502246668425874336217769162371462836959085442572366875808790826699743532568810672620519504455579408421651267502865654518529984780580572235821730569326901521499159412588485769310617064403514819208827269527304952498421202528396750846590428019606389139114791024918505710236113934451182176320258352649058344407761288991915226557126822006479306094635803030692974222664811874620481183152545097593583436935668288230160770624178869769718781376597596547574768121885009766805737683998572766342828128678459602645520094543186008593195572075857842302858592693199951536007659166483013555031695530375009009729329594977375801497830539764960328959975456142682047406462447289565928607336574758938689196403338541976180181298103024648350607043623312390791650258704643971217328891982027853732086304518549020765662827387204646592722144873444467907797756912633739286791560291249228895931160540145252623903755979886742517792550623502133466842726899036943129481618808275283934863616952774156553582112240753002261163580315858407851454970566105373572629696203408138351379429904465572681426477404250803855456316650967675196187529374548805377649973492049982446521127772443770052177441729271036934635317605910223861776326583708249195321247025175148705581387873876413743489130229187001080198677349043289772215647857202321201780958711006941685461708040860740179839611790011600313249290248743973524973101749228049886717497933389566630122180495729383418248668775604674884965366105964114950153319295393256032167918475080244736360420479538202408666512462654551352851569882608547513698783308367172610326661863478650560963284698322152145863039258258976812381872323098650779114129243985115974919424031083713539132008630619974257690174904802422043475957358678742869763428656703358349026556337364966930839868519628860628402536004788618781204270399725715069649777114249941520831362727216017518383058465339660107642749733235850403807229705587519652201053651971625265444276719371556958230212881828399301647055494719894713055330178263427665438331503475219767800762185393777139551071555506128275685816413023406524388096140854189995033186690022391951774699529546034346126810477504285233585076822884753993713515246244982846727028916165204635741090075780393105724939179207140144736198281804953125636156906613940091453497607056989778812790991944522500870563053499713146951433914381392012662829001976382429157186569410071575440654310878023411160806085166909677936277958707159119108544392271676356093506809012175158858447073901161639775283290521163791273039070640510032151242567041757637607139180606045775888285879185252359838464425676203727103302531218735221069731573689275561908236169103226809716796445429796856257841201685)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463802725684803895290068266442385035343673947,459410260233473144847776348,422945898267164122398842122087711008120935962371679432339249609422,304677644146914148392287064,30107896884559181429593,304684728561435147316411226,290170534095339431124187995,275659882268902548737276764,217631442927400348351380317,34535439787401395223390,275661653156333624854231903,34535655960183509007200,290170534095339424681737057,304677201370999989695069026,166172485690399667443894345171471874916,167502525477800362327216208232658156389,37192960029468032154475,51629064436231061562705411381424215078804510002465183491865452,3464721776512230373327847224289990826007262833139767774535256699222893,3464721776512230409248269403475359676870470381106644329852644325505902,35422018535405177453423,304677201316954595143367536,34978161645170424462193,34977837320018503056242,2495990595001978371716375034739,165507384944386073441750008493996686196,165507384894864844945265943636241464181,19797741476888418943878138688879478,3464721776512230373327847224328105110207486143051391324646818353953655,167502525002367304874716382547309673336,15416493386689754300491601089575801,6302385000509162933717852142828830253092139811629872102266,10973240797101630572086985925539460442811186044,3464746468121284255072042763394112184148377528610352957328373792553853,1355848463355920025909220346241205811985278,20284727257128865654763457466514303,11463802725684803895308203039288421799538113408,3763492480381300654498920676225,15659694097567212688447393966242696,51628377698620065723750979505181238072803007876912688556587977,2466273990020272877568820820973,19797454239743702809986264134237167,6302382007352516171455001615130395657241171744553362701296,295009336624980509334486003,1904778086643813575990997152037997470138504936044164058825970576302258131185875957,422939669984403121743943482535497756995251980247425737348199103478,22888972637474512575220785996286010433792665500515346237709189738578421037389696547834,10004900213550563278174768167872644253618951032292032560123,9612581355088895730435031328922165102612553817013030403068,9735180998358166839103699091094189837302052946787718577149,9539021569127333065233830671618950261798854339148217498622,9931340427589000612973567510569429412805251554427219655679]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 238449263933278680300988696330506080727572965771471259405920683333873458005526610688751980217903927433859852090406228401870848740401390610052742856963504948941799860897654102765449034949085412528304597370170686752954968645176260470957957638851472994204749082943021627494509530457902820302295254256059216064727636977498044383470605609359983034110774595634242365587828694267902833293754382558532292895257521627222443398713467639439022938171985699406382570934077105962204963293731383301103620267636624495613629773654648990091479801172780049000213428565469246852177298108979552069443460199192177167514099476533410547589705351619906948324431208863432841270973835270526354462220862565531061853912136246613694514632380224107003818222219616905912912801985630905723666588217900432932314353719075159970161065372395060063676598438425829836068661581684125402824367950744547286721356451885691783538144591813874148502457003852067867830153507413122875320814902131491977905830720427278136046823870855060968643355533245119705432064852989760956717906075959556953818989445486911373433176075770746430037985953695533744278366790869332416044291826882206745992762698827626084101538591267726968093187865360439818235529452194383277417880866319938692234450001533889138127145139707381311565839160261027282811647381566743175626297504785089605476396483620929384093451428748616282844568194779765289512465919161238754942998559172666752340747954559754640018634165781322749276646716282342310688351321477364958303059673356168026470406213457283238116736782278108148865965572402401197359928097909235871349732499377293477328234145391740656276631697323731146096857857158243115750323340575508083202408150587345009805495279253341968893100856344121531363222017625017411657113675140340961107221059252545051454290926038342532988127582222482490786179257814372861091960869707832869874764318257798705580110332181591834429353082152675471836643744786378982362676305084193038373612161878030805513725864657180294450546468598933292980900067353315318972090899574205249180163409160817728052445104983422482254906955499381823377054434501143156406548873478556145747738302589797736695035757719595117063159790277685699525053898561657354011914731223033981386243257765165701719287106366266895871465237107699435378827777777697945542416234960133017742907494710865287022566655954952543139600196823070169891655782481249892286170300579360444413200197482997576668853207577464424678076062880835755723194449613345246331030448129800687470781935481783981386854447061231852337461235976326528906890166245432654416561608663628865720664686566899641365683548642520420474095984854195733430485207364061231372158614915866537341723851675729629187084917054817904749120337958172672262000942051044398475087844949465647238265806380062000867241695428678511091774481386512983520328832057941355848574822859743490833173592800580373721597547993325500523420776700685657648101045928980813030301023153516401700421869282844767742825955457209994104260870113669401695467813651073820327890329861596098094162775584109016415039138889413752252977867714516028607293296366)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [9637101283742749952176741141955397899189247890205235395585,38874100146900967481247779596320385619696079617973539354592996681199827971,422939669984403121744121975621336770733027823798462545195376229380,422939669984403126128939136166425741805470086708064761091929848837,422939669984403121744121975625989393335874771255559606716880305158,34535439787402737400839,304677641894839427003235456,152215023827184312238058231641702218954,769322778219363820247906405347165097836893855890193731,487120977344760632535112288747787157178385717722788869167664512326,2495977296375096620244014644551,696982702843813119293798148591810379398472,6302382007352516171454999424501353460524373475504581000521,297424236713100378507427146,162184314865784846490311425783475125582,1185383431360389723800044690747907495309564016820403536,10304583307029900516083010196454740,10304583307029900516083011270196566,748378731548155945006366071413098207939578939913452892,769322779334401063556247651881559003372732251139652957,1904769037183905827547605133945705599065381874953158952995219207804972752125738334,245252951054120384636087392799660195168,3464721776512230373326385410436773320057636431628999985781641526263137,422939669984474974282099245682478843813760380066743468784786259325,696981374021623993657352540140665047924096,6302376021041809658634124867356093051224937830160389815768,83085512609118574784933910580807908825,51628377713585842490019435356959228134076948989260565488516580,163512407046634375721274707653522177509,2505880815361123995161929891305,316485544723821739592086250391408886621737196001153961796269611172743313819898789937744150793347732184075419953806847]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1179191094975423157447512622621694394703635996700798805925079513751758115627435478009131406155612768718054554730614740651179170645879211551390831925904590723981933848975821847854074950298891019276619251245535343578748406084235541198866006653916790722097360640859757995338854980604209727095662374023381241506729997421552702778924263932481604451712504266187835233705621397766049939477404327421627343198987452282501748769944326432494145338970749263255570732213779288678527051587701704330543376147463278335309648646177368430635393763570244039680762631909709891221206396023578521980510645297737521860194896081505860683862793037685574015557739442482607711771208311378201823471198083568197928185717703293178925066366979624135543029143539631444266990695914050182497875059989730049325411216258656988760318850537022750590854783927486298506751275618687993212424674741335906387168248129856129703546702980632344485617700517025012373890796028484251135511033410782123678420195009926368615840893534776196923554075288006822431206706789742072594550831169114423786638401226166715028743003101470263566251292515411482890176775147931641991212079588647007101267506586152262049510427469981804921148684517635354567439779647762142809923864278996555405169875029660376671726765430105039969800457434106072964313281321215604293454568340999286880218876767460520055332961941647836398080065949742077294014805056807160961029155763663464866140613952062081780614941476210970701436991081112142894560957578601409497653547610344439444598158692431059746559015743511349641827657819359605546740916356465826686322061568337203522157870351088875156702588909279064350448066454132409605495091780652367363615857913122859986030103168245079835280092775896903113940990254151185948066422419375964422490252765515780274439517303703807997409143906047617915222224759055666053728281042316900492336192544374041579242441436619021368988017085952117174742987933830271652768531678143706554906940677292819829077013642892838775477038814280054095666633980294803566693976615006659039274021187933523465248642497460406438899552636903656935599681761743753092833098603688040939013483766350546539286589859081012577964035931087499604576500951039227415623318241546850033133340979847303332822904696128229491972401543062676120677954591113665096066740495503237748676951988787178683228545903087126452346176603856578394228013599877135776370793922205213216148785943571927655588182925005957512575197953157390727689267552186493052379501304725995899281501978008349708673966638958026280640623624617250226515793296647424921398518552547238016048454852052993187083733087381495862722759198646424362538595947386274589775293943673841590930691752706371599246481021938687465582630227738486284427625754080092122691278064434502351686653404164139420157720845487975851225365044116076483379256042381820915811270369404695892024182095819369825940814220747408110424296324086897660790382767672242)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20852753571901808783888054104047232,37340443892466804997764,6302382007352516035322114073929961030082667949291943673481,270827720638989863851310731,143572851384055723412567124454509002382,19797889998264751588655474400476815,36749175161640532426385,2436561008569273250905637699219,6302376021041809658640106637151951028237933798016878034580,51628377713586207865396091006092111588533441106630902031498916,6302310171625420832580859331753551628601164842691770367653,6302310171625420832580859331614902344201202251903068454566,6302310171625420832580859899750152213676484093007543320231,6302310171625420832580859331793165709858297011488542342824,6302310171625420832580861278954005261990072921420630769321,34093276356190658510508,30256281531265033846445,34093528557769791258286,32322316867520503627439,36749337333016076435120,36749391376205698678449,36749301304219056389810,37339579102378276830899,34093060229597429743285,31436548934596890377910,302267762221753456221339319,454573966659204268369428152,276876482852898336198147769,301058836402119036642311866,308303683645916501410692795,51629138010980973014456281891099401563680240801036042245160636,2416692306967874087298039135933,3644649025913052998198540943038,422939670229698214833592435466943868004895785342171020035892362943,422939670229683248325807739413227635692667925626636453120614252224,422944692867471506232899059602180848571057736501772321903331950273,51629137972065932910009460304920801668937419003214027035688642,422945898267164120571920457600129658634426157373624640799547244227,3464741531808479576921132663259662317863103398575325820883969011269316,30831778362528642248748757804826309,20203538195173783657722684865167046,168167139336991545411805400321502035657,165507384894864844945265943631678062282,168166327713786392679983757371591016139,696981374102783355931824569079836967976652,11329998260472631148445881274816175637263269585,1328619227943772031500840053561825533804248,696982703249669315518938174599291315830490,6302292197710322249317178187133579980079955019996565389060,422939670842777246373638334763629789826038091700667840524840779528,422941077060694524379715971531736736013889782447881009734737641227,6302292197710590027060220258956172613834156468091074035468,10304662521891426229021343541247759,422941880529632845890873266433331898998461826433513066925537541996,51628966284659888503800648633858707999362842188725093326045163,3464762922362628339188417902793438748943576708171314579978393979109361,3464721778521663255981192709057469193246073533039259815833816806506493,15603942074026539012387402212280151251127908720323477105940806643021690070629729878015]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2332575407745322835350488973764830143264745540088513086341408350960624568011489848976168037878288631864477229485828073256717013909989493974729580034025718687268071069287330333760231220746881287277251947378727558019968659173714454396000543490092431528353917072519069547149676329985374625362137722141862669351447054142261356789271591688723061920027428271520234449427670599816868348534030004611730158417051895968459604631438782219546621223730838679126153140386038949759359458125134799632843784702167133501681073999843225847990856293790201651826941180701841842745347882694693657236479843566398582851414316265008139227846355483003665087230293839192643419531147789950659327819291917896411464709397951598702063167026996650828170384604690536734559680983894250853144276845165453787691394231993863071423099266669494922842570711620684465985069587807136192133543037387210221157249685493921466793071297658739997597501907102901789940391794907566979239978172639927631107391403321414334343698642704513057295986472425859404929136596938808066569875434858158288425539447744049695929211424045033506604068760070518556818897149263479940583150168221419194064433261929712460343946774022242077271846433340462478399401173076781288267330728232454242144662897585607339046075622619493764850236778248132234022521375695363152812518637153640636778852348222878012391667741809547385880827707839460797593026958008802168147176855026082058674364295452405049520069592465563904901499006496255807380490483399746968714924344614547219136399841384516636203646993724325157478056758168281766498471822768111628105966806763276330101376250755409146067222407859677288351736728188790810069151633661843210038661653710012954989658816517211410652525664602211128019752614445502883443130534486520293480352037105401888160047303649448411679834063265672788968956014695816846305422118428574396312194639392093943622678305571845399054731065979576840943296400275357499743898739379916187989681312469245435228947025450008544806250334790232372452723808220228037965085855897008541716847448363354490101960857536882510860389263153648776647544991360333745357940112472948425618881401999510140625035790870182606445413078477433485148718454616781184399514261800451132651459616309488179833390963404545876273141243835093870970883930302655830206913854443699231076343418021535605879008793780134629317047748275067432274423587307338718237642009976436951865573060722445560458702447547115207838885743090533201959235592981885788609032661201778240656528414065627515731702053412852404518299908425234017629449894382535853927798041299708667163335693223402359633086082851263846531941633170377567742004185424907565105148156040153433274037425670086683762113635278118089792508733254026678172924142392431108791630111919836673164929039582378247335665094167775534411859897898607400413642560714928220355888324930951401023784863546169791396129590706016082178969913349931718442652924959411540866223177238144387911598967058850859286502044470763953854213544468824363461792345838888940970376840255816413400499211129637193979165540088591206337139203152277222422781700395998940265189373)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3464771154908248880924375689207488487274596212814801512268404022493208,463037037692317032371896345,422944692671201319291483630498634356468875998869587507095911972928,6302367041575749799563279097584367969276096191218708299853,128285918037106216363040850162427183263,769322778040843507167971114595829816834963598520271074,422940876193385117767780761435038852008430178016091235683343974629,9817805478960702360943495173947625,85080896194686101006411829217623589103,1257883702847082989287178289463,305895129976414305964147000,51629088884306812465764617970698558889026234643946125642351066,422945496140241407719543766778096556129966447550900011874477064701,2505823989206071554134188376574,3464721776512230373327847224328107104049430295570074347458637761266175]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2720238372527276049672994427958478139440147406313395899058285849788278028071827480211333396491181202096667303819736920946944621323998055226347093615034350727272912433145007073410722775895694969670662844779500780639758430275976791020770850359234114646168505582833165134316656461231586382291216581988075108445836801804968344764944038699969718685990360927464059509544962920565246687697543807670424729324973023427838710233450832801302577624065311521036808336872690902627164083428143462675169952051596642496845603219852434634199576407963110481771625566207143522443671362896170423214180691477222896027597028395879493246727379284419698655720033078180504280771928958329301674816100141502076991283679096169629408753625845219600319292348607244737935622299553693770660079316623388781684845326407958431468415162339737039362225939715930880472027007114517897968940972716736030992724415297825863343442327733315049442967702652229440556519133464821894626976190703871788930688496982269456435599457369615425323040247579666028319920302195665460231197414778418008861727172106777803792643276953877780934908991407315749161945932638814952756584625238421667163246000116305761354067062858694440167814046611258297324590071780223067593040919335816598589402201975239100573986637551455729659289585710610472386401249833626380926937490752666992298333014227061924505789612192376028084014592595945380254064309024707384030614906337285373610313711431035434523736393205975972353531787663722011309970379601669356617968522090687221050225211115972364891369415445546946224579870518107667200975301712166282766221780608799535955372460696618774294497899257568692448953531474314282975260917609035591665435488993896025648971880783347518948938749181658612322621188505875428893892485072836987919981789455915874860389929362943603864749182905516491362325017997787137988673680560446922961806376337712516830888000545576105724828595468969829927675913054863125394857936921374137818255694451719892304269762341096688065475312038580480449671151999698479784356056087017911989052382056766123762969085248360947002017595971446567130060232473391234271851315357134324598405759101989995008412156085753608797740227883380965838546883972543009742142500811048136669896380990524867861420936454639594706214025032738723244706052729658706230605057021270184450858721459672373777194354585420882891583948669981151240156685397859015472762692632411795579031603159721945183359035843834806328391432095428207097715289286215807352818515289070871970940503534441232121378660206328456615040046895578708625089577643614889040081533583671347225332969388359459185822863112515752895194400779900051165383964606667177133922138913495090229329264134287545331924840978845873103440296332776408135594058330960607543046152702302202053911604380075418489501559960947258499441862961735151652890079403610756409218008806239254380395710335534040233428910184)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [769333375756544060494968562881622196221372825145885411,28383000793188191218289751474416769345131227596505566342419015161784451812,769333375756544060494968562881622196221372825145885413,3464764572287148110294469898514573225610378760180297202379726781334253,6302292198807652870015205293198308891939164145333274854127,85080734004733910303086432145050845939,252573928385564775880719306025218261748,34535655960184314315509,769324972122243753977155680104586511189554257051173624,298638475717465376837387015,270827720044578493034316552,430394269459054414750073609,6302307178468684829231571356034978355084338423929299190539,769331915280909800077133162272339094012911334919684877,6302292197711437509828925467401770677163300975361230029582,93912497986343527314909529446987145325735844954896,6302292208673012076477361851694218158400075688289126761233,769333741131898930093031394167311425458222014720131858,2545511824383725878373986648924,769326433623902865610012815420912629255063666709939037,422943688334926650944226847216813157906050175151733600094279091046,51628377773451142030567560915197577125339215274796868027990887,6302379015660493227108658897962645058846183249171260031849,28383391821031826473859769548222065425799484728127017237553994772408877938,6302292197711437455377764909225155334546516544621531382644,29856974723799011426673701659526005,6302379018949095141805001379136108549193241023915009950582,769322778040827173614845499153946992853245666876212087,422945898585923192706471508494182903593279278987791691429327061887,251482546378121309395010439,769333375756489597369411213844883020111557614870741898,6302367043769831216152281876327524925386306684493935592332,28383000809648862791273242476874289891359802400645387352495289209573000079,3464754697251205202491334270113744905090119675582657502813841011950487,36749301304219056882584,6302292197711392908334540721841257449485990932931192734618,28383337896203586468620555602625283716129512443023876533514526742234973086,167502200899823163720375942702526022559,769324241371256255296904332042259084808473322489562016,232516414473641328999960190448415571110577369244749487301084576322669408863145,422944692671291117606772101923770633808695716955654338671801189300,6302367044866180489714734080354704272940653368739124659126,25680894418056071529400,11106990821784311037716350758202163500392563644,422944692671189345939453634217434404997224256849938381517215417278,6302367043769831216132341265860803431969494665689012552639,277154422952948692408208216586257220546,6302367044865957427796965897023530761094436945560733664196,307104349664727077663753158,51628868204947100900727803901420731364035423936414597222679495,51629137999004331089292662893251120505563947621512175667823566,270825949229275392853558223,1219691643706588128099833916945840206693331,3464721778521589696202174260473173203098950385931700959237986925331414,28558900526093807769041019041924055,232516304045699780350939603475539119175946009260559992682950605380652945556440,3464721781534819208539818905728360450915599180996796540647053196182494,422944692793911712963515986414015064596286635769821427810270364642,33507709397909322960942432741180387,85080734143383199721572292067683255268,297423793991242603572085733,2446464529916591988832194577382,422939670744652636986531887626133828403513573164802551672325719015,35273525723131891074024,6302292208673235105708748842417141068391861204065694172143,6302292208672788954673884611936628353205295091328010339313,302259940063625287484916723,6302319152918803731439239280475247481216165840307232883701,422944692793911720271024173077169637587312752525111271981755319288,15603867957137440006523816844659165745824570533540058168849721209937819468672776717311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 14225163667539768034947611275835785955817548487996021899076931078135727878819768524496538386752294636711879203993915747155831718783411203081044772603468233671177382568893531059144140856089994830666622833274533084236804184663154446516851038278666319720651449907904528246585636472908250927806452172899237776618547796516977606859179084569773176617280546349903935231898881601114278479076944537819504511049800968510631486916601798911146576170751457172508251189456176996938093770523195571487790846997397154865600618830093227118244945827917413537166699972191198273693611492828733524632177580481729779049554184398123021799976882044610103784057457961979928003118883478672484221057698392266468565739676643392051201911712991419282435036388668847122079610949702740556370244455903340702184903665929404443172510844538081808378880313723472120718265960640132856072240394309650127333893231483014457161587490021887783810408810292194370274228045312279601159265834558277542355253495284940324924294058292219109342941870673897248264503595925190595562941262149113256027007189067058971529929516802484017233026459436668647918793313367130616338705331189832586659353097696538421074907349480492697429148946911611295459728041900709560771537823693831911918163774554455945799328830070745088183754836473419032485516227088737808942289045500020482887394043669840830280258166366820940984663586174768665646900666175949628219284771727506923476883989280359655058539584137328175574901646579328419638852391903098558937539887496396817690594196485733850358151943396648063523673422452588362964834381021364173686918995615353425209903816789924071104603620646924551966127138726214750143945066248729427867460569120929712890038717574409481806058605812032042920072753508461732440292076557781823738078011430621303068234332565572044084459840633198377330169725544384967878179235606416050863544544858998691932103681041052112831542406006750298413552879405711875007510560890016863228384406427181467401245444215625830214900815202100622998372031248495179721000371711610895138021384699408506575119802626736046381872076189891812141056320296624129532487000579185824649623581403701326373262900428313161885459094619560030770181272261068857266987841758420309618773236380671971570153606593171559642875693826207801297285404859982596418673376039664790155466739645223394758246621285169406561397954478948847722373617321568598325355700039228627001164613686298698253513621225731458553857984429197371031973110064131924228731427966129630652322829662976972127168486891233568585297456895524109073168352261368791279680617223572132202826244437575300926247023084212909127373476177977017314948528442778438087087317420933967819572238856744953333584828091193554105038627144613632452893240310401245120347993655874306495822071665639143163401018975069454802220376875775956891152003122227724362735471291231805674691226834738716356249728936651894282112337088687851585323793089259801007160944846608880695376271424539394112269312676382261374387830694987890937428523672082298318349542748702276156370351358292274243457820923737336710740143239682957922411732992596378208)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [422940675326189456904829611599183656567928883324139387823263237125,422944090069443702002502174742834531149617104607357421146761774093,422940876193385117767780761435038040682335471006425151195713553422,285340734747882974793614351,310731423892980920827298840,51628377773451141985966070518136330842267778729500145016030233,34388838684908397446171,6302382007352516171454999424620254942546482916051030819938,6302382017584856304783252888460052938212840161225483404388,51628500406017293132014185306304906313228857394602174434952296,2060180081139954184440602870894,6302292208672789058123712083278191237509932259133403087983,3464741532411204035957742917587977987908162012389999199266270211916916,6302292208673235105708748842417141068391861204065694172280,769322778040810837399612761359949504121734201762137209,2109704938332592719011907388538,6302292209403539773339335908610834095007261492191685428533,51628524925950331446432069860509466688430769080139918456309046,1383073048011961888322128712470796077581629,85080896432379053391773967959612081479,6302367041575749903017759434630465568301455376923354908089,15603949492863206758714166640405657360938779047421370256060120652044367692086647899632,316485695103988283893613106936488429735144874437483954291127009124018829860017446002385418441584577440606363692484095]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 845609668666620487794338983463203218093908559778897329254507096212621756791723487367287784786001843834672653010340492103501016924532364339880899440995013418393368031756060146321303922666616072046554449532559740263393749160783245924807671810330233284191947001447172241695076077417324682157792229589436859149238842397527968551143528525098063411248120742316619358119856599383065280885069616761668772658244657904922103776414564327530099982205855571598944236904811989360693757349496358600912503248032080171559226345586972698739684108141243123458388948699652325374608584536903615448881383179989221671889873478373409438282173872786966967810894525896161956250948008824948177936835924264718980730370069137141707158250518729772424389320015412368543393649516839513907256713280114857224531971362789772820405888719939701958839006298614772421476445270215127286775911598141249192104014742575143630101863948466335407568781128055362486608295805115142036874795045458249927477456480886975530946298238503434366233852279732220425725655470873415279186427325269614941495256536208892773704909765236716123090131622529396781969321626121429951078032140190953580974161150123674157443785634909435770814109440223569725381731807343905303276203043051195223622750946333555792256498587663254349344922116123347222438677528546184276664316877942430443096624344949157072464275495031764735904242918534695942772977793230969824923100497920393331508925763868765622677615913736853533826113119880607214852663578698300499066592850752483248630904940860914263864815012173898977828702462898973263752904791256560184953162744127429656224492994855801209720241475829900349417715450548307756496037572281089688113086454300622264555120709865300430933666154121012977927233291149866412830755834925650691479489100270166679409662202106104003476984831724334359014244596606379246589299566521616392771080522055007236911836421974788378863437525436543880838014075985020653259409530320689957449517814349846162829736457385028664957186444988868386414365986660610998924211924879682108607843550225412363542170489351985045858347831733144749348606477469731405306723563019039394756915152156475317844504408032626954230465647232452036844891411211977673659870139999086558448689155803823945664143423516920147693329097160552246886689826078471317494653554187034336334093709886647141332065605518785275739445815385740913283798283411249658253735326787101929109409994173448105561639729272038346576371393119605249033802188935274685399358039602361200815968883869259444700769461352273493125620359654652452348127184275227676570201011253972761483782572795839278469119053163539725291829507159480614254459010906123345285232783529820952855231325937016911338798085176792611324358187773166534934563042483544863488896499367318138792060640016523160716689326088729193267117218118540539647366309578357855446059929687842683533512546785880676522053530278042177542509375572031159628663249558128426278562174733260367623077904276365)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769331914254852283083222587235158793598703346962581154,422944692793911720271470198864194627828129566446697063432785413816,6302376021041809658632130051955366745100360337242714982075,3990495046408279101727639869421878373618154088152186344161684843447997,85080896432389933723465926091082090226,232516304045706362971893275492185970069887416772652777500451566093554093573880,422940675326108632210397314869357783352162084369824586746144147203,422939670401343702086743041956748605070394765601482768626716952329,20284826335856732030056890752550666,51628377683652095768259121995091688380361612572315466653943587,51629137924164120174148195744470874748384074399928330065200934,769322778040821729094784263901337198453740455714539304,28383000809648862791273242476517461629312301345522174715049849335134996269,51629088884304985588723407503392641008557865034848191661393710,310731423892980938812475183,310731423965091317998470960,310731423965038532850403121,6302382012835422254282709534013350965784407007338473375538,6302382012835243815626764160537789680699600200159883872051,6302337113678067963625488295585122595589882595342247970612,310731128745075759459649333,769322779200710956488152330177111748648384845059114806,299847992139194518105278263,37192905946661630953272,6302376029812648317966344487532016790651389383449603131193,769328260500758949179624839821668425008727327719212858,34979134528229899421499,20203696699860567391509100359108412,51629137969072777333748319807909680885464438467770170278332221,310731423965038532850403134,2495990593821332564853233469247,422945897874752474294302045495922066440178425461371070050038892352,51629137924162293475589179416950660587874525040450941228074817,2495973667679122206547114379074,422945697620587947544325642343527448874373824752818734020112074563,769333375756544064482895939151613634977881373002352453,4129911850349087022102288156486,304682366459228466641192775,304682366351142075584104264,93912765595274611001034140846866689658694518359881,769333010381080266637848284152668784949694794585524043,93912854798255403419804300282999464640571434256274,51628524925956544211314616863201752172734377420596634264192915,51628598503705822844434294321038458522571634872523559019661204,232516414473636391481804832589286947164147081053490032558341263521361234413463,232516414473636391481706749881881641771966053955663863047731806209284464625560,2436495720376259437045661648796,422939670401343702086743161750764080490752125378103420162262615968,6302304185313331575536410752432147676887837388807385040801,24340010744287881575528233089517474,696981373372537377202736574239068621424554,3464762923367724722664838543527249448106595883728613188838243831826349,3464762923367724743618022365625648759810684267764403009426416468936622,33832327020623619624602995055183791,6302367041576195950598143896140709432052245891865709037494,6302367041576195928818741156646989839299267464072958756792,51628990804599505003095591694143574086494706784622430680696817,2773102966348549275021396887538,28052054035352520917815324879495480596089658174598667565911865297147316223]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1545414136232281392128507434630320470948824943804480299759283403131976895858460722414839383845493070516193738502421671656089103239591717958269482049006327671607474221082369466898798545283561524071134817211166136054269047523682534158749013909909245852312470122218535795799994108464616429384153751643266040274238201431507274609197850096989061973321180753706278742969562360570406256909239797002581469268442147570555906798700973949482714394569569704343782990170006247671430696418146143404203111707359722766988944468879808083630387997329849516157232069543024403738772466329996638978681858685707900313782154547319553903253683913966115427371227591313364117142248945666958079540308785177739660527367949912199651574850437985051479748035518788143695233988175281945806854244109618475592522309458135849534068061313857375415254641949588529293193953517942187060132781215764796650827030388705575648504224492775907175082669726106855959422157496862377339251531341551566149277944615855920864837760524537696616693647635927497232211561062654840267372594501523005773522050417298789962551941306843672125717018493509357578541231121730897217641135959224109393462901480322799736783788262058745948703722345777183901128922249133418069533925370064310059656157585738762965499166896285463644622261072797916822093293751201462683177159454911048213412449067301698156288418430364763339760061845856716571770485896491783840220007614158033464069829411628657005584620189140396675927901608732140353484966851094025576722847694551632568626814280888553483252478678528114495326901722483364298258832072393294086215568221675642730633073400069246894095443046962353454619863725920508746807385276864454089082616666557679332974978230399924596538756673328766443209509818727926124685049177012812823453861613709300589623542948466897136270145218899513306056869691752767911797699047753786468628970786465569548451456724837570683991434026556441582560077927806797462186311262717861299918780323474453235331088505792462004543451766057344776423141291276973705278218492821484985421367041273887685374865371907420089453916518256019604307371317695765028988009273931467765644342496497178203063763812040763939415061291012473369511554368925095837806405814320817271983777058868436427149787249305250846386420997155480158403426417786102123924183629089512731704270626321152323489325003817462474404044841010127051342112993586657845260767220401928748768716921753310401800258715010393235499387764534597391487243334510624743470186248395200743401051787496997545725929003770521757080484226289634665119845797324404264758839741307978071559475164048246151057271913251782874718168528970392919789208036634471804677302194442722865040250092181211805494217654252242341991528744207918149707199003909837293166331346939643792202374914826309729280729460990016084299719743487241173020898177490623071041822592947699364099436473285546945668017463914273357846128001024004306780658514762853595937086692212599641390023603039477305928021484700256644947969571704239022906682218593893600341654388495161765532103303223264087115333)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [422939670229686242212179371707583021143716248396404548927038081131,769333010381080265973234177262249140671392917457127571,18580935525779334989997342729718101,93912587189313022837178646975727190167591475661290,6302292197711437471711318602916425964960081850462492346859,17971592004030896927042761969204462931271155471535328623057742714570516145936329001457,422944090069473635748331845344600971457017270390481865568232065522,769333742247159433199274647929934133877867059547654643,3464721778521589696200346981996760452796911761156314719076668847081972,28383270474943752188088841495135599945071548136084601662214742099413092860,28383391779893409709406449925199114629464047159485109872027249578861316607]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 725929889581440798675568977043605564292302549135562873396022129807771006039232647048482448307356897194335265744148567154874720014444391420034328931061005831141541361734978123716141266426880327969076579571592368650295147235692115084106579427481082128458350457102466935717721747539335074047138997986460526786646719854341771359921150732634081448095316491648724335142607849716969038351590988810741696647614878712382551084027758880676386871411008528995271982343279659788681849814355610536969301688961368299190013068224577059218278053602315889222249284967106867391984084783432966684112420078536959932183401597848405422510435306061826104965692201845274095791177222514285989445017867329528069640606293660788280314253270599072088058054876701221114139884425514506392768845633936542337508714339066862044883389664952013845719254091102202614232488254001022497942430987481748048415593770728094585050444164291853758117290103637709080569910134604175081239202569615164298868372652521019423063081542926332257653040838737415310458933690824228832453359091082266776422741853451624804500201420404692606499642846015135481575501730853470600032631096364076199864361048670222654205652546501526432912912978547421047179947049693550236504502980939098093788474173951446106155342840105489574352534263873670067831368449740470367034769116990982732058362396420310436681714867143680975812874847955061763456301046555763861554080162225034452693914228490392891127317276762241559203167870925971124441847004582917528122524960023538119737216089098087216543851328347527554715008818997163156475273070841008278752696223857924797279027654759271603051828898136433372584022515067871872172905100325628655238575619757502702207868362131607130978887983275222230034783871533216268212578559615825300777707020252253262451342390373860714701056784547951661971908701554305045872996187614086487268933070306932770044206391880363863481742484114454030973160522680956293752866727714879869622727729848181639710796455004974479689023273113406942760548448601602506907067101336594860494802580402130703014747689620043604686201563210026825448068972159414378966514664350476964968319498259612313903650865682962848044770524958150298128299905356068923089534147184703192415863214547251093274928519648225909675630009633992444714805425752865969852360399021166582092674466833306059713390605829303037636923964721767544470213373946182028448367794624011276675585063419846756910244099891237584221300325327943413515172524542203613228043353082176896135546027350801791776584480974908519579984428376282157089423855183383161193224312531952993035792208923447538737763500981398350545268784093316827491884065256956153463576071122638226246589174083826303214656966129646097173734076741166278307606426469701177627784702568120597330244570760255166988940793513372483258291025443034354798416581527677584549990090633019400808934318667923889130961)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93912810196765006114871996358314382990505617050122,769324241371256279223900810982591771313146650011027979,1241469718678251212529507054290117365942886,93911471950605933060287933844900256489208477043424,93911471977828522413963010921970225083749933959905,2476175087612057426159769209570,3763492480381246622294750415588,5709682301697815305945095982120036869661149929,422944692793911711867389742088930403717401344355147041644848532202,1350395305665283495510594019418558080535282,3464731657775965667507823336040826735173850471813251517648325900684021,422939670401322747075241157186257755510673395833795274636270684920,51629088884314120419982526629408036619753602378140304270084857,422939670229683246498663018469013595117862439394762732262109661946,49820793185950045498406238728193544294253886742899843072805630,51629088884306812465770071132040395614598760388622761577073407,232516745460875289789696360194633486905163276996647409617245177019999775017734,3464769508399159137604703940378350013585827122727651198815403984734984,51628377734539026133635637866770123904565564399546467466791690,769324241371256279223657461697145244055218259038751540,93911471928825867735334387768806359818586505005882,11463802725685047710115923851371221123792292839,1263254437762058349035416018315208904068075,26045809587341322315473140122046155199994710796441079010947919427681094715124977716204,3464767859680529517552826773120113074031948509602745179343047460047860,93911471945161415189424113427149870287554811448309,93911471928825867735225389807098533420239516781558,93911471977828522413834205919633832601004559748087,93911471928821880051535199907159026199190330854392,769322779602010005941130475222069649886298867806161913,6302292209038164331336844498796899846998383400496095218682,93911471928809916026017474689022711586179746024443,422940675326177484284041017691420184747613831775701676039502482428,51628549445876427985113250809057022814576696113924431422606333,6302292201365459288332450605077702996415523772231477808126,3464721778521736815774097385841687229427780259033219576416468638551039]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 4893093244310924825976848836678449460518443496146329048140289454326750949119752373084451978176976482419788648672624022886617842498121019982421419098992247763054963801251247139929313737759463140050220028666852817713679405513086045921434761393110563846226217471178711138350374125141972167783093002347120793767613488596860548559176607689599929153211043102460946909729039852418276170860006396875010766346201776443203814919813261461982300509117314067528757664182641446815058126325138564746014991586686714735580785710753683222632025266217503077897330207536401828204610437989767370017233675681806188824113609726140158021717184814707232554034629764056937089482163219305124913161071670844336251954477215178196740673378861195307813574360902288905518835876864641578370257710405619718650277752960226388216498126442015467393805881001607710522491753811420139383929937916806140177079132941491322809827068211049233232983261513108202488270955789741296499680269669632350196670363045229316213181855436563935611434987139286162088207742512513450311951140982065497812173715049177102239496661382657562497326090386960379783671361760421777795672851883615203220766876639995489625099290884534029026042368701612508479520274026198697534724999361092085356059409289597211987422874811791714419166021776054385966531347125033397387264575898149729761220763850745769226971479836434241242714031565611485864531280398149343096082969771447179249505174888299243969177299954440776498579328776729038749559166634537233041298558880860328794717788311867819301898654785923819737997335002525779025729224962193499856445286352032375989149324159554832883864456742644371602475860029997013164554877348786259776025794612147215919943549010825663975845476726731671158213302537035449742568514571969041652842951289677357987641135475408942751043860267970262768580912256064398492607642198345984032770357376611862330005995607504150984427839171082020014306555835363953213351692214285367587669162638542878723003448752772448223050089805382411646123030770896849277862294012231701229878970805393678693587722491839031282110732273659214724738072112197081691214063118741529328334854989013322236395202783345964669632950359168334694600903690595289589988082170350785040243415940994545837017876675538235177856283950612703511928414090583991783556409438313135014642400644781663071907596679706914160102304945805895737059381076512977515094166967954730629958228497421638447195163194990847236192135675636702377650142289926392223051695385955748040434147556870236392647097452494967848747917893968039126750236763432309845494943814407757726133149014313430689457999476488352366256047250304451537490668392937071181697079186907780366853485105158374453445380577652193147681999667839466852567896817389982791896204196739949743167931350063734798791975133864360623855360076522734566882768622845476638213091284775687635282573909359642593313616110226530365343226360711331316271897659912885416737738495075953943139484575110472848595475483256473701778192071846093497423651097560184)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [422939670597512110417458362514338879815234197083599979021337545728,51628377773457718877143976618495992160089454542290680481238017,769322779602010005941130524739671221301509863771130882,769322779735814477132314263588885530937400032807013382,28383324394838291790891536256878936108296576285480653767927133816593763335,51628721112328558175304030518244070159515167244419383251880983,769328260500758946520276293483511920022910938593020953,769333376871750107121875873276109128223199725894945818,33797732176027418020891,51628500406019120142865320126136399768484062384266913386515484,31436639010990706183197,2971192717808579287289579326499,51628377713584380363825111990466421410567818914503901391539236,20528116175999315512684530439212069,696982702843971594964000974377687752789030,93912497986332226686148014858258565913444533324839,769333375756544060493021154454062207369407913232616489,769322778487016320102224072932979653425879177768127531,422944894078047947956144946733824627671424862929127835661065178156,6302337113678067963625486834964429043555403847363558558765,6302337112216298494120987323166381628818039440358345985070,310731128745075742011345968,2268180606174235228270086081588,28383081740500710748224092057671222305737765923305567602362702199518055479,769322778040810820784262814054546607492072809446689848,769322778040810820784263140909403490611946440637729849,93911471928809913510543062663507846141402648857658,28383000793188191561625628061923177407811708209123973481395525155680078908,628634369274384351063064644955635862849351324500278112272721562686,422939669984403126860046788529801697962094836440900631740864416833,51628377683642959821739495774986465558795963394177379339258946,6302292197710322243864683650022817010909839458223486716995,2297839181092961383601331031110,2466197818247931342269441526856,51628990804588543160919994892648591070917252780409593510415455,769322778040941508488183823155720421616650772739443955,28383270460127380802702654726464588336618714615621775059060872652564385016,2193797852054552847539399654437913835151482204391290746033671764224309955937094905,11463802731668520802469995839799051831177301247,769322778040941508488265091502657383717864538712755456,28485069869609223146755,422939670401352681552802803024276912635648048065113540435031018756,3464731657776039245252717018228168312522521301458430340877803523591442,6302376029812648176408879848342387827373288354240483216662,769322778353168283463478483466030921513588320438766915,18824136266882447895700277127466310,51628377779436356432440966874005349363656604888630823364775252,3464757985848882818778581399314759985777263622342335608533221213392253,51629064364377062485282227596204084109956873056162113106398697,422945496140301280693038466435166741416493112413138824669116157423,422940876193355184021951090818649199836822344919331500245014990320,232516745730474759876412010772750660941003418540535278044479220654834334486009,1047162328700747181098643970727491401214148572363739685552284879452877035523583935139904671231]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 86664389028625898176132786501054674546715883391690890744929965291643441419393596892617095923414506038515220026624119222760416975507224430591318706023334518426687681229933797777763148282921180799716819123942980773308733332014095635663571705724921246205975601506082972111354694723892585460329550163710799268269203488255351099959602286501471058059961127446134585614100885781256941939445311016242532517433337046910789938699940403198438369157037395645602874647363551060597176937817203092070308780153110891726549001711160814224732269742826906405956787978677476248935965907036075932274804713351869680467442385450142567927252458729591229417476766207261683677337390464242410396893015309410060402219526079611103285171197996622756214649505453255179964707047000168950572711089739906056381935021608534292685724875122534376262961714164951737496715919102883322420102485391703988464379272139878556385162367195021049901812962078563016000407251062522682163389990005271225658008797981995598048845861791736322739278441286445586355571410240886934859231298879655406786314785313415028453178832793108618179769795992212732355474435314529336691709489589093930580040186379796114523242250653437970985337974223667107648274937269286759226578089313772477065381996228456092594229366556045531139826554398794408980652760000769484670809027474339697562327029426184247227693812653628714764482324191524088350364961736481058905471067407074129351285146524460479717212656874057753833020324581351994384787119964491464777694895155126210832469739699681451380348258103932904383949750482864931468667736416940657431937982090174244097703825466880789725956461093271795479207305455518217827323733215000467039425155698044366000230333909371675021511383532916417999825540294168833652228311414109636151435220449953991256874767013637481787289434357021706913708899006146238387255204967123364189155814169661224780408651372012875021160206366542168939479077154281330000192930247961081520691411447958546245293289594633290180614806893978196668397975004875272294232361442910185569109958353453267448146657514331916579594595199181344524498806230083594768057709474126197615749271936131114127931203223759949388848059432412545065759469320106142544280439072932129981767269033201865381738246330717184734965019438342355881725507834928060671374541498190226949536714741964608521476440556876348336528550769972044398039494716819297488068498538874261595030784447397829301134974233117788763273602127285957872527030481695182185397249171663535621056773000629518879308309002476978649927784333428065656239372160144537723498198477525079436678967710855972637475231382193964722155682028915938812337489511068692013781402797849401828403023971065117792749443508226419575146638801179369197551343150463136604176598449006602727140250963062586041368761385111273491614411294067603511708173153440541698671113024423913468076417320734080961755405420529295614012508438848468130178093075450346540790941595429599327776499701237559979327123578339497722520720115140127639499270905984612465257043445807145715203788001224193934844241853775935503790471425963357075805364032836214128640800749015244669197422458)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1399389981162695787999275911430955204530136]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 473 s31 19968 (Replay.Compact.unpack 473 19968 34556489806863720175596701920056136115948087940136701404907752901045531007736012557692076429001610370438997060260931028615051881935005506821497962671710075760933431674314103062152113028394499692911197195647606167383286116663964324945999878135590269478423281760675269853815052909672490198528233939079637714449808005297044650675239593099316191101330132266003764744696895753997884953415607541786705054973082728962778077478625124861844937930100915590839431437881775748535026238331296290411996948890811766675653550064424317056023862838299176240238050419554075688403664953775676672696599937604220582557401529974055244356991355695444537623359732231950364980639582131100076331274927314996514171991416165533857071273541621349211753423525542097491639164217748312210878864786942834976185091224253643866882165971719403448200888623052463247315865377754612729848994729637666771946230344673234943970193354014520931438158249070677246816750266663722943784519390143871886424372091979271099558017149667096384878820728722584168584919580617314674695545839432215387168054051533606109996377895589380878469253998769742649997074207742058614313843805514977385285421507501144863441582308815657477610110693718260984035004893237015556116247651437343622625230913577613281886653058144857534983049721538073849152152406736459952158478599638120314477188127341415002299222806736698082808431128444984004313481979541104639771726813195005076469780823018321631379047101105018467775715974955298441585993683748624971305855863507363906395420720799900329687539789706890558483856844572040642102435012092259209210482494986800071066699829065094251967935231606588839003942776471126228721475163856897173042357831170499034676745081657615338861388798744224575086393181244243020010502490958739468827086335592022601225275130958533071693148385812652867344446501650244329211491247087203969038741201138241536321733651898407149051206704474179465131576727017743907793653752981406309804071622891393593554663773345254349689321391876428265790713848690149538081673044081108194618280420642845042426794696529766406003804769582477690118303018161864855815372224232896654622063710089180546773528021293858876327001340410689622677378925365100769515567872401270915863733551283773399196566088681670855274909211549596140311242102736686332503313936401388604197235347996624395928130415936101029344329334021141487224822764836933471663341653440381301340562340985970599185856305104546108439475296318499405488341314363109075582871929238151663622332101113816248117930776249230881056503573116330646652329591042032890713875448234252850417578383998227582548709974651935393953322825628400384360728)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514304869776461101756759658598116922346643454672862890164224 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20440
  rw [show get s32 20440 = 231584178501592337514304869776461101756759658598116922346643454672862890164224 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have bit6 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337514304869776461101756759658598116922346643454672862890164224 : Nat).testBit i → i=29 ∨ i=45 ∨ i=52 ∨ i=58 ∨ i=64 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514304869776461101756759658598116922346643454672862890164224 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514304869776461101756759658598116922346643454672862890164224 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514304869776461101756759658598116922346643454672862890164224 : Nat).testBit i.val → i.val=29 ∨ i.val=45 ∨ i.val=52 ∨ i.val=58 ∨ i.val=64 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
