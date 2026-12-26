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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348965891))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 41232558546947)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 7527046286980775231620) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 88520417992841))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46730922074131) (leaf 46730922074117))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 47830433718291) (leaf 87421443301523)))) (.fork (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 13745439023113) (leaf 18143619751945)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 1302559)))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 88521357582479) (leaf 122606352326807))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218043535))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677861009) (leaf 8265006124671624773784)))) (.fork (.fork (leaf 8265006124671490523280) (.fork (leaf 28040164040707) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 98417499201667))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 125906229436579) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 56627600613411) (leaf 88859811120685952352403462)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 22542605918217))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 92919941079177) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444)) (.fork (leaf 130304812916909) (leaf 1433647)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 131403519221927)) (.fork (leaf 131403384971431) (leaf 131403384971407))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403384938639) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132503030800529) (leaf 132504104607889))) (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827363070096)) (.fork (leaf 133602945179827) (leaf 133603213615283))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 101716973625493) (leaf 134702859460773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953443865) (leaf 66524816023593))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 105016045559963) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 68723839311917) (leaf 106115557187765)) (.fork (leaf 139101174472891) (leaf 139100906021045))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216607263))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 9371810785588751483038)) (.fork (leaf 1581121) (leaf 96718788228421268288241712))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 141300197744829) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 7121298999747529801888)))) (.fork (.fork (leaf 1613893) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 44535120453701) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 114912724066449) (leaf 132505178546321)) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 63228026216531))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))))) (.fork (.fork (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 119311307530389) (leaf 117112149942421)))) (.fork (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725718556749) (leaf 139103053766869))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 69825498701855))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 128108474179749) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 8855486620552901755048)) (.fork (leaf 9150666052579047833768) (leaf 61030211084363)))) (.fork (.fork (leaf 59930564976683) (.fork (leaf 61030076801099) (leaf 67627415068747))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))))) (.fork (.fork (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 1974385))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363561)) (.fork (leaf 141303419363537) (leaf 141303419363505)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 8255332451) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260759))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956299993) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 136904835801273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768189) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104127525053) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985967) (leaf 141304358953199)))) (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808609))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))))) (.fork (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3547567)) (.fork (leaf 3195149) (leaf 3244301))))) (.fork (.fork (.fork (leaf 3227925) (.fork (leaf 3424537) (leaf 3522841))) (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (.fork (leaf 3457321) (leaf 3522857)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3211583) (leaf 3244351))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326271) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3490135) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3359091) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3441023))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119)))) (.fork (.fork (leaf 1138823) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 11275395112)) (.fork (leaf 12080701492) (leaf 12483354682))))) (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15033491552) (leaf 16644104312))) (.fork (.fork (leaf 16912539772) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 12080734260) (leaf 12483387450))) (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 16644137080) (leaf 16912572540))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 95667980976156))) (.fork (.fork (leaf 98966515908636) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476))) (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 92369580261406)))) (.fork (.fork (leaf 95668115193886) (.fork (leaf 102265185058846) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 102265856147496) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (leaf 125355600674856) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 116559910174766))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 102266661453876) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 138550948364346))))) (.fork (.fork (.fork (leaf 139650460008506) (.fork (leaf 15033172047) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),⟨(m.upC 16 0 [18, 24, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 2 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 30 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395867648,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151736094461963,151742536912908,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,362878838411282,433247582588947,433251877556244,332092513292310,340888606314519,464033908625432,340889143185433,464034445496346,112160656166939,367281180872732,376077273894941,499222576205854,376077810765855,393669996810272,499223113076769,499224186818594,57720213540,62015180837,62015639590,62013018151,178140481753129,230921334984746,459649822396459,477242008440876,512426380529709,442056560644142,477244156055599,512430675628080,477242006474801,398961164933269543421546547,58794086452,63089053749,55033827382,63089512503,63086891064,34536232497912903700538,178141555494971,239718501879868,204529832726589,459650896138302,486039175204927,521223547293760,450852653797441,521227842523202,521223545458755,21745864773,25503961159,29798928457,32174977212080062009418,208931102888011,477245766996044,490440443531341,543217001664590,477245765029967,490439906529360,472846644777041,490439904563282,543216462696531,208932176760916,490441517404245,486042933760086,486042931925079,490440980271192,490440978436185,481642737930330,34536448719079703908443,244119770468444,244119231500381,525629111111774,512434432610399,525628574109792,508035312357473,543222907768930,525628572143715,543220758188132,244120844341349,239722258862182,244120307208295,270509660278888,244120305373289,525630184984682,521231601340523,552018464051308,521231599505517,525629647851630,552019000922223,525629646016624,516831405510769,552017925083250,31947657331,33021399156,31410196597,33021464694,31947067511,31946543224,33020809337,3664450022650534889795930886266,66311590011,67385331836,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,274909317206158,274909316681871,257312835670160,547622564827281,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,266113761120411,266113760596124,279307900129437,560817778692254,547623101763743,547623101239456,547623100190881,560817239724196,543220758712485,543216463745190,279309511921831,560818852565160,556420267085993,560818315169962,560818314645675,560818313597100,552017925607597,552013630640302,3723878398533908715133967536304,33649887875507965694130,295012731564574974149791924,27451673835331179581623,295005647204103767823323322,311907879299243541086212284,23909610725211147210941,2416152767,10469216448,36780085442,38390698180,40538181830,44833149128,3490025674,37853958348,38390829262,41612054736,45907022034,402469848453331,411265941475540,398071264547029,398071264022742,411266478346455,402469311058136,402469310533849,411265404080346,411265403556059,391706724319651455163306204,31289353326164871090397,394124871286943072905269471,33945864629959086248160,191337842970849,200133935993058,186939257491683,200134472863972,472847183614181,481643276636390,468448598135015,472846644646120,481642737668329,235322603573482,222127925072107,508035851194604,516831944216813,503637265715438,516831405248751,25962752060549764190503219527389425,2525699939344351588937154498802,37635807919851809476855,93181881081063554290827707446968378520659747344634,257527913381994995692802302,2079965361398734984301899256064,276870726549865660946780418,110876397828,20203726429766389912307142815322378,295012141304800008190693643,114094936332,473913975381508598435877133,2476177510334555939557612818702,494455678061052546466844944,295012731600610359648588050,2060145022143449308805405741331,2476177510334592010144664064276,102822875413,116243075350,301056917940763964056211736,291385511383846930658562330,461828554846805749273661724,2545511824531299817781335724318,278084965896596592349352224,33650536567599694778657,31288614639056880046371,2387025268239992790898769662245,3268312835528038054057002471719,102286266665,113023684906,297423793991242605182685484,28042366043830084112686,229723062631056051436032303,301057360662582140735721779,102284431668,3773395991840173693419877044533,696981374102783336584288512231770890441014,15416443854579744614076152982016311,478750269027835068952154425,102285480251,3819501137640591677,295004909280271238586569025,308304126367774272855937347,2525627403204806843238224007492,113022505285,27747218134252147839303,3783299521305122794240196153672,470277161668759962972721484,67797605706495997883648211980384342352,24015571433298488652639064568369489,233350725533615477018628435,27009186215327559356756,105505788245,3723877189608053071708579172695,102823268696,461828407236833154376339801,3763492480381354750471275680090,111948763485,2466254643222392118589914288479,301056475002715806500065632,102286004582,37192671763905632932200,106577957225,111950074218,3525801946881099906468214346091,284130628156466261864092012,3525797111177821447951515521389,37634727005355653271918,301050276302176920407773553,37339687195366940021107,116242289012,203122561411852428332896629,295012731672674566863458678,308303240906033340366393720,101211345273,2079960525695456527984223687034,302259054529800367040696701,34536232493505190302079,2436495720376259463441191571840,2466273982050450724810612576641,36749283289814641971588,302259202175839138057359750,308303240906033336071000455,37634654943360616010121,114094805386,37192671561568915329420,302266581756288516842918285,29856974740725743986936139547644302,308312391481982579375968655,301058836456188620449812881,3773395991840173693417729036690,70456386216624323759461067773664432534,115170382231,2436495720376259463445487063448,297423351269384840449135002,461828554846790351815905692,301058541254246842370396575,297423793991242607867564451,101210689956,479958604479581744309408166,400169500385016218778800551,70457359891139638563532955323616924074,3733781910583005487027845075371,308312981777792938081489324,302259497341767518455140781,3783299521304960605267365433775,114097164721,37635771961429442105779,2047375332365407694500056957029573159162292,253228318989209752806616308309103350202,2436488466673677722497690833339,691534197451419366315262964140858274222526,1257898213499594034883698889153,195868859424670205243167170,227305210955793596409876931,276871759909884336914338245,3723878398533908723922275439047,3723878398533908688737902825929,295006385145928715806052811,2416692306967892101700038824396,3763492480676610742045980365261,2466271564641623431916009689550,2436495720376259463445486866895,2416744296976998106867177787856,2436488466673677724694029636050,102821302739,2466271570988042082564615311828,31289353326164871647701,32027223089113253712342,2069166696128345225447508863902661367042520,25962752096817538850997489246409178,111947452891,113021063644,3763492480381408776077034000861,36749337333016075899360,305885979580639835958940129,305885979562621034839183842,113020539363,3793203032468739777818263032292,302259497341767517918794213,109799772646,305892030166741407243735528,2416716485041508486718147039721,1822468994867658184605565194730,37339633152170875228652,24015403004543193405155310282772973,2436488466673677744486849548782,116241764847,295005647150034184015811056,36749283289818937463283,388084079850297972158829044,305893801864919384413311478,20528116213481033975518439001690616,3819512132756869625,34831632655246777520635,1328621887211119427156409596718410164474367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10271318621636512998653389787916276109311390599172732832097116060763406896635443090509185677326161360457189879513209046400431971221361148992749260792202603115175457608378217521324537912179489361865309757842337094322162484668305730095941555323954819904653694812709946248442886523875221856320215155174365914647526338776800185269056959311987386733631771970451867296205941333470707797614534713756808838578469958854249569582969083933950220757164833464286589188269573010772385632987145422073237214938812898578488235932520252444509750703694846390042711282494514054031600211905795731890308542942316521577676196126147697557876875486175359721556613556670520522444857034231662417169361902636537197880274741874132134877299000099783500800657108588735680659450878041384100326974106442874290814137630264384163543449829625237768012164149233690130258134961091997233513261150410730943971648024015642442177311865236917345846374138643495471444276829984805205391701845435492024565830593062402635819412949718820145314189339845602363430026011698076677885130909660821809962750192863817470473680115640887356205730321742072889484010117113057122686446069668360910189456781747893304443731809714348681193417564179657265510724117451109725887689004683718605792753410576770431130030627017460440702306817105503376832252734570219914426625945141276635112421832307361545567113839499211431011476601290611808418759472790782073172777792588295953720960010358214566644458314139255998912250841215643182169891597017661956538730015173815654075761511771052198771911750288110709699036210445064571227945764688149692539724746434739855700642159772534832824504718685863063397457548066318071447341536204841214437229176655640168906426240229667048977368694971160571097732277958879165632646042758162190391387714289265972685866336387028815129068625670157977972931312654497259572573836138972254036816676104293750134029438710421805002806303161746345546762033354269594551636621186895196301208266014696876494138856561268835271563982588276600200251020397593510106880438787921231366656593526204152210598711038566665114564194043317569667099250027131217673397008852934415722875955685484281101331786085788733109135967708749211565373816773950836499857919229685823491677188163850622943265157972282955170587492080013555830256338356291671876403333355745407371399199139542205852199869172906964071663425210685975059763068222157429305170424738489306549873183603533476558395472152193428904337562738142866580769225202985418270736033293785116123939940463775651499571624626331087184180947161563753949909561731762084450939964745872651426265178362297619150956823763626885741125644907559752297607558402248783963254701748159113317453914987372663779987759238865038337264730925326301864828800772855074028894281870909426249542452479706445459074849621007851979955536750439386976180181251692261020507922966529471707263893192089156816493861487075547082013553577650200482125865823747417398176737598497799780147520789933650470639850352228420304359452671699038786906181951471255654603330369748860884330005256105555098462986646034857566885709161786372593083235375832128692779977964284444078074011582042165204893671603601289432555821502596358274119514885353514597119546695324382231658030220687466153280846046863888182392350971373354901433768814731142670164755547759190756234114830789823147157283131929848351304416136801613363027510825864472035791477305558874894445338065270723469573473229550814641043072189791580129137473397221106903254861065992387966573249148859489735149510630225154912414629218067280576710141422213357097841187547630777961764380489904679182675701605727800535538939320738941939811094613080446380183604733208295144203232838480994856315327468225317656650588149212326593708293758809178145133210755759595589690943870990149546716003939592630388635904891949668024096689494236681802680246452544802539306399260792373435052283139262811276227332179064184299903912059602457811563108453752318916377352172364956356497763062266955147389775271305767734456652157083821494607034824980286825974139183104045498690079925015506034645776914308356913878076391775773219054614200432753540212749502469253572633502898839293005534543348627011503870296838584732120748565732474581977106549859057708396162713675427122003452441739809812883987528426549778021258897405026740112168380695987644177687860860068639278026695406189320958115842)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981373615926283982748220930853237166593,111949287938,2466271563903663596975080739331,285340734711801393967174149,287123632921345234632269049637967237640,301057360662648111433388553,2436545287220325404174139560458,30830530401702795198825277953577483,3723878399124258614864468775442,32470161148251430588948,1377629194593440915545604265296652741775893,25962752021863695096846731642180118,2047375332365407684828060050179816663683611,454574999821002989960434207,37192743583977506771494,299836625972093283296219687,696981374102783361978372380764608531010128,696978714916565614411619260651752140182126,114096771723,696981374021653712682104382214966485324436,696978714916565619247766071659951260045974,6302337110022217366123336329858688602664416874459063784429,2436495720376259463439580763118,19959772940113096557003625862894576,297423793991242611088888817,188614860271684261275112436,29856974733472189105270564448539637,36601258895891119215607,20284846164662158320711406885868538,23909718829193849738236,166172485690399667443894345174160053247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 255849362505078820709057099170796776755169006048718540945494644527931476659822305848465832052200314488143356417967534826560535148234907853432582024956352598345929155085471530395523220959315865027102125930962423575342948610419867416527945298983827790866824029108385157839280871050435801298177704485844833454029547224120296520972050624590193903212336972745348012126081593453458223098235132487607362982720736338686382906853253074831681019480961954848973502860730736063078543795832065157727684326524108545244426271166785452506201307060387150197829813750863903364732031903284610338015063839023049236520518326969646876091571329666857384259359256634150667757821344956527093124303627573189130264115273110755850411725295497870837153673182813639085544428626670556962352173044534553320671181858060836326184467567900831018790000843492008000814990708976241176077828943630041841087526121507811082925121050888454166774545148368796028311141352629324759670591502319924950122121651872081596020473927870682216044377973023211082693872470871063189479221211021509377855581815008702012578996182144046402346357955963726167356999262937265016374199228057777444831508153845674112280710801756023907859319192030897400158548747658899306203478182152834133635773529801961670837492352299359498152359529119130018106971617257274619182277930186356800368613020868529398907219168748247783028270000784971856909529808152458563996803273198018482766458184598985857830333602904719217274213234875451630505122594132963251276990309232031828688058536993572549706274955304974947152113933718326169219587593453083180190795169915292582605154581764402105127761335593155099166345197021991409146361642163921649391691246739252358243638197143331123138798359908514238626058442588696186701520163143917139488492075803367717932734569748686220098434935837518036698840335167110926826510531039179367693408298857321287445973309726276298400955771055421622032821987730663200920672074865180770953158391429056294737663471078311855972477590339340383303098812974075044310648703047826392662411556720075588455134331105344149880036599158519041238001131827820129004783967147640526386037885421933036656538428900815412989812188863310043240523639980359745190972833633635168653705632364089583455161547635908821711375445647535038841678792432300285838666259069985015653668916473220161755170495643800650994456417942221811129905958616517918150166373002875981590162022390858153772301890272417571810204795625767422196115944206743684309001881816743789604977244302957725447303707664843402781331464585738287091406802844339138106534016939082940012743681476263700307678804883342639049821305843365466354109094977821587152002230177282606614044737954994564668111709739694468204572351019866149808071067999177534135722521362594728250069292772114080452812314247617170413374166415625760698378238916745913532446302663522652733648063228327322107546514205272524434159632367384664640030525032527221319676670225221899545695852064645622135683516649339494692545992694358162672646780195096629739782)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33059484033738884518913,4540129834176254984,23909772878986988360713,32321614270791040504843,304676756469138290944414732,270822406301289403860784141,2416686261896018120985289528334,2436488466673677744489534002191,304672329250560597161808912,37191554706249824998418,34240472037204135482388,3773395996563116707419159270421,3763492480676610709047746139158,32026394321216353145880,459410703171527897864082458,276870726549887653323346974,680637185043761743939122031412482794525727,304684728561435151883965472,33060384698677232178210,15659872394787220599591808007345192,85080734133502650030519274997690799145,5709671416650001142840272022768066078206071850,2466254643221347166923028042795,2515784337298990773598057010221,2515783127635229215281160000558,2377133843235266624492458087471,763345969816072636750460579405560824374255372064396336,308312538371242875119604785,278084522940441686430323762,2218658173032152608243228480563,2387030109256473946003744887860,2466258271770738283597288838197,2515764992124405432535915303990,2278072040624018564600384328759,2387030107042054009225672004666,391706724409732243803739195,2466254643222373994235138282557,3763492480381408751883483223103,30108185147923100734529,32173968282603196322882,32174472685761461818435,33945143970446965806148,34535439789602838221893,34535655962384952005702,31583672463447323907143,36750039967126250624072,31436639013189729227849,442485446296811935570007114,324003335781555780356019275,355439244482743809409619020,423138205676134613663028301,20203726411630140552030784188191823,253902021312832249476518992,297422908529495076428682321,308303240906033340366492754,279289906697023172663088211,297423793973223807016080469,35049271596843900279592537636475990,493256788495342665231176791,493257378863210619048629336,4090301396164705704361229620314,4248752881947676631531862561884,113023030365,105503954014,475112864947218479671546976,475123491568991181428036706,106578547811,106579530852,109800559717,282920816586768161509872742,282920816586768159362389095,282920816586768155604292712,282920816586783554941097065,282920816586768157751776362,282920816586768158288647275,282920816586801147127141484,282920816586768156141163629,2317687329479345213251196425327,2317687329479237126858528920688,2456355958758781233551977092209,2495970040015913402349822809202,2317687329478804772491765748851,34536232493501968684148,30255578934535570723957,34682797512225863111798,25680714368654209062009,23319495072034088424572,25680678313468911031423,32470161148247404024961,1198451700629332496592531133573,2505892906980683546669371757702,2416677798529620899475105158280,295012731564541987458782345,24795342688717003560085,20852704107499319129676703869441174,98525484206,160190553972032906426717360315836929206,93181881081058901749324779885971109459354891195710,2099742175634949512620741104960,308303093296032159240262980,388084079742198385351595391,1904772657233211453558976221715526650217643068251508271359778168920932980911641997,2476148492572930182314990343601,6130724549672256843581715809753715005520148665407439246777,6130724549672256843583045605805540971167183810045445805508,2416735833167861145145346495976,1904778086644096694926727489816502537937991765494411462930601974346079074469680634,2525695107773648276458404779515,6253324199153043715372595002687878550383849888271871907325,93181881081063554290827703815467796540782906578431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 421504563146605207376466568065341175908699004221455390666126636497354433066263484626684981598088197551529751429846351919648838563941970076639679867079117073268943408151840293991910318338603700409049815755312084228508598775368034815504995978283515492597445068767436742014460183489461622682151930158590349633331956435963949491524803003952870097944617074059651724463256343607687141071119821312551757877073917125646845224974886239248030530063365601628998197533087806354732531945407995431904822716191090602384560101519151940954744324310710146812855104122084850816125470594912655151759112383516421774772812043075232799823281904150647923186292397335372578591724215743815098722499649868818834129745994177281479203875770769904626826003214688027082839579128938553103525271430711940735963722702995951992113267338539234719041890801980819651988505292217876552231929746944380056293076506310673044014723409610215062157064846883190443406959064534705041918336399151721750801357751049211440890793620620271039726074803237294633627467381285554397409418948645886285062696750452326976592671843858845195406717590319072261176277393236128173589432751218876691766403216156414923690724806748511631703259131921992715513083975421094924704467014100607365003266617812994193136594633819661538492554211388363075923890880469710314925940759173556125901856138575109598660832373472948313021677616021559703904445310845357606663312703135299326048677910422144250990749048830765239505187949065971738087050467583311334919780128436030339040244762292762926907697617739649769067215195988562137125358955834782945874618173834278400749810226193462244117420943329934892072759364214612494494081220005497425401054191794605120702067825106784169816868657639018788298438565048071367456096175220541687972615527354153971983307780715350463365250220074692657672747918192795777405986831643662101556938462059951689821120502566819056637858961921253296678929826653427049374544094760911773743422699141263278343835104966049720871658004833902151070796078678902078317734793792973541254784671926152373334778441788400809128969067417638393481666974262015887129011121554570338582428668621899467534605206667027710185970569614829406493975384324120512944864346499210887746678720743466651587787062760406594335907748927952899634319518706624982985675105389266251280620783035380364192890532454884570632012893774589173465708473647867964612414152885439738961180793965230593582314239218181253804585381039854446725555569893565524109835495226475363485988677650701663397654386266761044357677361982390300074637683846843072799966984139397145534372632205692530229319328881644566944949917549027694107995698285948412364337062502911823649872249007187259684559744366402279999955191315412128354536125589333315652672575596172139643472589568089276804234484772544994197840095955064084995089276249389533038756167570511935935212678307902242962316932543632258807754355435545613301362710558136985840649822290913331023243302640502905514916634861854341713925500477268120858924940690336235176681817096594674080024105161071745062449913372232031452282780260756190511342158723010087281480876455663289401410290197130905940379503666750286404753089966516538554501389277261853476103601858821409623355972071907990532710567514931724065410465951771122658421239144752976558202638207170818268627736990218199327839240950)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416739461273719756116578145814,1312287004127529658985087727291440072627784,34240472021809630516810,2317670402008627025684533745227,20447046011897116604632826269275727,308312981777792936201655888,252573927969500865359264574892102456955,504140958497269177328211584,2525699944067294602927847085724,37192960029468036306592,167502525477800362327216208234809530036,224878650363464795152619189,155537688445777277235920120474265065143,28383324403065613710268977608018020543718979532052060117753410524013270755,302267467019820483630143210,302267467019816075650635503,1377629194593401295419422526826369738512115,28383324403065613710242038478329666114343357107377084516584987876169488202,2416739461273719753907621893986,5709671412662073875523515135925491547635226480,27156778182317086840707,268409573888093161519683462,51628966326580873483675478861862396040684194447170355115988989,229723062631075843718977534,1881891329073773311748234582015]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7725857711078293594667898481975295952680253760873644613746272771335333366001550628883740563355558082189392490461796270630625278778108398962144881456915504706743916790336829401006687516612267448967318815822750221288797464139825964752077565616843304635245786068900712230511867289456482465988745741849841598532670816135676427050370099854867087427983832743766960415612037225420060469745059036068188160398773048532893401741481448938094351930734206009666569245682030852382689179166670354260178232894941602871939641771209869819106411177689533349174466146917523024787933379997028823773532000199692159241494943897984487587948608232939709077479952067898095337871710046346162667648796060793672813775931886181592152990891012473709026532198706140470490623085643374298416640972727677935253777495537105276548117448680030918299546778682131025266493915649402468105691532957545930008105491382524467855091424238733036255919161265826007079694468827001964421874128466963945406479492812842163448029734582756392966851611539640377555842525073082424198106055396998624801416974604975507023619518327114589434431315960924128525593508132119779719654599643248911951380241899419247646730694566721283508878746439994749201728849452037654967579161922157612650023100399358388915257975607578539400220141075153768984139272320469258497080990954493360637222473212713348548091527933621389741669989266099650659986061419849704875252710275791648061382474713659955749895108125648629716462709926208034388060040351013369686687845244293094529128151718528206780615477209542341782550627509375987854148436127523003339569711828465301378406265322655472540208959012794919378375069978713188471983410574175470373397520584065512297357566597633974488288729444214621248799039056846460452490381254973174116295669119077469706794602661457302056796592199305274559436920310340792955144927078571713688131951485268975474398973497786552765991471416843313896346575839922029336048550164877766220685409914058608370030114571609930787621368578551233287885287534681398890594780483568913773663092993735781361002530474254633544815134732967692763627758995249293552178869519873307114704666310190854637426355580599495984331987714589854895504602991147026095920768689719051595329390531299010568427253895990823454709454463220940495453167782730710750147803434574547260914742315883099068977456753600835598137496070375898187900138608462959796825271983713923543173562328425972336720877464616349389720045492929944405679580627613639786985361391015749340305519948819940514770154813727614649260610174656241921931418306284064211092424120976401060321543778978535639141641004799540523474653736717155594723353795776923449177793960001365520173164003320402480800127581437393460398292714798107790384362528282242314785034234148104996959017333368526547443715483345090849628588306554932291888917992897447593896093369677449566646915387017747786416361210866461220316974442511661528444090093384391380720966229370851185713817700153332782356484003225305824905448474418761806612244644165047394796065182)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [155536227646769579642156153874609477642,308313128739110827594749964,308312391481982578569746448,2436525944407211570107343935507,264782796933714012697237525,308303831273901288814614550,34978161647371867461656,2436488466673677744489534298145,270826835087190140470204478,166173297343346817027320409715485775954,696981374102783355927101626065837685741811,297428516934256593191147766,28883389355890008650011861386041592,3723878398533656513547049146618,31583672470044662274299,304682365432396758633715964,279289906678997778231400702,299846662153940440689711359,2218658173474874466012257720576,1812561850579875405708351379718,32173968282603196487943,34535493832798366832904,36306615475246240864522,305890702469599640033040651,2268127411667122595333709863180,357857391305911442713319694,10223433859156517706547049635322128,2307797108824511213115429230866,2218658173031143797527308802323,158193547872934926567741785543650711829,37045314008291889781015,32911838036754411624731,15172846946064592977805315045988647,1285060426603059688524797302272658282256683,298634195532309352269355309,34831632655242214119727,2436495720228595419067758450992,3179184781248089192591434488113,18661936393038280880805719147682098,691536856150918650112532729344155108448585,1372184672503439754331684607323863545420108,20447154954256206821151155791468879,28042438110221288937809,295009779833293012843764050,37192905966481298561364,259947093583189105867266390,1361285005047542411262503788263600477313367,2218654543006877775699351738713,29856974740725743986936139279145306,10348711021246370510237513185334371796296538462,301058541308287839143500128,28883300220580402643788181124979041,307090477604956506113710436,229723062631075845329590629,34093618750726335109479,1782829525577892162237975370088,2436487257009826217531498338667,4143813095423580524,20284687688992545070144558971296109,461828407020607583086942574,25962752060549764298589608973474159,273244834714925284021344624,301057360770741099560049009,763345969905319179669075042075545072435882919665211764,168167626213903181131345639724951935351,85080734004727866412416634278225385849,696981372966780223431342817348940668377467,3423140386208717182,15416493386690639870343116580034946,1911609144161998110052523809163,17525824341162468728607610947967374,261155133526676654541412752,222466703393909317098969490,2386999880797222384549306309012,233349840089919731243096469,51628721100354108056401825509019109410667891674063679995648406,1252378029524051289406861063022208422386074,34241282748907394603420,67798741600669224645452894423341996446,3763492480676610709049088317855,3723877189608053051911195859361,36602447894566155884964,2357317124706043034587751717285,275659882106665202764093863,270822407868612443466766760,270830820106540948193810858,24352620850743750105515,19797493857452180447155474391046574,28485195987994196285871,36749337333015270103472,2515764992124333247398260119985,28558900518836120726619945607928242,305895129976429699126925747,1604558906218305766707298179509,2060145022143431281212756728246,305885979526585640750291383,308303093296051953671117240,23909790886787887798713,276876482852898334854224314,2505873560773170629250093291963,1355848464654430051045276923774328571304381,93912587309125650587803057245096615294962810886591,305886127208576212903270848,2307798317750835230902869432769,2476177510334501924960393042370,37635789863667294771654,9991866436278837767995297776654282891295857096,36306507388855183972810,297423794045288006176938443,2476149696628070683185024571853,34979170576848733149646,166173459780896683008791194393155672527,2476144861367676229619079420368,1742394604828461926028754881976698865064401,2466258269556318346819215956435,2436525943521749829172438276564,165508034337998357992674528516778105304,301057360662648111432374745,5040545601560716992998840440027482803316922842,305893063778893483495561692,11374665109683054191172296659580988846609668576,296215310875440560202357219,295005647204103770776639972,295010370201167567222086117,166172485720110228386743467371007908328,17687865733289146659803410784459242,36749301299813494135276,257528356446190115056556525,10385831803406085208803622436248046,3723878398533872664338930375152,67797524626382444011397843746247809522,203122561970193216125671924,3723878398533818623342425709045,1328619227943772032709028129534087638424054,2436545286334863663240038783479,34978125583382422362616,19959713518990767974763075358464505,1328614575402279006251232184760380370590202,307104349142302925967628795,2525695103493445145635467237884,217629079942488143663766013,308312833285020260097530366,270822407382285270320552447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 510058990816815159662917918569422699334658202110036011936059587786974009558259510993387085772823430899013720549420206590038291000043627965666776660653287739580859625338775035560659660869486880018891835516796129522304669239106460565601736753863214813746521852284779082805094513673195071692800208583315806041303230322166052114956470157648430344827281673734165712825158125551157047097219467775045562060586789952810268487492975072160686729461583077893011235332849055500159294481497027807222402804755971557773228390020876390950020486873145836829646099156491428832294632975919872450595066037649214001750980811762124269873767751176531587704012435398969942009204196077219092304454150270763160708414378372176093789779120662507763838570998587595029561617873335875059368562670520950926405180032090982107831227755640365935899541513210544999264526586848314271016961248026072571979417755605422875878776865602738582784144599561727443800838398162383590326449375870927844591398460613114468345800193724887237409947220888012394211849303030290028046517600499447240097944995705820475901955568830496226040206829103125421696300327866796156835326752125439116652210096575304213937239158551440543227833276048994943381864227013886433824873011543281007492551473905530011982476017944939688894055926521615913380773948021558314037292472966393721560864181261518715962117809626787801128787495991084797391109580206909957740465652915855086022494637545342642486104589126120652963097297784888173614028795881283583294418107975959709982146244633828660383266539283072186655760995858639051251783434914340814114798817232359182468220589848664854934969889627802876446543835566926974796738666672634317060383487254397858121947989653631418195631978869634879492190861412920206683512392794592313235188355146721722881654704225862859545298628751669625545412922216928985095324960917097237586457694882552683115692295117412504424465070384288435926112464555467645903274157300911996421015461149789223433195563447606057798465759936032215675480639412666273061687218398070652523946637097527981123979475030966209072953323845578078519539393808284802180583374472894598007830856682909327490587085911920670260552207534567335128811162708642691134278593331219382756290347257715378035521033469533880165206669595601540083816144562190388944592930018501905932236617704833082610748176164131526195600732936668419084228750648279710930711747186735554596691872221266998106915206474007884363003790070344613184819517668132217505440389269371889021791868969209846536977049950129143274435417809762833471378724724932135252736557964624389492911215090027489661296808223389763651841614099139274259674533213025783028903710027509990400369293618236556523149693850879971333021704541175841586418709180745107641029731273103153941559737136513331835731655264667465201907203600758593466138486651472731040331205483219290837296416928869442331080139676129342173392707977674444952848592695957613271402609998962911360778437222080936488741734501041119372641578882832219071666750145376243303079733951004205293651794069558800947586362518069415228119170013241989248504117375027055219152143189865256211460626207497721677356273429879021246098597001452973981298934977883840319729558177245934358781257522382320251207604343548893976087707866247013682458464240575554736403425227705667712129949568407230455462726468331020021237804448251187431070861337828830054382053379455845679998888935122936381605527543615805433975505037372839690942)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [270830672082147016885279232,228514579046818043831130628,1911609144309572031850236910089,196735561181581219042491285537764317727,3723878398533818590357076351560,92085665541178271096375963128103974438472147409481,33797822254624552360530,276871759909884328860097107,20284826335851861729320266833140308,310731128745110952420088405,37634654943364911503958,32616690140372225661528,37192960029470452226650,35422018535405181606492,290177469963009358474123873,37488324131594596031077,221259843537527143557634663,4594082886394813032,3927605124642085481,33649113238778796218988,31436639006588096060015,37340461887071689808496,36750039923142027221620,47815762257045511871094,37634745028553745963639,276876482798848542256011896,295004614078322860752018041,276871021877967608932833914,233350725605710460357810811,6302334118695569831103738465456434254231920370369101175420,459410555597559907776633469,259946208121428378947197570,279289021235282238562310787,264782796915679820830972548,1267801733813949090692437678725,2436495720228649453464509323910,3525804362961725590651708676743,2486073775323033812326495165064,3525793483957514632296224037513,1881896165367509749794790808202,162181069680248262223097648416061004427,132938216022349793812399602693749742222,1388520223446579364867597892090959426886296,85080409535713575534448336886492699290,85080409535713576568276696927619390108,83085512698250258351621328679371315870,166173297363152648434486575964558793376,11463938880508502269018927886364332921744923297,1328590646215161207247715620122427906005666,28485141944798668987056,305890702577699229794441905,15416443847322498311695915800861363,691534197289090749127813928426111381805750,37339633152170874706617,276871612173769171545463482,2773168248785530329362929556155,19797493857452180447151076344535747,2505877188731220968510434712261,2505820363018980637599341615814,25962752021863399948941552289356487,126291832525737594824721750283992832715,1355827192138164516632391992363336887835340,16552139934422512410727821809162958,430393531643407235837729489,297424236695074984881855188,2476177510334213606610425715414,168165922333026845865805284415063857886,1822466577016127052733388954335,144236167139355567821764193569286789858,680641838234351290371258073467804696746724,268410017024282097609382631,299840169314225702336862953,11374665109683054191172297397450751794991733482,285340734711847580704873195,299849025319003227543575276,1388516896968739030321044711732955412306675,2030464684493664487332731296501,276871169560024181851691766,165508034357877941549259241934612732663,295005647258153567937764088,37634727007558166059769,299840169602456078488574715,34481364113432920647118142201961217,196734749796073853808509927370574142210,25680894418060366617348,23319422911065019685638,163512407106055497606972960848680131335,20203696714369596246749858442812170,297422760703314519340653326,2466199027616472814692344634127,165508845664166816708965192033545100049,1388511583788788598091681290216610053626646,2525699947904541684425098730263,276871169560024183193869080,165507790830266260795410344103956585244,147559723886830423445301504747802336029,305892768649057669907094302,253902021709162212166834978,36601366995458328402727,36602375751210209680169,301050571432061099081243434,301049538324314381729176363,284129004662733820374686511,3723878398533872686337485445937,3644650234838854613822638234420,34683914569881133914933,2218579583702166693220635777850,305892768649057673128713019,20528254874854692134255525893118780,297424236767143569740569405,233349692191672781339007808,1339503611224640976504080513083081382501186,849412585440368900802466848523251121003332,3892272080959114297225393609541,3852657999701982128428621634374,4040824896299801541337764731719,3921982652528405034947448806216,3892272091585555908349869824841,849415244220879029128342661379044401093451,849412585359288787248594418033022122203981,6958513139126598181903083223097701277492255566,295009779797226828402891600,165508845783010271029999256279255358290,24015492194255641885658020816919379,305886717522460378378935124,1198462580961709028253224442710,227304768017763045266856791,28558900526089675608296524681812825,297423351251339651318586203,2416686261453242200233012403036,19878583880573357099700322149079906,3218832699587867427680270031715,1257883702847407272653900192612,165508682988885309616833583907001473898,191033302783254999914650475,2466273990020326920764349258604,1822468994720084232015351913326,1312271049091154754894178213048485594143600,37193104116044648717171,257528946742000473761553268,1208826539343171935518875293334841816456053,31436566948994058132344,301057360662522765765614457,165508034338052759654557145047929592699,4960886911180758387780826252750279321341454078734091549087745460870017,11107110601842649133228726528562133847828732805,308312833789489389597858694,37635645818847963880327,2466261898547962999687217290122,37193103907133142899596,33059303885337755949967,3763492480381408787072150281104,696967412583883564673603673563082477542289,4169488446050004713983294708626,24096770406034376672897843399367574,7449145875023738987270514513097341836148743064,1034566075889628501795970673167860230921117,304685907621590061551491999,217631442692999842339888032,304674101705382887438457762,169496042437884194769226519765201066920,1034583358044182888875039205315205367995305,3525793483219698919139366247341,11107023490220844523708526930742678531662027696,156867727846897155285223456461086923700,36749301304219057396661,20203617472900190184652652403366840,299841054757941240663940026,299836627539363550102166460,299838398498852220257049533,20122260003954167528436735651093439,301050276284162521898294208,297422908529473087269968833,31436548934595548847043,11330134404665263943788418934530526247193025476,2456268906358843221427883908038,88063681319883716211778064661058449545433199811528,763345238931160908755139966327694711092182888653659093,6228816243121226863909629223116287410403103902066188360668,270825949499359412725259229,252571494337902819915676777259990653919,304685907909820437703203809,1634276720863646549063301471202,2436488466673281339729984232420,10304702164983951516895837552581605,3486222926243858164775181655027,528238301330901232846519126872125118395405420268477528930356435960,257528356446190115055901689,11330079953501054794787880914543494059533409276,302259054529800367040470013,297423793973223808626891774,2436487257452710224681006767103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14507060044577253455333180530923686170842549381099888835619489711821666018083550671435066993922794706355085107114066415665399500920077776234290669231511325812264445859498386853098929126420052333473809176286098141265661577069631782385682902444045960418484864755967156490592499006941992702242177069757858927443883025977763632437690694078914057955404496257023848839393308366674145542320207322717226003663487061021972636543508541587631460937471715034831332391525282940445488365633032808056259043578441531682357424838179975967549737390918745860928869333112850692824262831979473829806692741067337222680772667416986254206857957785946397597259165000912632850365550030466987933199291301345729860979529071488163630677037862108168548443726263321532505500099896285982581945053430515198309566446112343780805713989537425385464964430089019329484896621493388691766216388104372222822330582591361426703799601200354635500221644856113613425560748312332794339387198188734299561081626350197841736938343458504536620551288066505448311927370230775340098539815425422141269314257406545646030395241522426266134218157077864235523509145093763117089747649705807097944714369906597139997308426008515480898588061874831371154691179442953105931877745681056930273893974241054612749258036271419920339643290166556582364926116812180559370745621219346467783146752928578896777489656059320769053876960390757815466481998352876890156254200644973943075719520576906551306841315116108689263820108319069573082738897826333617453922281659678568705896670820887471310296490775229419359507941897087627860534331775796102491162003495189516865084039288110387359951574187425423119494220982485113149289712734612179434372837781835868616806181191326276417071818437531012532685274221676355005322515221573990454192378316359629675092850244066800520426055806573105055301614611648313605866981013132609951899597488440836563364359623503291968557907181169224767012854149438614942024943423130790309019909396126272060826752490298427104983110736929660795126622095085597614323716203288022414087794715366237545884928849129070180485801374082419825689369564445900123526863188594897613046423154849159295113542216670008043478771268908261056704430511298661404969058672965421486601383870515566639082712505272949344627179576405079886646940756238098732301596473778101108398279560899637788591371208316923799977717270766043383403254598008589464597370582806136495206321357242698618329796637930382282435504437132632041829488019846613528322883373980980592479131085297091919740431624344252983073220217369465296045770497138095557655757955732764896097938806977205329776794951042784210305716865142593552414682667793849038050122195579397739240913252463156259495157921097389738704533088710182230542413185474420101887510317493806206538729344509749345265733360138735104734444819939903946727542167836535639160246330684510778470840775518866408938517856096493007170811561734148330857060137159219152300257206006328280195113868547253189700435982914116848485574742176585648037449790692682675593025265027970686838328133529706834454928937640582942106641680712952668729578740509709249042414635578653318881913739869233009838154858527921649148977485441803425755357498389280532129794025064737779933701795617524343578690645533520871447239947305469336910947593056736049177858785104590309502253318284382776590880993968317211144829033083355470980835835600747428031039700906557644578143769777851087523099968859422028322613606359264462085541384945788977304757953884485611499041332096264267199992368317786482419537029580414939324225863969937030791971509169368973628397119836408902853953152661221586949719814820123539095292167725513076095613371835947880721479352390106526086744660332621263737561094571685139628511931143774756616614689677876535973252435148861)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297422760919513692418055168,31338430794094410944875973737767286659651998662396132132264967,28485141944798668758029,31731696813386354170894,37340155633507915406351,27747164064665387047952,37339687186570310458385,28485069849815329578002,36750166096499361029139,151133585719689195734473748,126290453183125249271235546273071111189,20203587747835236895483435999435799,20203617472906831012519182473239576,425564321925098646422985753,2931588309728621241824291494939,169496042942964940166221211497315310620,10385792179652536075982462998846493,9817805478960702433045069677337630,1399406600569848070265815528536964422573087,20203696703488673520364641367890976,9817716331555491848114816317955106,2466261898843615266239899638820,165506167970094456809701021045717081126,19797543378680824523145540501347372,2466237717670549623838492695598,308311063262366074879843377,270822407310218864888683576,301058835699517911549025337,2476177510334555939558418127930,33060384707480843721787,308312391463996776758844476,169496691425450936770802743695002704957,301051014171944261736045636,224884996043419553899519047,2377133843234257802782764309576,20446778557612594255219891671800906,17769500489930573759258854502374476,1911609144309572031849968475213,276871759909884330202274899,304684285605361614123310174,295005647204103772118817894,295005056854223827994549352,259947093583189105867463850,166173459780896683451999504693614681263,1372146124404754448302574346879327861644475,754345309395400682593977508552512076391634971374558407,222469359995307095705197768,980108931290323318917021862390945226202313,295006385127916516320353482,30911660040108546434440618560199883,760343313363881092436545800578670798606574533475179740,2416686261896018120989047168260,1904776275956963842573045540314158334834508886812019745822650442371667570549726494,6302331123711510738959606007710241265626127324804929166823,92815345869614391166580439444587842927812330528233,20203617472901961162155721067732458,2525699947904505627032187018731,15416493386689754300513593473179118,301049538378357577257623023,418008178214596991087177900111812861705399491506178852943167364607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7882758464585454917136911737848971369425659743968213572271612185186422678508065186874304801753709892707579703359357028382131724858749631225669148080443584737517856503150278132591430470690723286303099767975580774805625924594249141404005294727807684647970602891461148564828650968998127224252061124024286495527894279757184685510524811807767710604677416618015123494311330613257268679925488174959705749599825090010990321170409983660807958855165741274335194567872968018113060230790682794864785278418903928345833844821997715102341585291821532192043407471898899268041103588730614030170549214869754827663759248309321971846342077197170311429185725778117632896030239335237017147907404673286014788606743121947083502520727250813562235485723217141225853781369169552820256295704625503023773755162287189796033119547705614337759752487096524444748234158533064121121961588211057532005725291237685296700960310883710681666076290993015684170626521244348674922383444784253187012356635031672310249164325679649661029449858118545372110203156185508082669125856937865336936747282550400934387898769386716710680232030443057898431589157642919626912710234650290150157515697987509004684607206368791948999586429338641676589530250879239610012296088895091594427029174047573403132443375473637583296852801768350566851209143372494946353389705647975513486759825073160232059779216874294577757236491023615080328580189791568621426449911714837583307019559146169772903854126417147842060217434158474116431864092498167335287688492610572390151276620851336213554877022596701744398977817437087308441098558622178862483282819660163475052156524406503094230613667284570128709722865119131822782188911139883615243008233117698263004902122202568058934676693919772714076944498220589810604333183596274584414148747535441591599707483569061862303552076969384732940607239833853214223172662996524850484312437051436394827522603261326921012134756626944076923697329229043141443466199314033680776113571449444347521633558218899602007950557753830251988858314314429955048273161827326929485618288569925560467230960869037268593876157871722807005075580773643133217866048495455573421095102730771229901745178023645571564866929431296584981797020420072414118446971588789179734331502245617553078708565121535245363159213742382990155716766860634666119629270682189081038653929570273732831544039792486459822157027374922166187823094018150168986887528012621134625842280724889684327146172955348000050516099889266011437331918545436726762365318066133609342256273859910520872351563913357897655896817426003199714997102996997679224058590042595404186723925188727852860496538001872523033392324803426171360388180149336168344682799927350944112319278716667052492414444383076332936511061272358988344829952852515730297636879567611786240667314554395740494891476515361687526623681575389511294027939326334821322555418559757342631933702829139439232731366270447372931575334927223424788195180456972671969110620517995865624489841458773713988648594684297225406962744366338295493367454736426396889416001855884574680831365363588564645350906106389431191892134271779823088746049926031739470248590151408870581022798149590863062921631566539043558974571340)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24795018356953785474610,3464771154908248916855760468652214147821103152060295049414966927826541,301050276302181319259103009,165507384944386073441750008495074451240,165508034338067274143090150081846714161,165507384894864844945265952432606912308,257528356446190116398079797,256321348637542010306764600,10883765568480735634637458069083190346751287100,167502525002367305317672434099403530047,305894243776030252389769025,20527650699663621501297363111518019,93911471928811910841269649399358953148125484556225,92815345869614391166570532296610657326187554938818,37634672962157171810244,222469359995293901565763525,20447154954256502023191889649475527,2297893587181972508024955379657,1904750940141998961556121121340719199347632119556414886487944867698275758344380364,270822407454404444525830093,37339579102378276298703,19797929608717460338546900405559251,618741051983561578488737469633438086093327823807750568452659814357,84416119897888222538150001747999334363,20528274684314352480884928457842653,138253910912337461537499417809742372833,301049243176385011509764067,6302385010010440304741216033553454000556257340604761448425,20122408532576675077981542426746858,2545508194211399592188182306799,168167626293144642125350187736642232304,297423793991242609478180849,909319563442604005473340271818617117482994,3723878398533656513543022616563,166173459780901520631125590891297841142,3723878398533818643129607954423,425574947808184233476792312,191033303774046917936160761,31731822944967077961723,769334107622688566588567323559142796706662464448503807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 569546517078232262657796887846327597595350931768924896302640228570585457589056477810841313047874938481226466748555837338995065612358215861957776829990820335449714084514856940488383974895889286917992593986718642138366521189956967555828632376158823863787641610247356051281315766197815997524161333480082683271908970823845796194848423293267981874955439188428658745305922464666571393188948032360169722122536802494922610973253640267362321316838558315859165011439453308861886381619098651562086428209551347970769609071628451678638706948572666663564335375340637701585157300267475730305510163015204767563349151075186378745453579586604957530863848697047483374228900763749751709526083293126316693651590546142338589225686220800778888218381186190781309999285509156152702334350501773965432655346305287125759699456361380688288532010560633863337655962649191996427937960476455102605036675061556258064081450598700775321399034397372685723264652784571529119531449428212841181483850123667790019208608497156296245859812156030339513570576336054533924752308912611876504437217037461920125681497791394012934581723136537842674368470953422873445248191301121304414044656553826550525359695315656865433682184680291902533023438033062926381610382679380186979035155530321580500956881304571475179198455181617004881575937082980741431545735250762100275074340251632521773621295214433453426068701756859394628572279072994667174723701724213040905508215893913722617950757079422611099329975638356258893811035893447485748002543909621029574491037743401556123966862017515361940989948221943955829696790057179094891074929881099445696766983643994286900005928574533437646302580114195109648126347593797261850818636903441580293748730262471855152446075951936825673814815874640284036324378932796614019633740528290754221842086770122978625278679904173503224449722947821727595553631219428591050536790653338714152444310508073620882699760835189603013487346791455496390995063238789810391481189860482163743026299819258370354381177326867774596907253196636170841252117737778843644735452625932865066577680442187345498398765503813080473596053334937776746346259199315941509186495903679270249354554918621185445961083554455286558194016343159444005370075412225238914267248909447254847429626463672737925153691936778220384540407134270717510591831673876578607551933802208538363094584196434750491282914431677275173471256970507278973952580650253590969975602526253201475156873349778582025190580648136453485221774163538694758711647091210687511289387728778025487623143459658818195717855473653236853828400453091676906953818560248218771572012638622739141385887578219889594505304163112764161868519482429173858628384017015333526910729417268763219099673815815531621420224804528872098280849611987530312690178813076791723741271665038996899916787304273007690960988840722603250896113266813763171306435095913889431239764869867549681897940225700039008532209178841538875963855474179795222697053542197948482502360380157194535618230780694333952438485937293458157147237352011377011405370027681113680502742180887399431199897730500359180448525785768863184548153293570498517316109271041960)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [170826487982393919426866406170543661059,20203399548307973240181484803596296,51227280879324157705025302734867741453951447780520343513210928,5709557067813683773750473736338643430239379626,169491742517500391765453805984781574365,6302385000507869425156806005893200053434643346310776627515,1372183346196477364455260487312576555262273,152214456206952561939174475619861995846,85080734143383199721626390246577938760,5068998211725651176643569050486168401556652552799745128559498366230864,276871612317917347922944338,20122408600278291863900027417436499,1355848463680686174829059066782511478481257,422945898561403262591026413782309699773124753260656613465097380326,1039014185888338375133915585379680608470082444971592033242934263125973949600937951321952231921,1889951260754382113580967689777953578258991647824901628600039150575210242662769151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3701836859744623466403166567556246618281473357563261039480513813784080415703927044651847481800136129580340998314880048147646167600342284147498451290470851273793183092778022200561749512014782985425547259272239471826563860346645864995965489980468520221687664021208455943231171481539762487898516925085810590673640297030677039443596280457217519701971021054520804847771911746225281335956493306365643223288636280654750878982195603593543827414220853482747103283809221878712606814795245058069419117079707437955251217969158927098881088211756115271832786024142734986218116554148615446955854621855736347863503677660949822750793214533446343244620309498988877957482197412671376884622483288125610091007627887123796223281519580196417390616657189122468312626718109650130847505321270789063493151113426315061406829242988169441929724891815202764266040009461763785536726192308721996170851636356117135695313446568089715790428394052264747007035406850525897966343400523318240244719757419119873770526006101736779379292502050313685846879790039468350326778120117520122767151725233744055909489681007149348895409178608894552284405762641862854234538057669350054520684007594986426908108097602862993885105199976243690488871304930479337382771065353375177331129647033188983823435104082062147050550340731622633356664377021910921919252593956763005352347599222020781705375386668493708525686096088698153182863200597095507915344455694314715377532805683758919389838514697893277104578795275534142807533966596179171936307046363892397709173271147124514362463556933297392769071458398487662078698315416605704350651356197857224276350894357545830691129848963485793034623218891633760873432325997419019295271565888098066606831722277606877102650505747427746393256787909304895575136139854590464007712497767415034697634724327780257436444153430349182193568647475904052370062574212128661933949680498452057794836724271544065056792672307527282277762610028907064261066406172824787723749444418468163021503203996439865545340537815952648647123409469113780804151140149842428997703983530971730837255873154478538742892581832360633103968045605724801556468232425943895964557478752887366184254943097587531840181188680659748125947222282907068791563220050126611601559192377519714785015973388116995609909139093478904675803073150407886739041959738905998296942211736844232375749195251632799019086287669170121702689245539201888587382113782423501272108600334514686182423098014807104106003841946276792460729797385831620361533838736346587538030456368147127380125749799724497582451559596360006249111422633742092281746274595057287294878849524177274459207221181495127831902167402418210774338869922204560610281605018075516339727096907764736649631538868770541433759103604102749436969018312616148721990537960291373183997843123014742769676310771836578210781121230282834379752274527816)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [670535862039850414431597947415155459642014270634205720,1742394607505779636815549429942775161168419,1030864549770316766817206581099974626966249466849685177842100171474886814432863741132701213261,11374757677786755202008910901901701267931210335,102316087614380915584058037888102841990663971316322,51629137924160466330884556794362586427107157274512147526591348,416362473819971009922232330638078825516253676200342145719872660409,249915310332667626410971798233341535163,5068892918720132777549819575075976566486346105861868014761249214440381,127827554252946083036822475280982455313194433356184116686822417467529387882588581988803583]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 56951778164928126434409867089124252552172386463032077595516746430554887176612071217454568627901693365006350510278945285304892358892807053055171106997037876249019679556662645284012576269587939408603392030812865458672099871570498814564869972188935164988616437966493884639836329083182918938049085743702142030809073764740443773719119509351215881417151783457417155887709477590947527751075782361396353750408741900228472954063131661730976453617902921510082005378489097661457383437041164205763500598636277515199167642469788144324360377658673023010502779413722859476873680886112345038808152273774892266427113409996756380066088014447561553844262123602248755296766333567877720388640080226962589801467905974986652907073173973128730087306176050314682615285095601577448865395065740923614469184350856560646373105838789681730621995157522917329458841140626696963303838285257207678532515644166149402246847479480452836107565240971123805934206203546905944701035196845606146185615073454913027329208570467491147330655065257916341766276300624667443897357385821460578192876054330952740653830934530996025944168576447897298221685631832004858214675654672126098520385375400382540118501388061771714298743930090039631220383293437282734433439472266075064719262684888280126181989919969661581928196071609452365297792100841648926761416579273796706136030545765255026454082063640560836889087349431641028173905081608626204930992148149082061615787565687347981850061778653674676380092841764327714254731106221815517604050361013167676479119420561517090469641341261446022165163767255239087783919355226283565040827309528727583254324037617814583001827435075755095049639234224894790852369067313772497736888966187900879939836629097595482716052498359819138141348380817753328100061212867781355900147369857369619164523910506392209279012712770422200311143118189893232385603551203606816028746256668884376477464604913947591758700797198105258695335332623094526294557083516695311861997108255388473043944853384558817078931068832524104234996069935514887853655403414394544970243505519958029909924656014985225205570706286322680781442075071921368357505109344100900519076572987907663431610454204757650271519394025440630083564672925645096306930234626795546524454879567184526357307872119160199804900148042542348083638686689348702562897134331753209718820735842301823826205658486155417616280647887247897577317199219090867808397954099028562247256207768623848437024618514202278820455025846084203817886097247827349619664507757336207860517897783741377054822715486759647848234460652219104819252815110978746154491509103035033598739179852424070764782142945435438212726996566863519532926445752214118883614711251532905524019765443357217569166802673203714689257375992541317008983798079228180576026768945584688791052463608411414383230045242972897884730959589156031211755385904270966525616)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3464746468121284255072042941816409320172099797206247261470067904095247,51629137924171427682400197101419983001314869680522945035642233,1065671462589152694146249770620076824240786870096930179,29856974723799896996555999982036372,559502887625702139499464959511257947637163093683889711543604094363,29856974723799454148540266781779357,24015403025096113056336511836661150,6917742861001117582761931586006473347248358183500676889135075270131883179826733973045919238272530147288327679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 722824522567663809806593935368287090777838958655703474380167892961619453760475855831531300981887008202184209193846468022642772926574096822819889841825203157464994495446544079829802751704086084024191678448605861546776190319218185821904683351605106407866639424181846835750064751938861471601835856532446446714120385155920521166825730513707664060436989380482127154583537727781055542845433098624617368044536734545166246459821919995186006780361983608392104077555204839177200981819397232698008327383968932178563762918161844874456994261670765220493472742867922442315711630915714400966007717220248743612286858183459399829254353667709170013420557747933011122342641388289590851429018843055189711496487210748043107547146630672803596667063089174948146354466665835661382484942001164658452364817039097813369008802683227947580015695800774811519233365842549102037826788910605188051250962613130331565251706318419582144129495392451685049033053651266925062177028271523990588747134515626953168568318753558740987646001718212119119848320778741050525477310275381705950722943216345980605452429028245909789970354083176063327953776030755530114196423238480233173814253028669694012445512027867474492258144244759498188608261557471831267439298204237370527769409116610809355898381884843768959677857861029732355789386114081865964430109672352460130469536841840809318618112875673834995818572948650250520523551865324052552608525881501104900214587173137790441002429037797048550681106650313641468541945811898076509566718522750933497237216197140391074604956056998508940974712981414646176381483754090921026383661096455162040087497049282854299919112660183642569207885356684458747092507974737374982183585829140879916036923271513505865819358484263883142395273787382284314015842580240559701286297660609865995570495541796601764451696903363262018828548119113743929046445614893586618347937545882092213526506982980124653108106164197083407022897523664644447925691917440375443920129989280251264890621642608834858071230229766150618529970649921251814343578187538378777029896717362577164635114878742134089266505904674720127859521575816405463729153511944877334717183222828897379120723640210332608406653025278641846445167738936239609806699644152857485176568386222728952674493376463622653986296248528377407546520995817132376875687861232038933421791975505271864439978029788888502106237743071819694857770353690894006809804665674530411584228223682704007960501261894217532716166839850049893336991355114353655345747026538749010078269694820344895870367254961078306981667832785830554199583329479572978888284322812748982521735211685060696343920271222919603819683801100606131463124941231690145312157265337939480082439988001651248237619000776281202935710783577487708612776136776066294997385530819262614920193891449020435970711769697766504569616560210110785325750191323965978165351214293729936)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302385000507869425156806249311825858197537560275371042530,769334106507308279438086670592895655687360154568632100,20447125229186972445949841783564072,2069065681615862216261681366424210197325609,51227280879324157348202487863044494650912888079353576202053418,85080896313541645766305691673683797804,769331549593290023271346383346570449478716837235402623,279289906697023172663289729,1377625205448634740013510307810306161190801,92816461081100220736602829895634927973297193428883,85080734143383199721572292067951683478,310731128745075759459641239,1388518230497209830032462206716756895016856,1388511579651147323549503631902161859651489,93912810332915841398596389485480979141724111513507,2525623776427347999349089085349,16227839283601689164123381326292906,2426592200504716304403579643820,304677644146914148392282029,304684728561435147316406190,275659882268902548737271727,34535439787401395218352,290170534095339424681732017,166172485690399667443894345171471869874,167502525477800362327216208232658151347,37192960029468032149428,35422018535405177448373,34978161645170424457142,2495990595001978371716375029687,165507384944386073441750008493996681144,165507384894864844945265943636241459129,167502525002367304874716382547309668282,15416493386689754300491601089570747,10973240797101630572086985925539460442811180988,422942684096836456917973970140882834979049991285461490633003640765,1355848463355920025909220346241205811980222,1399389981568651073844127439378086450046918,2466273990020272877568820815815,19797454239743702809986264134232009,232513542497802607611831191569912011639115247914573914204258851081219373672394,34535439787402737395659,763342315615697593570748079621164313825384783428855759,422945898144564476937140129681699669472194780078110138614445647871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2644780818150837993480223859026877352740376657804585290087325554442256576760260067870308079240394672998851712159106695863761177363634515043426174284801637394616541416594307640613612588923446997849685319245118265016866624354263907353049839397472519339768958952785875389395874178121549240261524024335749029790756746232066972053317264001181198770041532504804124000581178623997845518582771753697470518285710550640983155846418041472101090311629523418513535342559963385214158152830107740519318350256583382381199513272034619089669245320874950858916058818862896702421042246499175402855590375484964411810279476264731871271563383436434870502409432599185495344558763849462202110134753438179201353116776521486747756131004299326687043806753784367190014538496734333787085795866372309883350949662309163973459318733746680792154943313810698605209675621268888532383454786806372397685563334113977682258633589405768154053273509938764250107165454583854672714161895317496973173317600783607037845892050793492801523901506342195843154173780153234700764216962189803773033807312622338274869505942062685742227954649157368811931017260093567966463980311962100492386500402819917834723974541795020388294175076792733906951653488785431411494940804993246948188465773566185129860744656222066611758588645684860963706380405632623750740233259919309742766305547434334979097580093130450814511853293123204923079028267346348835825567475443424169504641527172056748423577531726915461504834845474224174715410313533184515312099639132713882391296215901949095224691834331477618609332101354616511097151171453860811472957698401371561982997679470107608753751526959533868307942859769201613155532649640369295413271611182544116296667861553195164796696005603914150244770318808809203490682795094692460782753100920813700273851906158992058914285094387006103804710881973243692495214217359125362461041400334049185289885681820751909221320072475816184767119643477575354174651529817845769815187475851750025425536240374559084354951534213563117842427557420427905844472323186957153262523561893888311028780949876854401218658631672001729334335518780059165013245639894670275739654625138869670730290235318324586086003483840189863375437407171515258702381748818622859952191347358644339352072565767172660736098756122781958364554682958572529098268519589582917713815105333970327375680157864462044498160263989185579021935527051331413000787464008304486671957504672306222352166839133326783725041940476136194786413058939097653646788430174128673515101640939252280604551395794782244217037626023826483589795804301280162645502182993341664428101640313645715468587048000348285108107867109542002212255683926406732431868279099434228497588347990551151503706548665834216595047456930785786475947465381728470511243315292670409864325087018166192323102461071312540053797028886740604715218317714563009934533869894082561412882243493154056440006679514165953523112816194380989068548020040288499971662280794334035106603417280967337070906524303603826637)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25680894312502955255861,152215023827184312238058231641702213746,769322778219363820247906405347165245410846445566568656,10304583307029900516083011270191318,163512407046634375721274707653522172136,2505880815361123995161929885932,20852753571901808783888054104041710,270822703088575216857524463,19797889998264751588655474400471281,36749175161640532420851,37339579102378276825339,302267762221753456221333756,301058836402119036642306301,308303683645916501410687230,2416692306967874087298039130368,169496042437884194769226513167057561857,3486192698523052831414101715202,20203538195173783657722684865161475,165507384894864844945265943631678056709,25962752021863399948954746429090055,93912810332915841398596385858113188445486723246352,31731660751601301825811,166173459632324530463304768363932035349,33945864616753132087576,276870726549887653323352346,7449145863724732729342967802690570643806628123,36750364191107796838685,218840516320954376820500766,34536232493501968689443,19797493857452180284992900574357803,92451085350534958701898296894185653213854469859636,422945898585923192706471508494182903593279279135365644019003435326,301056475002731200464693568,6302292197711437439041549676497270902886735997814189074757,10884075907328838984553030326878956021168875847,36749301304219056875854,1355848463680844658961299961996841650628946,167502200899823163720375942702526015827,11151712104870540692479533172918420406547655004,301056917940763950630971742,93911471928826532593038108120767488112447512783199,1792736673555257954053372389729,301056475002605855333820770,301056917670449016942242148,2416686261453080042056167860581,11107110614473479485845602284743744327089269094,297423793991242603572078953,2109683177225099779120636504432,20203548128916948229155846506817907,152214456147500003997309198988722710912,285340734747882974793607553,2268133457181772439619415976326,257527913382010391804914059,156867727846895942080065479104049064336,92084595040049269817206781868190444967569830750618,10385851615280202795499763614624155,11240795292974764084876422234882564359558310305,51628990804595120052157798003666669209156907772247325551765986,3464767863898741826862725114536851684622118337068145811508569159117311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7310621349128195153921048203093451472734029326700131979616629938991742997354619299366233645987900061273221950765639596675494688135845739734229704194876198627588129762958047340255176867678668231951750071133451112036541391735499821306301588620653273519333667087499934931707193869771788733596257430352905383549418707285853747262681761582623686461622078542801317835124379813429194843321376372099997599261875771334359045209394497694934490083015066069405451055690964617174357506735083824017243233241958267716107267961276628352353191535647411673353773357965096296117393155720564495028429777144333188415546255107986820502239678277760156998450942888314530171600692214067635116118440780616878147292004387640079087203366309953726826198394133717819519886486315162704777347545376196147541231679086003933408087385459131848541551952601043962387748193846579220228879579391637773120505028191438564094144177426282603913844616822621823875054317148004325820727417755398538512643615594562105422802306562417037510430699551042285654714719126189153783668426113611215152240926975917778895466451428988069159771590847016105713555731615352719812362691867059702990144483488417539297508359109803892717091473911532672117836362102444567768557304663163070353300807197521347592120381926064295000561362488012234881069458755863262081527472892106265729570061399743881435328817630059555524140919513307973667399103769199513391369564799873547108721878646039722310940999347039392508271537294023527092086402829553735088615893651782423349335588587113296257146016092411073866736121713746857237793669845729853110198308342598806376899994269481019496182540010171994554715002992950414588703121247957750132151745753280064735351226569565891166322019279351943269549797073467388089994814646886436234415323343765917330978616460696489378167753800198007178681756627543241471121421653610171194919938231416483737923813730552353635388101054490134378233807315118443633420108859961150924727218190578843043887052573106507312992463065728210978161313332523847312945108514882877302907089778657757796621834861372804216135150024704291501711425331561072906577761496434527311028873340971484092343762499770828245959381774257833363977192762077696445936416012525046181755663913685755250543743990975059615845611890992481957315106581851983868307563564053384121405833985562116105367678597604049179276716436931927486139159210798167548421941664519174444538200154224395662417969900242861214153129551700380250064371942528168221403153280015946100678305746417128133257345872344456606924690367462108552027666186455863627273355682090516741886339276971358289362463369620472567160421223472495036837843566658221102534403625387475656171722440386468355390236141790294533013155053464446062353189957258207806579369488900243693798052959031825712473839587458112166191686737402901883233830609877516028787603632150357042245675168439249579490587802656767640821128402601482485510905829604578700571915802626219456223017805614191890323477158985326719700905085622203292439552847514235950713902527796428806451240431750561257115540901670473993664788842656381783135623428698434806755857691243374906281338594804560)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [769331914254852283083222587235158941172655936638954358,90989450175546810246536577556948078801479699147644,310731423892980938812468093,310731423965038532850396030,2367224277700580852878193601407,310731128745075759459642240,288958509042536836466879361,20203696699860567391509100359101314,310731423965038532850396035,169491823686779487981976095896078527365,1742361375101885261485782379882252998781831,93912810332905204978432154826146194020880257788808,11463802725685047710115923998945173713468664713,297422760919493896913398670,769331914254906729592131488835204234194001547894860697,93911471928826532349223283473960804938398831618970,3464771154907856451315877304882294367810529552787689989029464602717095,769331914254852283082167476026366510502483555181800398,6302367043404455648908599313265106103042071536346963258329,6302379023333600053774448481561650190500484020339567635419,51628990819569301835497995897860479430177844011133811504851958,27831198188462751650071560589116743710150435399837602681583898053599210495]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1095267762634202832601658197149566479786791692611739400115010059232419977199374708174835009593289766701657377410911584957298954826328215926561277738720184605491959704548825668271036193736490248502764144833795223298630034560893200362449278102715013673221485132718707985297177644186565439542306239846030890647140039203361362598517216241368175335856574347052680937660480167632802532049660269356467417702283079394720242104011013722469363562987306609399603061758291544453352591497368784615609355260114817350550139750979484865278523103591145442270299153018652805510569097434944744926784386852300987522954345519533270542589514383916420646701388002523761332486074918248226374544476353471304502579055432460703326829734423645726601575197318290701761851728855405624770538213271848882924476523432181656132103069433168838210002737055389101476702523416340516774392909573125473787644995668560924905639839119798966955972025927883214203273041247992044046095112420109762142692579715452878018363747193132918704427540985592641829128676937595489592064509782434349212702953283460267440436353599771123741484390957446154159434979485188240072317506595493994360769840663619058027841314294293968489507329298510885786606081353063869229551999385050439337033483459165935819050442652389807034596373199491048732037611443452834585944157186767682992522784290840879679906430646268555728227770835532458533851953575345061372688112946193741730626047434006734549326380125940790445633859016736319162198343388211752064977579707190738184412223066683150752029745771384249419441645600221611019735686609893202685008584512706700170153520694529950697653405120134274326594336632611105621483432958693646385142634406000014180013187303232786071101373859543320179245285062288067888675648642762104683895325453684594214482485653942822021808798190559653242918382980692514903924896154268760417979802491639115333759520987947805705353754209241236038113080289371785441098738889588790856337222047946869676963531076775095632875391717082080313418802519702237639587300946642808421442607745123419576806327802122151090585113308862120845083465542502269965647451313274756207968257701852173771421520892906293877228333239118874068955742238040634954669870762275635923074168443346858460826603365028512354580646251784797107129455528865170693035842236144779185842790648403715781237654909593869855174458703655969166862615664344126292817221723848015988525924518918312736684241085826295863124204795927415595005957133128807963534414356332740137762995074098056965204511240895913768287820375900846585237967378432271542257115605801493805920167815837490277417131712796641078641141301160504410353256343907897807815734293332531114482545263018576814879388832934413007442064505864369087499706246817909848010215487554278511802370305725157748221195218901553033728845273742802880531599701082082008360112529284604484790366445964436168616554408156860918468007834401169250660650636)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399389981162695787999423485383544880901459]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 340 s14 11264 (Replay.Compact.unpack 340 11264 693291256867507419886219113212005900844487940083322317936262913817355161126585285558277841214893321228090925891197346732295380092672891173590943369062554879552460518889820702335074891038592340712769760169848890766998389748126466839400971328820027927774501686870570984761624446452773965623526685577992201254347024711666178869553243852630721900450575406951486024392292593034054492101954756493394218570360006563704842910569320219190400350601061923953404415787183333600778842519453471285218173901900071645180217551680641153437791311849563913326412685632070748444606727447200930089209895160380769868485821557869001323715876501168101167309445201059778286555148271083233653201097518998684232911294173854910015070342301394024246090593243020408964102345935345272252238227244099137150221963541315573992866342028754315473798838105914854122504202022966468500953675363398913093106564554930866537539237641718968875273191491087827225851101571626638982880262087768335964705809630101835540105240222454187317374667364957470447813787881741143244333943836399168783079265183583093723291991975385179705604846185550620431005155190033800702175676821092028309334303891000111642243613393250748676343416214361937760609341557302836206011651400990652735337048817557553115046731937220675659934840925780105164104604238741462200581302056526459645234256093382286962438381565732903513510549101065847437572666748211055740687403692782609228423923751322454160529300823145608296660249696882676619185679221420850051028485249631523233689662104165707410081115859036871611458216236051393025392205151009984746221751920576869781241116176694970278299491628831478338351653979860060703735644631233902945787641102761694194349135026992516181352256522822602555545215704968729252254900209122534068923250699498488075805926375440753931444842216721584119410118938830029263740493571660399991063973866870741069517659545816731707893184131018200)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514304869776461101756759658598116922346661901416936331280384 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11603
  rw [show get s15 11603 = 231584178501592337514304869776461101756759658598116922346661901416936331280384 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have bit8 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337514304869776461101756759658598116922346661901416936331280384 : Nat).testBit i → i=28 ∨ i=45 ∨ i=52 ∨ i=58 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514304869776461101756759658598116922346661901416936331280384 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514304869776461101756759658598116922346661901416936331280384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514304869776461101756759658598116922346661901416936331280384 : Nat).testBit i.val → i.val=28 ∨ i.val=45 ∨ i.val=52 ∨ i.val=58 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
