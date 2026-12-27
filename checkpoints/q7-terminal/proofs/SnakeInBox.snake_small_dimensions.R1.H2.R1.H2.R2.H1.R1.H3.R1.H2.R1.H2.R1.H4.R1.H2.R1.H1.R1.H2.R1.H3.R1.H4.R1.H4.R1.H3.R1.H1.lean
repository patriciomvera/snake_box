import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 20341837570051))) (.fork (leaf 37935634227203) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 7231862348606289805445) (.fork (leaf 39035280089091) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110511187435657) (leaf 41232558546947))) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))))))
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 44532435656717) (leaf 6493974569610265067656)))) (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 99516339626131)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 17044108140563))) (.fork (leaf 87421443301523) (.fork (leaf 7896026202252887867526) (leaf 1253401)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 119309428072601))) (.fork (leaf 7969714099905612644488) (.fork (leaf 1269787) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))) (.fork (.fork (leaf 120407060603027) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043618172539877081226) (leaf 1286173))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129237069837) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121506840682645) (.fork (leaf 121506840682637) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (leaf 1302559) (.fork (leaf 122608365609119) (leaf 87421577519247))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (leaf 123705863905425) (.fork (leaf 8265006124671624741008) (leaf 23641983311875)))) (.fork (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523)))))))
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528088969251) (.fork (leaf 55528357404707) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677)))) (.fork (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125906229469349) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 96218610196643) (.fork (leaf 8486322021408760414342) (leaf 1384489))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 58827831877675))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042))) (.fork (leaf 1417261) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (leaf 103915460010125))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61027123585067))) (.fork (leaf 131403384971407) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 62126769446959)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 62126769446957))) (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 132503030833297)))) (.fork (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))) (.fork (leaf 1466419) (.fork (leaf 133603213615283) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (leaf 101716973740181) (.fork (leaf 99517816152213) (leaf 101716973625493)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 9150449853405433495704)))))))
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 105015911211163)))) (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738222026797) (leaf 68723839311931))) (.fork (leaf 68723570860077) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (leaf 103916399599773) (.fork (leaf 139100906021037) (leaf 139100906021021))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869))) (.fork (leaf 139100905906333) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588483047582) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 125908377215173))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 57729796874311)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 114912455614601))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 74) (leaf 202))) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 59929625469003))) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 121510330671253) (leaf 8117540287063797563540))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))) (.fork (leaf 135804250415303) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 9150593986187843240136) (leaf 52233044189259))) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733373595)))) (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612319) (.fork (leaf 9371954918371161194702) (leaf 1843297))) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 53332287299617)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095471648) (leaf 141302345490593))) (.fork (leaf 8302034753247350751392) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (leaf 63229100089443) (.fork (leaf 63229100056611) (leaf 133606435234019))) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 65428391780423)))))))
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61029808136231) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (leaf 135805726941383) (.fork (leaf 135805189808295) (leaf 66528037642343)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 9150666052579047833768) (leaf 61030211084363))) (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 130307900137643) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (leaf 68727060930667) (.fork (leaf 68727060930661) (leaf 62129722662989))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 132507057873125)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (leaf 139104127639725) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090799) (leaf 140203907735727))) (.fork (leaf 140203773485231) (.fork (leaf 9372026984762097385646) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363505))) (.fork (leaf 141303419314385) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))))) (.fork (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)))))))
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696187) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (leaf 141304358953199) (.fork (leaf 141304358953183) (leaf 141304358953151)))) (.fork (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841345))))) (.fork (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089889))) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))))) (.fork (.fork (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304224686305))) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765)))) (.fork (.fork (leaf 3195149) (.fork (leaf 3522841) (leaf 3277083))) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3326247)))))))
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3375405)))) (.fork (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3522861))) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193))) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3162439))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3211601)))) (.fork (.fork (leaf 3244369) (.fork (leaf 3391829) (leaf 3424597))) (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3178845))))) (.fork (.fork (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3318163))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3285391))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3408241))) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3539327) (leaf 67))) (.fork (leaf 195) (.fork (leaf 1138823) (leaf 9664782352)))) (.fork (.fork (leaf 10201653272) (.fork (leaf 10604306462) (leaf 12214255623))) (.fork (leaf 12214919222) (.fork (leaf 14228185172) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (leaf 10201686040) (.fork (leaf 10604339230) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12483387450))) (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 17046790270))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 123154966773776)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 138548666662936))) (.fork (leaf 139648178307096) (.fork (leaf 100066161770526) (leaf 123155906297886)))) (.fork (.fork (leaf 139648580960286) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (leaf 125355869110316) (.fork (leaf 138550008840236) (leaf 100067235512366))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102266258800686) (.fork (leaf 123156980039726) (leaf 139649654702126))) (.fork (leaf 102266795671606) (.fork (leaf 12214460470) (leaf 13893025846)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 116560715481146))))) (.fork (.fork (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 17046683727) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138553766936676) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨(m.upC 13 1 [15, 9, 45] (by decide)),⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨(m.upC 25 1 [24, 27, 9] (by decide)),⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,43759800327,151735020720137,81367350284298,151742536912907,433244361363468,362876690927629,433245435105294,362878838411279,433247582588944,59379802542098,340888606314515,464033908625428,94567933251605,94568470122518,367281180872727,376077273894936,57720213530,62015180827,53959954460,62015639581,57718050846,62013018143,195732667797537,195734815412258,230919187501091,230921334984740,477242008440869,442056560644135,512428528144424,459649820430377,512430675628074,28725121067,28725579820,398961164933269543421546542,63089053743,55033827376,63089512497,63086891058,34536232497912903700532,178141553659957,239718501879862,521224621297719,486039175204920,521223547293753,521227842523194,486039173369915,521223545458748,21745864766,25503961152,29798928450,208931102888003,208932176760901,208931637792838,490441517404231,486042931925064,261713567125577,244119231500362,244120844341327,239722258862160,525630184984657,521231599505490,31947657299,33021399124,31410196565,31409672278,31408623703,33021464664,31947067481,31946543194,31945494619,33020809308,33020285021,26577834078,26576785503,66311589984,67385331809,65774129250,65773604963,65772556388,67385397349,66311000166,66310475879,66309427304,67384217706,67383169131,60941766764,60940718189,56645750894,274910391472240,266113224183921,266113223659634,274909317206131,274909316681844,257312835670133,556418657849462,556418657325175,556418656276600,538822176313465,538822175264890,538817880297595,279308438048892,266113761120381,266113760596094,279307900653695,279307900129408,560817241297025,560817240772738,279309511921795,274910928015492,274910927491205,274910926442630,279308972953735,560818852565128,556420268658825,556420268134538,556420267085963,560818315169932,560818314645645,560818313597070,552017925607567,552013630640272,4107749085576597650,30507002302834934255472677865918611,3723878398533908715133967536277,2416744297419774144179768430742,295012731564574974149791896,2505885644570463920013420826778,2525699939344351588941450088604,25962752021863400147132925538177181,25962752021863252519119547878772894,30506011840789485172599468301488287,25962752021863695240977312612389024,311907879299243541086212258,23909610725211147210915,10469216420,36780085414,38390698152,40538181802,44833149100,3490025646,7248122032,11543089330,37853958324,38390829238,41612054712,45907022010,411265941475515,398071264547004,398071264022717,411265404080318,411265403556031,33650680691584670011584,31289353326164871090369,33650536567599693697218,394124871286943072905269443,33945864629959086248132,186939257491653,481643276636359,468448598134984,481643813507273,481642737668298,235322603573451,222127925072076,235323140444365,235322064605390,516831944216783,503637265715408,516832481087697,516831405248722,25962752060549764190503219527389396,2525699939344351588937154498773,2525699939344351588937154597078,25962752079897299832976133247766744,2337514919485463383937099796699,111413072092,2525699946428766109927489310942,110874169567,86178107616,220047817025446136090661122,379619974628471217820340493,305892768649057683332469007,2079954478262363281442927644963,2079965361398734984301899256100,6302379018583719672558652805326525655486697188061575680416,232516745730514255802559873847125019320903821265015569052145471800807351685631]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5150759925552380778275776332140942708248096970632426377773235268085172049259758936850665248535903837420807458671569890916993618730435464978004761165633814719742672637142670221847764152012891469986051220306818041119707501444277326932013267984103831374883319490931613721337040044093598315511844103454581074790094588341930748975241426690207028352263966012689170791796663703098242468826392044067928821925325329286464475286851937935118435422883772923358068989498765473883446588859038788117956693757440026756001338076840631369528084801059005506689506238363036925880078313705869009757399946990212132300036084140879447744889706478460717454318684906795318983761895390943564783222012747903110124902237205212344566614635953017088961746974877096498000611067514643074966235631492146847995331215042538842363801397958152232878961959901832562965285466452672625125479138125281275236275288145265420927552316722307057497892831852765524291288676456437308918209615154260748962926726947319744342513770437592976155716133574215262907219965981597535120106206790562270692307536735830734143883184800507666230535079891130491759452157104500345466987548626740443118925103317986098582217706606396970163621505325927865820478599946747882898859355202823840039079008132312076539125275025826979056558640694911273445944576895526159318365286194548140154698671865712498170790597477214270020141259264141955473457032496941456719433921307351776662203964157889563455459182906246799278558535268110085373693324228987608982521018062139738747032946774621281659693996107689877828824244829734489031277635882804144084798007179820680776298246309863475178001478831942429006103063446049564250342469702446316970989878167016544453836447977767713809015147684786039178228136812335897544933607250271855056733760094921243363612325362630522030522886422795662984402890435500952614763006293843864249306406180306172013061542370849424241615946160908182766767265345484669870339883462062268975116107961366473713125244662522197159109863157666051200604670415511591643588062070311891717205545058606319084459720716981628780508639046983636250053550358514693244452078028334331537086264157281008575667049101488051983933851199180443628215432840757447251120869939231906965105834773359002041242333534508131122702421866583699379359980255917938262112577473517930315438676236692220220762884772184283937524943825737237330791405282749058408569727915864765442396619976031548711193994919409183839065041902026580613050242400054549798246255498613047673027698890377384046070965679926507761465587501259820930336581309692015830204148848371845945512893732521382474093085540037396385845330645245515736605779962015374494566373729436161384023305348284336681530823561967476217589458435296480743303854724407552663191824137166871626398978929970175919442586645662743235427994740130826031397700170910631647023027816122814024022546695913109347313219064280543264627447623049005095167824272586581745122231265466612183897230603919005012495889612148469151135178193504295061010130927188920431616270283853553362418557484617461912765685358127024775733571011510316096012633838133735149410724248657634346585271226445234081907923399618265948289028509168445220300022153453630675737258770317851722713654306603059239312067341144894833326586269768686406782904022123419152297735622856693456713621202791001315091088486854405672592977014566130489377364320642267948033238020818760287158724838961939578925158889915963440083569139630511282822192524818764414640124147137219365211710174241381391470132406084293048351026673551500168664899951598426953905566665368653221999840960602118077898465089943275758463851155097667316990817076226)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [769333375979660402173156636264443281141772579708899849,111947911691,110876398092,114094936589,461828554846805744978694671,473913975381508598435877392,2060145022143449308805405741587,116243075605,461828554846805749273661975,113023685147,102284431900,696981374102783336584288512231770890441246,484784271504135513069195810,3819501137640591908,2198811231504886504404969624101,113022505510,27747218134252147839528,3783299521305122794240196153897,470287788290532664729211438,8600633083084023788327799076557361,67797605706495997883648211980384342581,664302963572076130396118206641637491348025,24015571433298488652639064568369722,111948763707,111950074430,3723878399419406515654096589378,1881880445346907620353327534659,3169281252668854067275066937924,114094805573,696981374102783336584288512231770889916999,302266581756288516842918472,2476152119350389026202514788937,101212262986,70456386216624323759461067773664432719,115170382416,461828554846790351815905874,3367340786149004507199608328787,30992789678531565930422283925426772,116242420309,101210690136,479958604479581744309408346,70457359891139638563532955323616924253,4248764971648702732978275488352,114097164897,37635771961429442105956,696978715322273227601225813210044405650028,3723878398533908723922275439217,3723878398533908688737902826099,116242879092,696979375635865440794415236090395400508025,2060125676673734074760981287546,2080014525801965732134944946546010033033852,2292419178002394448254877134422637060821635,25962752021863695240977311001514630,3763492480381300654491941311112,30506011840789780536712618435154569,111947453066,113021063819,86177518220,3763492480381408776077034001037,257527913670278155382723217,27747218134218052375187,1383073708244919693518825412262765475566230,25962752060549764298607203038302871,302259497341767517918794392,302259202175810550217937562,25962752021863695240977312612127387,37339633152170875228830,1350402613336522240233946066489203586142881,3723878399419406482655862362786,251480184924657299323392675,3733781910583041515824864039588,4288379048182891878979671691942,116241765031,30506011840787714231125196656087720,2505862675569808703868814103209,111949288106,83086648750900355681845256572353122990,2347400303698572666690706477744,489630011036498777707057847,361484464525216039005655738,32470161148251430589116,2047375332365407684828060050160025454383806,454574999821002989960434368,379620269776376397172642498,37192743713720954688199,10304662526724177974439851060400840,304674690433802035743036105,696981374102783361978372380764608531010251,29938104371886057809117016161915602,696978714916565614411619260651752140182229,23909826915584906826466,37487062844420294120163,33649779844097590301413,85080409535713575534610490663407588071,26861378024972473799401,23909718829193849737963,307094017812561587560485614,220050178208687569570337519,33059484033738884518641,16772098722737419833344466591986353492928369394,23909772878986988360435,32321614270791040504565,37191986873674107359992,3763492480381300700669818606329,680645826567375713745676341840716476748538,25962752079892577412450068075025147,3763492480676610709047746138876,37486702611429177889534,470287197922664710911759104,459410703171527897864082178,2505892906980809658449489990403,25962752021863695295038104085500676,33060384698677232177926,249915471938316951766028972818897244935,3773396000105323967916474635016,85080734133505069652937873131429991179,696981374021653709050014098948264025002764,2515784337298918610455735505678,278084522940498861035819791,2377115705658155273133265457936,2515764992124405432542895477521,3763492480381408751883483222803,85080734133499024581226028607584113438,32174472690159508329247,34535655966782998516512,31584104809011551474466,33945288085635041661731,36159672105764133966630,285340291935891636538872616,340930363327552033328272169,442485446296811935570006826,360275538129070279925764907,324003335781555780356018988,355439244482743809409618733,423138205676134613663028014,308303831273901293110203183,308308554216915279507526448,308303831273901288814711601,253902021312832249476518706,305885389230775280165753651,406213243949297436000260916,3723878398533908730530352501557,30911660032861337989466484223644470,252583825181264243213455123230047507255,4278468280955347790035913347896,4090296556919147956344774660922,4209143638755366494641562391356,4129915476241102157048018441022,113023030079,105503953728,475123491568991181428036418,484794898125908214825685829,282920816586825336115368774,282920816586825333967885127,282920816586825330209788744,282920816586825338262852425,282920816586825332357272394,282920816586825340410336076,282920816586825330746659661,34536232493508948857678,2317687329479273195238503945039,2317699420803901012157463728976,2515777080644479543923351163730,2317687329479273129267805295443,2317687329479345270425801921364,2317694585100622553639691162453,2317687329479273146859991602006,30255578934535570723671,34682797512225863111512,26861594224145819439963,26861305962983342150494,37339633152164432024419,20284796639806441709955100874314599,9817716331555491812103613364081514,2505892906980683546669371757419,279819694398664145425769331780353823599,307094610216060972338713457,2099766355036785520742294557559,388084079742198385351594872,147559074849723106591811909638743069561,2476148492572930182314990343036,2416735833167861145145346495357,80427462424211648949038864447478469502,2476144861072528324441068770176,37488252071820866032514,2317670402009041363447322448771,26043881732822558899625518589285252,3169321156518168458377012188037,220051213280179667255104390,2525699944067294602927847084935,286545674791597047582167945,249913038346299138246847887147439756172,460619628919076135833965453,1377629194593401295419422526826369738511249,156867889997223168094252719378936828819,80271872916,2476164203885642158507327034261,2179039251643550627919248626582,2476109802223759500195002422167,32764300128355721909145,2476167837747515523384649094042,3733781919438559667073521161115,162184964348604980624268238839980659613,264782796933714012697236383,308303831273901288814613408,34978161647371867460513,2238410805652363463629657445282,2179001772729533281170834887587,411048357058066173695497125,696981374102783355927101626065837685740454,101211870123,28883300214535773545715035251446700,3763492480381300674281539539887,29856974723800044570495395517993905,2387020430027524740010880668594,305890702469599640033039283,2337458098201018016701543388084,307100218566825491315856310,2337514919485481402737951380407,27599608148458812937145,10223433859156517706547049635320763,9612937585880030404177053209725538007038655396531092526018,155537525879464719402993700454736270275,83086567542033778560863185592665510855,83086567542033778560899223189804323787,3733781917667456045622029194188,287759176754973586400646093,696981374021624002115848816784934402692047,275661947511497510402855890,45677323562231731524274072920384882694458347557843,18256357541326287662311268241052629,270826244232986211777188822,2337507670653596706381431477208,3763604910925408868345193042905,144902403789428975968465208993814090735,36455018197933184127985,34831632655242214118387,696982703574217583366856150860193460917242,92085353406985361346214201302360088874837014418431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 125497924657753233055645230087814997496343871274562794219272106677978304004060856312300608231303935304962630965469596435955072691185170034944899204081420286835276931889319311623110411992927694322151144352500238661889371638580595186770874679429912070701279725078827192260110013134034549384555137271261297723556642961286001863360784647470256509183805021845378128314974595572991868972192339732022865172058557376885136872035184544779375183324962086240226980104877456641280024682598951390830117957856818149155359026401870221662739784105773410508184993645256088775372291547834598310040867753470501042066108459629237127527900826837515746374630058010071423416411502409640372843971341093104755555589709695676589614090303389006964036848085380413524986760726981758928417997445783014853532631072802929258516289544906828693607627353761156775348616793692136894759362865807860251222486625898893208812918014833701000119858456121412520094233422994060469454284286826694173550287956252587655197697776763215308278178526439690846597462410925608526265049089739720085043126459853266008944749063446965793687271422460030283819966365836081754072505474242910007989447191376369236580942605874382492500217393711216835811321937288887407190216278570564412124400474421727698165345019453149030150285989304138886526278079758147534587607195886012690033339640322048581552431061314921574184447123590422289666627073966128324943985130053669337976194730255850699208783457489966357562969315168842386142390980279953379421406701027804651139106483947852492035202463781651515507634787618453037356680889742103572224489465562358079863413015254866729216109318179589191811668889432970682343962024989020916644954934404445576974851025255074305319652473242098685524160341657895214801596603247109123099485501540620491326561011544530336491048360560949102180222362804266283933812522139140692656861686242038272074144126999427002122475944681623449422811888120396251899151316605852292597047969014566374285153220028567389709160859280189744818027213016834454666358030032055089764433297044760230583333385435575645261585459864658200333867595439463505776458094229461626772043768202193075355499558942356265407413428993663449562477526862433428023534882636738650073513664000412512214765177647865973646434499596433015751006239355092967531356260772116061534392335128358772908265996424884288822654926979915890636573116552077419712554670625800443633011937226848632191968453924034694347832739858104275491863617464383999756107237033462667591712305190166585406382876329618734677759000045489319011654814358067550727835321097156899431068575493161954856070168173636643123067112936319742834995664530380341228190066228708854131025640698636487761029795236761177087351836588591088177580495028910465924734432647302293695224588127146879889692220231342782832902856882489011930586930987510352529776611486818874020239896314517948426311871579528384443170294096460650505504879079692284858481625263036506589745300143055433400120012226400156051766318085952378877834023905873018544996597803509957026486824486355537245560402836929863673003360815478148790498750632381279454238212647075658157071494018152559843485492273351774804557156224837198729427639345140008318454948690742598299588916843599752697307844174456423566072210511709762697172604858462196787264646543712103987963226162041624982781495646107349633260668518774575031048691348964202656660876081952568549579464580491560571781500032956596546283661892831041039609454331505124254868753584987038063874085878536666341696801100545998287276373261527368647868064158619229389109459460817230636107681528417906302882083309643305017624286423219012385040328481698212756553480307757818937729788277230153763732895845533841739386015211049105425587737125861186334135553188159570819873637122321235968829389631914796119612381069800912957087599827406873012979875709988206030783723478036746397992997763068892154348544489678787174688684720329541569102620)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696981374102832883206426034821534257517571,28042438110221288936461,25962752079892577412441265270199313,1862070986719092325309359887379,2357323175976059072650696004631,2218654543006877775699351737369,9612973513974780909763491410909780671424127598320796505114,20690514167402745472228194331530267,2515764992124459475738423923741,2228556853214911784722152952863,308303831273907890179970085,37634727000958949561382,25962742176372263129399068762051624,27599482034482358162473,85080896432399606900892277393736373290,32617663014660034663467,257528946742000473762337837,135596509794261714633672229636894561328,3723877189608053051911195857972,10142413177601617588666006243120184,270826097397773511752160314,631635859755516942799583184777927449515074,400258473071687,305895129976429699126924360,1802636566058884298466207142989,305885979526585640750289998,295005647150023188899533904,25962742176372263129407868882031701,85080490189924980418096507144166085728,1272149491666300458289085926913464087531104615779210341,295005647204103770776638567,284125314881608709078586474,1187040492330027622274884356994841555178603,2337449635720280714297320445036,16414045439516299805913073099222574590314288245,3723878398533872664338930373752,20609315192253433013233070255051898,264782501767774641478079614,3723878398533818623342425707647,10142403270453787094221273487938688,696981374021653723560518189300762537137282,2317695794468767685097805255816,33797822254624552359067,295005647150023189973275811,3367345621852282965716308726948,10142403264407387631154403240318124,37634727000954654069969,92082721559660576975552879541017394794232093119700,307093871986212386994328790,1862054061462415769927009309915,1862054061462415769924861596892,37488323869908681135325,26861720371111921390814,33649959941898096776415,2545486433547042891815905334497,37340461887071689807074,1802636564730628653166572016867,27156868263103848158436,459410703171512495842432229,308308554216915279507199206,302264220284781502705276136,302264662988605082016060650,454574999820965605759784171,10385831803403870950976639739401452,10142403264408715382376749642061037,3525793483957514632296224036078,124297584963116876994280212588754834671,1049896472307865294177635112177,2456363214527668632307480401139,1267792054142494204109090362614,9817805478959668766838805465535735,20528274684314353165447461222388984,19797969280835568923860868998010105,1312287004208619690570959140802654656468218,10304702164991035931339861804750075,85080409535713575534448336886492697852,249923746626636680276808656936198345981,80427868191265308566993721445680715007,77102688553871819059429653044181701892,169496854308714830139764693340192052485,225987908146235002309253588375153841414,252580904514281318110729845164036494599,1023691663359497750948041213714282748482824,37339633152170874705163,2505877188731221025685040207201,305886274782577213576648035,2505820363018980639805076608356,2228535088418015971499210839416,249913362567718171992340805548128900483,991022560346002464954625239297160723600791,2060180080992452322434877003161,1743228743095197694121862141339,37191987108970669970845,158196793197129258453795472420391818654,284121477454383237738665376,461847149182795861154796962,24340129601038615233457584094713252,15416364608281867279977655195702693,37340497948865331533222,2169090997237001053907688560040,10304702164991035156725125017769385,305895277099938745998316971,430393531643407235837728173,21253081365219261322670,305894244640800547561444784,19797890041790804217986280237176243,224881455133263923552753076,224885882910287967639082422,25680462072496139048376,2505892903733876423708277282233,2545474339565615470362938054074,156867889997223168094252725978422515132,155537363630091408585397917617527395774,168165922333026845865805286620798850496,253901135869125508853241283,37340209683300512241093,2505855422014891020492617422278,159525534553732971233695226582380778954,2505855422014873001692840203723,2505873560772522018545044493773,1306833179064180500348644995539117239113168,3763492480381246611295070229969,2505885649293406934004113479122,305892916078840100493891028,2337458098201018027696659273174,295005647258153567937762775,270826097595949486737200601,2505799807147490055062496515546,2505877187107259009061049013724,155536227815159651967813413664458479070,220048408942741496245458399,220048408942734899175691744,168166895561828128116721317783283635691,6228744399353062064974015583233096989692747262718559393264,1377619885372506553570649316844244630705653,11151592298889498033771921160593245152326718968,6228819234449346150122973110079410747602242980561914566143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 128881318968454142086733840289359054628184041389995182687567423829131509795316734627285870505617872911324659305317689608507352057855566279787870776141769477501344880792193136682032562193789894658302421499253268989965062011342004906542356020098373438911350294463884549568543650639425410339648073386137668628731525245639718755112393478070119854880051966211902366364191623722374606075499819127057532999040761454182134748263024102233205409879173628437633256824880600513857444893549177396779507078528156530272717800213238778776169256292386589799585463467385136619486078987329800806897467061342981156504098365932731529373492172661599751069930893256138694887244505978284023585642308428056513172791478833796343009919007822137105848629850154165166492123182086399225860395490959094034830990636678471413021536618978640795811991861028397301905249253956350412077844526266451676393859914601478843803867772632507821955631688265536848745533655623139992196499215719238795623961302142297432073533873680638118492602774064891118101166103381925259531528553922411436341750956572662037235375226012100529159733219031612827070432008147386098861086295514787060885171799886844353036448516791957620509701751922480400183616088482775834357428912948988459041831575080246746605505366027790976113179757927293420759700546162113190599515761659301605567088688032914680348755822971209336844433709522173749924403687219950964275686071466207837340416008639205209245048286038466477292837408368065515026652123607691627769631556048821088961689162653146572308518458397878955979174933711072281182502599897955762486640739358914139930219789772397624867663664153549619308519176987307563650085506982274425589010612890069849929823727100003599587633465685186061013894099187243233515173884795616015186299126788519715134421791887565053122185021580568235648558648745910353111834267062785797882516117252719020626052925528405976431534801853674893110444501759545853493052779564028951354601998493947890498712145524182536528683467049531548423121714219277126604054377477167070064401645247742000277943319885521074895185463540907046179146661427989733084483121888930152606404893532303779193197528667786369455526390390753923674700321811686154727977899085387841743064399458950046031571857962524664307903843818221834671059384581315553513990675582406720088100622365425490218552278670127118108945507530051842725454722545947107671393183998378978817742155857844170768248754618413035187001524103915330445008640688609551759196136619818778498186355656117427800727618880443197540473032435422783363811278628283974807447962619686144839943031745163784115557763288248469088160143778282484033303254193155291370421665164962473050568943438392571828900163710194039249151297930269553101016593997307370216746592468528820988814318453885842392988845170924010845929089935849009230033289259936043294011705032040599452215912815207828681609630481871438706816145452124537500635676142586451374232950349265515586998645941529320585457466053408263638680094807157489659026312672452091376645543624100374099922117350955462474140609862527875265689712309113137563607645683420437192485760156387627071840078655000033443422358525840970385422329548798644853389641622862755632797770898316707851961124499052925170236528603979598674993490412069258443447853762367518899932262287540256453445314702175624367723734115239223641094170378647387804337959921214874156188422709869247159376200232531552029276186101314961289546772862947312554427294849972912459215373409586774501)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [33059411971728812840499,5709649626614249296138148410433481269199246948,220050179073383096072574571,5709649626614249296138148410325377285687842466,1852178347179907674736493795025,11329769583413983985109123542917626570556610342,23319422911065019684651,51629088956142175746860692724721299925065930425445131444590389,308310915688318925056415548,85080734143406172115689785660422919999,1274166735155694079635761696122598068000576,30587141411496276097635085271471939,25962752021863695240961919449339716,305895130102515090966091591,168165922035884968219913649802725496657,305885831952626452662228819,257528946850100063522166613,1257898213499792219662293145431,459410260377623521054332761,291384329783294536016402269,2179001772729515266772325406558,1862055270388235384555915581279,696978714186270099941170210876477594900321,2179039251643928925887216883554,17850382531872038398223483368839013,25962752060549764298607201159255910,2505855422015125207673240852327,220051213172135061398165356,256319134397628254940501871,2505894106755909155866428512112,29856974723799454220597860818655090,3783299521305122741461758973812,3723878398533530359980925163384,3525783811222792113366019250041,10705577402893766658871818052990954443569305466,30505942506474107692912768907483003,1350402613336522240233946066489200364623749,50825570894167431761128638486053444219821355202369572971419535,28383391819388732446201602105621287952073430938341089477819650145994971068,990970050079479301606182272353051282118589,3971531678496275753362065070014,3971531686171130226301956986815,3852689442399733719911641061312,3892303523656865888708413036481,66503900343717488018932244126007916564590887114691,990972708859989429932058085208844562208708,990972709833663945243910389796644459845573,92451041015859833513124975723189467766222573213666,124962198911472388037265513114417764325,164844069010805937528557847453176010747,769333375979491621452602385035749950132822651450988540,124961468586264286919503597247805822974,232516856279793666410057690720423021858231040114677117355929475123922104260607]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 77616484097611383882459597582372675872355874627051063400068587562713475128223150785310407920391072884793257887921774795913384417884384649623585619858811376548606437588567425988452597906205845613383159899098345634828910519875528501607689799900505071715493045302975280895814523514002093833473554597202396731263312564098599591167884323808737986418777555003552300831858540660481744200015920313900150955496632132399138229462261943173157346367221207712110779263372095024576960661053704072502250194127707666895393456224948380841235666701210917217042300068008626919290637951009614257338189319031793413420910212182330025353188363963555865007312266456160708437007654079214578328883491490919035443177488118978331041517758781920803066864787566050292655536947751541386205434609814954608289836019608319673963870696892546890622010301947952859594487929665635733381618907707728017609936013568112063638657960515489119484870932525974634122826449158478094224040770195731142971834298573965183280177382305594693207713390709420741663939247327278268200046435131695734924035814774747133204596347884637216664634969910121749259645752472820267360798477258616180218978480076729799648836976576192120407400399095638619408510354854154581308208617973459406361528517501953281557049615037187000351682679236836293344722478606680408315988252109386297201999552087985372749486790554033298978181926622305403447729080545068980666198113477443789619350681218271482705560757707504391709143603860814056245632099185512067377723270894896828599194434663642301624909266476393035994559921682512324769535829597895612970942148223569052030568580963713841495490536555074426160497050600027260722056033758160585796307910007367628453945690250269387879399678490499486969046598993975512770541228455220560271947539558710804496697739380978851683991670554983460277012332972646921201472300430143968741418083490775439510032374861998152521694806124977538305171392376209353513120969548979949709947291217216556309981276459167970426725401281361165797046445349176123077669866289650960535257332040458740211573874080458575919565689599419982031396396400894323470886868680497350175369671770921375779574055270537047218878052437744255746409512633659604237549585337413000202002861314935459550709032208969810058184770185265333895989879154365900107396414625860167540418146129575495756884235961275202909646869638090917057830271079123984516186553709562546013777455593337386193627091636589091005657429437955913438826065938483920195495554832010666889357050751898831075412588843038046987900348205238774794978868270590080262084113198696251293035393869206439535365525646700543218998719241462433292649340481937151015970124683268770858601344219839852127247568935953537856808212277984554500873458035363270510092102996038783774930893307762537402433736289374127590549132811869041539920652858486839354864421658412147706615857679564141202212863543197438543798974496836707533501791488304760943653031871239807701984572101502655472027863819701560244045445618098801650622877594914819390170970398191004121295896747689261901585590455244445652)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [56377825827973983311876,212686864880023668691468349528762783753,2505873560772521987756034562059,9817805463238320359483404221978637,51629088956158252487878784642127771873582992265144961762367671,220050178208687570913269947,37635321559668350359740,2238410805652417506825185892553,20852842774919968578653436318292177,29856974723800044570495393638947191,222469064811362123680356728,40640920287933584520018629362518219960070390442268875759273713554962028936,3763492480381408787072150280585,24096770406034376672878052190067085,1274166735155694079635614122170008391588238,3525793483219698919139366246802,3783299521305122723869572929942,3723878398829110672297156712863,2387020429880185005392179796391,36560979437936129340387350537876065117849158392203407818430888,2179001773910124906287098075562,18986563948293457736772857534028203,51628966320581042013694852117960604943255287556079348035656108,51629088956146925850189470144511693316129441071742628285159853,51629088956160079364925448270775526479623887618919531678046638,51629088956155694860013455562020915425125738769860563880417711,51629088956157887112469451916398220952374813194390047779232176,422945496728794527584344437383134046887447988754723140558549981617,31436620998791220074930,1238086334215693915647080962483,272037974534283957713115572,224887063195663911731534261,305890112173789270858406326,20528066654770966620630640261536183,305890554174958949322234296,3723869934872273547237672098234,3169263123504034425896656476603,10385802025136883935279261779663292,10385792179652536075982462998845885,10304702164991035048625535794321854,10142403264405468647333385704085952,10142413171556249846133802480867777,1274163414519811667786179728862464974723524,1023690333726329193715156037872168751274441,10884005153190320713434165346983912170620525004,3525783811222792113367361427917,1306833179064180499141637889542719681534416,3464771154706204543100072311412368677434018449931028220987690638940627,3464761280272789827137202890498056502532471276308906799948566816397808,3464761270430049103768635929467183094830503300530833345229663593863672,957902893807093658378844578335134820460116841235519995,18175218016317213327553280978229757,244588336937369965121498370251640838654,2003667656190934754275314649138827239660031]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 247246196671183196312283251592446554913795808350789268591024582885081227284302497070317366150751307852551739650088355745810011346135366579626864534290627067778548873950357144282203227367133396544791141790667665283165137606338764923415724642699851264573558960970656128553097113340389392554559386470564357529800229880721777472548601679360065436254384173010417741274484322433845099532492511437327984959609094052879671312947949023225272141381023987395033924870149240861345944365162563068647621920835482631038501307886152661360605726386010881567689169627945580334044967479820054727264044081680573150787084484015841549993162549244403426974729492939354443549251555342293867145174767058275426633463484496396760709017534922190253136767788542651532986680118115152920584342807135458043340585241603015281593126527001829327783313194758907967031015940947299637558778818291750951635429377750309141750946722455663546178644869452827814738416408519255235666815643690748300041955041104242924954484811912026909157796613942520726701327455517740194421537203264965096189712375826212023342359756081673804661630505917639582121907826097244716687217631101798629083402745953485381205423006471508576249984828817862980125114589258068504419157592039914116123498037743558197543260228469382980335872898408098626289824564266363743415614799580282589428917376161162552449938528628687100107969570734174049271523601503822049147148740299693539638014576676539545720034939828662053089267461887787337052053202647185598397370528069624103746056336101058963016124004595778133184915533550639158210872916813739916803303891018614993041129170397044452221179871216558618700461023519913952796170058319036955490050289582521547314569928396569484103240523266070181708251724260732770532436478983042925672394851614473132236423861613993475075508376052523705171165126424948126892928706246397509340286894180562392819006424580979061194334967606534609618396448151208732898966659079225520087428468615049986293054993296417838525519580386892252596143225338126489586816892276391708772292330188564980267850534983611098770643354394175267822246417888341068798252841951706117816092248392316348930082090237699882514705676740398991129680807559409685753850341902563983445038939145769317802028586034403171983463256358740777967448333071747725620065630167702601930383205089655008830317685686848069373865571653451830719852161184811742647537089659437418776686377141111678051132421360844842027473279540157456684540463127858180070494378662012319900585163770462076829930108456279623889484316650491327300454252659134768469371402873046038907785776180511811377359297698211639543922724635287056503807616211878593592948780500865731080033232118786362233821714367630893721502436417544298425420780770376813871062765701977304502217217947616515262834987376938412939539672671203309482804846024730176241863217893606991089967739859296488706689981633725658884644517801449779873737734480003253283699288652719196842709232330316767315374430743249547095832465171658781106826541776563306523138798033575028206486775715011920168554687876616914705322135214626019706352418949108)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974733472189105285962174601776,212694654167206210755874883729270446713,3109852884902137712962876283749,2505855422015269322861316971494,696982703249649508479343382827343434718195,6302364036728338949193621246424430587328970304920816491510,3723878398533872721526152502264,286547594045669227934456825,1941308821377711254501098429434,270826244305052601908141051,3783299521305122776650426031101,17039478995369703277653102420427655614144355327]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 79486794465602988948096492668577589587692274923422156705540949838544179531904850466843644046528484312928770104160002063212279728119699325959827879962732389086332133195352610640967402690299843527173044466713462264483797134381742269035865990711000998251664446705242330219130372436946644462984440370884269674498102614264898899483270537386775999776619990551102872408897288258372218986477191398876409603226755805432421690029311793080248816182615380488893787335291319235397517340734310317118835105641932623055245182004074367962132031339956310886365851914486555158145876663789131412870998972057660591237720712421842016417674738180078934647593957041224698087434040302564058265512520594084640846173476045212157914970812373605068552871984870574471509573834848566080754354999348939186914468730531878195200535131421784687056603166723056223929082090194742512235651021225332631674290749795612243726419086638608767940770861550268706664117643175105237253975945160439600050633113929357050067204147234869642538437631701759822597195644312082988896336403569061909712545963880800976157902941676629730058995354424842452855849662385582552536104064867881639131566347917537033284751852235552412937970418483795308774618990812174893108862683792733839432297748602593228713868526990856938414373605115036175543196942973045998384712933167289110419040495081930112997425040794473659064439107677885187647948608518861522772951125657595478851494506246751707960049527707830727339090151288971462620309532400949857137419899882045563012015354345496858401366037684895435890994696069633735308024040345823746696563376655104143859449972443014952240567399684019693818858473794512209962853798294625476141955023442110677597703920049058260377826853432718458044653473447544657732325108839577609612219772058634991363263025862459124963348600827574812418293031166101303121009370968009617132454795976218057651343227646947312082152143112725864032861848060174646339096194886837863188725710765874636818327077642877182104044345793975273303721113856021805157769737784886226093571208982231005307863288356409861987198892349925242991218882889022357768543284894816722978502241490596276976066243662311718946215747407370280831255192585255742370115721064516191295176319452921486889383219160951204395588281769326146245394234130799934803112665897978956485924393948377773184011551128489051932548117937559589369367006170545295395463513675918660306016517346985392731403095346317386125420743798413797480207015721465660176569849392540182285275541439944566464729790549221304684457325194742640325230038618085801786889416909932037063932422993772014343738466888404420099323943713990632922753557014965154208860328757955850360331439851170970630019006970248384208069148329343025027219232182403761831410127482606779576903322435351085242490867067384173974744946831103315063470006534655457618027418147207748739129601761588377274101700543858421157661)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [305895130246680856574729221,199392961962955412395102782254962547720,37339579102378276297738,6179695547232144191066209997627849608975965879749240462364,24340010744287881575528233358892062,379619974628471217819819039,355440572648317116497337379,7356864657108652269365480748969000631875487073963955330086,197400175179536548943342957997673552935,1065671462589152694146249770620076824240786870096927795,85080734143412216007620714575462931512,10142403264402074392356437288295482,2228539928253491229706305444925,37634745028551598251071,730398604844693695920808088918342820329032079394511943,3723869934872201469844639751240,257528799168047884085926986,51629088956155694860013455560722484674082227404433443668663371,252583825181264243950622304842397555789,51629088956142175746860692723422869174022419060018011232836686,25962682755250377431154673724070991,6302364036728338949184316487838122937200821969424714341456,2525623776132164058744773549137,1862087914927247936883016473683,51629088956158252487878784640829341122539480899717841550613588,51629088956142175523847780266589207108340602234713465756621910,276870874412090385665236055,228514579515317749940624472,220051213027949479881743449,15254174675439290451272799138225242,290170534095339431124180059,220051213028015450579410014,220050622912309494549978207,284125167217568701744553056,286542280680724266353040481,51629088956146925850189470143213262565085929706315508073405538,228513841627487626490944611,220047670820741763420265572,226095989808127577186245733,220047670892816949644237926,51629088956157887112469451915099790201331301828962927567477863,155537525879464717484478253776971897961,484806113097689911299021934,124297584963107204407077603031760903281,146230333710996840578114698707408919668,92082721477968882161289089758597247821154421087349,14929656127824607252775048668650614,46773449806566117454382389978762281857601324227716,14766604454508719723234773482740869,473925781585963740888243334,479970410684036886761774215,470299004127119853364124808,489641817240953920159423625,484806114034561794665290890,475134707477644761267641483,9612937585882438922773443655823997389477957058212284734605,14766644073426270429672445659192462,2179022326682076018710340082832,82217853198303752681032707773141285981059129154708,245252951054120384636087392799660186774,270826244899466171747703960,1941308821377711265497288449177,305890554319074137398353053,422945898561475101607927820474581180004616715199669767445522193566,284125610047548080298368159,3644641772358171363414600096928,4090307440055771812398194138273,10304662541237634246401288803163298,422944491019293103486713206117945351711947506989645014480069106856,187015879487113025487631811926251118552343466428621047655995891147838205028195341631265964,30505942512520507894598563736067247,15254214270175963456093280316824758,16950613574683404086865992613036629091991985335,213351479155282402505678275456600939708,305895129976396709213674685,1361286997753582499129568070519071130197184,220051212973959086413126850,422944491019293103486713206117945351761523137885899490809932455122,276870874412090410361625813,51629137996019579325824912091121885878962344299359879380114902,6302382017951302460230340070547091016502216341046936509911,51628966353505750899485423754494630547037583364629093539945954,3464761281477993378292204995256525045701111327611100111210787131137525,14318423338332930596382552747579418623942008319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21107767366274694644905386919070500814497967406757619389546391615911451018897821499967233780546517318383950122756445097232099367874270017801422337605991668423982429448782373536492467408727805761003931863776418447493720659430370865010587387635522639501450001171132497472105786970965656275797647392298263921776153807773862235720022813567299439478279055201880048864875266656032697233301475676801030096995431151637718358853828957079261600752044371712294509214420185519098549803077267962286967855644973898248369174859426187345216377478102747190545600362673860683796317298472245200901293149805121083707312424893575415454745226276606267006262890891470013794852443214783458724136883544041665025871941986261654846197111564647816154235804674562870229686046008783659580745440020762070725524595515786052283417386446896270196763437176120040720776868212209349483676991634958180083744911101886278137605051626265560400035861684123981247721253904125202245557681030173735989237195488799736139540863605209556296191369553280461794474815582249543298080183050683404737774963953285339081464321381332923698341895551829046221454267383656141069441773779833311351442490969403241777438564238395360147739466373234979934567380353312300961921707774197482131716708707234067026236410382579185731678168278972250444797157308112973925675368025113574555710872468257836790783944276674863265014737715243175633231507167199464802680758250524745166971898413281270714487993852856290716434781166800395322328890672334059039692020070347123712458682155095188684400459320093479520096005255094254388002534093691812868275977403048940544210730423724103270071149178774568119561838176962842930922530608597890933476829553012905535270187606366149436375955946077674730348462264714802200208066298727046917639425977877454224617481608373419075076470102427902034154873319806063278142430092224092576506117400051305443128548082654242049020898161045945213645514243111800665688310046687973502061656617661197034908062357682192729987392393127380909668954124409571085083272126334677801162254996723400498848090987933152140631499670992740915200741908165080373288030029452782227634273909291057285179677287313271573735422347959127607669802896529484919975597380395422015379292673553670289182318508335811144556983671627368780829015344721419589793194446291893676137276240731381877915760420844000865362129626015426603590194093699447769717456496164053186838013154827977716223005450683172318528671702987691970798920606243005017936296161259145361556066494776112854010559964213840300377703019359349307692921475064651046619658261307614335680302844654325344014155655635351077541586190032679346457102286780324805563796860072199532704288437539013516165217667605644485625670983690379914729107392163750134304528079991263703873941437098043724836791469331232091664307320145301147263779298457076334226844727164904154436677568402081045356698981819332798591334828592879213195300456013079953594447855762770211052201563740492127047675573122104890716678047212468349943982097929984332590655170196705053216989673810005150194430083808365906907103293316292877760493181043620019604224929267707941173443850827211584185610099867326330807998128686386510006512606305027224887467109551167164787004051675231737602510462560507940469611840896578932187160412942311187221783203202791440732193015704908992031562164463337719323000582792823324)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [304682366927719370751417894,1862087911828140880508190334503,1225141483520027293629661860130983146561073,422945496728716704083658204128325706553921646732702043467704213049,15254194489735097248571865173794362,162184396035040969722114191172417822271,31436620992189586906690,2505862675569754654075947458115,232516192889767260850007664329818554812996168623466817161659063829926885236294,422944491019293103486713206119274904305572273128379207623812357706,20528155833606477321830220502343380,11374605194063447004418988433794941908554555104,28383324327364167584229451212046834733990343494350873213594935857933229793,124962523350801512203106679185605828322,1361286996617747753074782199212271294160611,475138103047683798675955428,220048408978779093920849639,5068986698416298563063526301490316047187872742942889551552548210253554,14766832280206793854756993091378933,220050179884031031415348982,1328611913863093764692756117274763847933690,124297584992833482566281462101451349758,1350392644126543949844584824725848408334082,310731423892980938812464899,232139881090491981160161028,769333376826974388830205893164862336748111017893207813,6302385009277280668004302864482765859261364281932340568002,3138931042638668648057498573878793840502591810087566843865,26043812393671330495384355800752097,51628966188878552671707010364980500512064781883085035039301604,3464761270430147186478963613680488610682987547808040475853748635475964,2786753772340161422806049319377041688391085356417184646958477899834841669960867839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 38551653973765340611027806643389349185220560857880289936757094909653854084404113234898737237734923761648276010294596829782376809383270591945923404666134054254219133413944611232747223880745995582254026270619975130924324609985476665093057768240851911083711151607452892628877936732594688785044049188866403782265300371162630156594692838908717442813721607144845074358798312487221277931823429091416945151608752712166132160768350698084491845747934274249571421635647335497283214224508592629893959053541287650633173219123504084740803106338296030140412650933634433029367091784298475126608886832242181585070981308496560998245806347285803185170336683727024364254270070500959095012425981212499366654254462069343509428196670056276711031081789114280258634390368752833538288226250383216500421807377584065842372254471838574970110561951370676629176798053737167407239514002435406099092430158238498198359774681597049053221022773871934566501241565603594564320543821164670214709342786407732623131319223227711014693260123801767041402874529508477798222253087122340103712669612735068049637947126728475793364544241772575440667575333144413213517215148525710794634857504815013100206636441985983471610399044643777840962184782042495984194656708910265227023655619889158535716664792423818148267816440357676829725810246304899355707668426894960643923721961611015806935759739766850981451140966708419345624926423355811464862961375056091570122480857427052940685547384490321747353582221891107352014540489478177718480173082555132485647959225772839359296128100615746279038871190900916941956052081136604344588954179777226636697870539444320455269638066918619501705401941018315436795490163163031954768658392758417514341778183090937572296979839927494454339572320254660232260353276862005180549696863791014037210700815358199829652907988248110064674293976223514962394070199993824836000762991386232322328526910976919039601873437803446933566738659584869646683984956221566524354530605717473205635658953624191141579350921762411832937069000364755364246432867346090773967324391510964739295506306410308776068342652495394349654709409273572725990045384846792542615550784730990765579348649739031334882540888283879306883694284515503709135664716144087371771457239488837598852054967084921795958720500851094733375748612150799762564646458915326761870376688602971174613309552553954104772047412981133157476052042069270781760079796541530326388227589208233468400735905364540614919523446000929435275124514763098316127770020365350218091643941381272144409461602013426953802471411590964954464516009489694367258033447694776446926874455638107569108564633153650465965578800961716030795884390313354350542045787427178933295753461007657176639406203761365096614658184098267200705052480680776778310320905037463062942579660396499795291302919030095328873667424548970399553835788232099152053630767939978943020689021601041355600695101285764245556676432779825611113676368050061962367840807383061768497115881595862544701)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6302364036728338949182984663693908753914157944712528699468,1388501610441178934262310372468344152072275,769331547452189813132851133769302116357522213064450237,84415795537790889139951893779066429630,422944491902040466945354427456545868900853679935468815907279905091,10142403264407829938674408676041029,51628966296635799187665335382878866992262753881776946364588424,28383391819387125508157343115122684092819185564767836463756048117701845503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15882232504575088329426901722018031671216141919184582367998321496501393906697396276188559981454582821292022802784861307596279349282178145319555429958080202123547867541820942373541675033582522208656181529146186315384149669610692452529859855067724487653632877863626262757237885571747402900089981144088262500407617248831930052962746387596180884681244317903365506700064433556413485680119189111834136799889939891399113606148500077731508002424658425557914880216542684893180307477709799027700029164166613748089447764348832916044497056299606199532867764102124353156330249617297822562741053930817473802354399172917414418322381899278140592551087817425263992971159383514320530786217485398532986910595265692754402601172833970632329405451822942347822351553358373082538592440329931403368245259834869411506525205992438493203135623825494226759910874439405921611116712151009037720458911767721276407426914647520043944361910042628956256122492416645478869309342198566629420471696581564017802790558998747276052599340590026259016585713965222886557402882278892170210702052571104921677081970210355817725619604586323223654855883630821882158059500409191841308384977661988420950827586023700469107168442121019448212228438561759429680726791834813063970477953962747259916023920063838097625819908655457535201229530392020704809707113812675336922405810703177347547170374705545107795202440677428672958888598229008807943139334592944489397596497562353395259281651596482190114019823873993963760074857387708629125913881872341351291899189521973421584705128531318491277106764494176585388425027061195304514927881233977621576291329509971365313528312000872552583310466977198055522399727883136045845056074985208682987340559960870645592949629195793449655191828301571022292738755179100452187078115294767263598344637204597003472114123447758551467627881577772963775323008242762241544585944840755555365062782674102412256832711515330968961999206844367050974261790061509216226168456478325272058561372018025888117993277281496968213250153904166368519202302770261968353099294235492252606345472823113993738501284695425277334790405164152250262376127263183372376474932194556452278080891792342785074525335073591771469938837318500813853465496516428528000243526603249408339976009295625691433406441871672716004686030961773497388825673296035412833984454243268695488710736847922180076767197483460473378216420713521065734388441268237726108787224834996478883063305295295386723002720710286905268581532468559508539258056419931944397936985482833358285861128043589064318902836978640589123113100325411468195146137921643070613213517024628528822897898568154967136929083428647853253140873642904382560049216361415710299183429664659473122898885442344397544878054516939479746357838010593931939999570870157128406856646264366604645131815739581722009535891574744647648045778959407637130936369314558653)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93912542413597389298423891352058483707987809837630]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 63 s9 8704 (Replay.Compact.unpack 63 8704 779849802973210487658624299461492043561913915386229567848645318639795677252493890449569141053197103470920636267022072709443576043433169262474221478854406240269094584884238382331633742979268559976709526628324470450301003530157203696210437006666864971944968318727403817060184530524824624302647378564106168875399735844705464716314173098329357)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886380566648246776419612602308925950697463506534400 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8766
  rw [show get s10 8766 = 232036491323215657241801590886380566648246776419612602308925950697463506534400 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (232036491323215657241801590886380566648246776419612602308925950697463506534400 : Nat).testBit i → i=41 ∨ i=54 ∨ i=56 ∨ i=65 ∨ i=113 ∨ i=121 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886380566648246776419612602308925950697463506534400 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886380566648246776419612602308925950697463506534400 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886380566648246776419612602308925950697463506534400 : Nat).testBit i.val → i.val=41 ∨ i.val=54 ∨ i.val=56 ∨ i.val=65 ∨ i.val=113 ∨ i.val=121 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
