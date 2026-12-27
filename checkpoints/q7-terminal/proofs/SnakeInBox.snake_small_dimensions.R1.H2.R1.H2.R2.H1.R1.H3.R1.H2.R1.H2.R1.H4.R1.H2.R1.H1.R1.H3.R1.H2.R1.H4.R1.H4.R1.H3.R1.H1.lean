import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 18143082831885))) (.fork (.fork (leaf 26940249612301) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 45631141994499)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 98416291111043))) (.fork (.fork (leaf 98416425328771) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117108525670547)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 7822230218758660702340))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (.fork (leaf 47830836371475) (leaf 87421443301523)))) (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (.fork (leaf 31338296188949) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007061) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 18143888187405) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914654638235) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 103914654638229) (.fork (leaf 103914654638221) (leaf 121508719763613)))) (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 8117288054694580748428) (.fork (leaf 1302559) (leaf 18144022454287)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 122606218043535)) (.fork (leaf 122608365592719) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213)))))) (.fork (.fork (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (.fork (leaf 87046200935750735069642768) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 55528894275619)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29139809902597) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 8412526040113556504708) (leaf 1368103)))) (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 56628003266595) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (.fork (leaf 127005338427555) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 92919941079177) (leaf 97318121824393)))) (.fork (.fork (leaf 128104984289447) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128104447385737)))))) (.fork (.fork (.fork (.fork (leaf 128105521225897) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (leaf 26941055131685) (leaf 26941055131661)) (.fork (leaf 59926672416811) (.fork (leaf 24741897609229) (leaf 59926403964965)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926403964941) (leaf 59926672416805)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403519221931) (leaf 131404458745999)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 26941055115281))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 97318524526737)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (.fork (leaf 1466419) (leaf 63225878454323)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 29140480991253) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 9002839869819446395028)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 101717107957911))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614182553)) (.fork (leaf 67623924883483) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 9298023808194401697964) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 69823216705591) (leaf 34638576082975))))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 35738356162593) (.fork (leaf 70922862583857) (leaf 70922862583841)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70922862534705) (leaf 70922862469153)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 6912925767))))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202)))))) (.fork (.fork (.fork (.fork (leaf 6107537483) (leaf 6107553867)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 44535388921869)))) (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 8855378520966094717072) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076821) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136)))))) (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 122610245066955)) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 53332555767885) (leaf 68725987057749)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890978005) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018385)) (.fork (leaf 53332690018337) (.fork (leaf 70925010329681) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))) (.fork (.fork (leaf 1876069) (leaf 59930430971973)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 128108474179749))) (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 135805324288199)))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821)))))) (.fork (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104127590605) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 132507192074449)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))) (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 140204444672243)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 70926621024345)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 2072701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 139104664527069) (leaf 139104664395965))))) (.fork (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3211529) (.fork (leaf 3227913) (leaf 3326217)))) (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (.fork (leaf 3162383) (leaf 3211535)))))) (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3162395) (.fork (leaf 3195163) (leaf 3244315)))) (.fork (.fork (leaf 3277083) (leaf 3375389)) (.fork (leaf 3391773) (.fork (leaf 3359007) (leaf 3490079)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3211553) (leaf 3277089))) (.fork (.fork (leaf 3359011) (leaf 3391779)) (.fork (leaf 3424547) (.fork (leaf 3211559) (leaf 3227943))))) (.fork (.fork (.fork (leaf 3326247) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943)))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3457357)))))) (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3375445) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3408215) (.fork (leaf 3424599) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3227993) (leaf 3490139)) (.fork (leaf 3178845) (.fork (leaf 3277149) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (.fork (leaf 3318163) (leaf 3342687)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3457383) (leaf 3178857)) (.fork (leaf 3309929) (.fork (leaf 3391851) (leaf 3309933)))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12885426183) (leaf 12886007872)))))) (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199))))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 105563317338136) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 95668115193886) (leaf 105563719991326)))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))) (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 17, 9] (by decide)),⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [30, 23, 15] (by decide)),⟨(m.upC 31 0 [30, 23, 63] (by decide)),(m.upC 31 0 [30, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [27, 23, 63] (by decide)),(m.upC 31 0 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [46, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 45, 29] (by decide)),⟨(m.upC 61 1 [57, 53, 45] (by decide)),(m.upC 61 1 [57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 3 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 15 1 (by decide)),(m.bitC 15 3 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 16 2 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 42 1 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 52 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,46182978195470,81367350284303,151736094461968,81369497767953,327691245096978,362875617185811,433244361363476,362876690927637,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,182524567982109,59379802542110,332092513292319,393665164447776,393665701318689,94567933251618,94568470122531,367281180872740,376077273894949,499222576205862,376077810765863,499224186818600,19596021801,27651706922,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,178140481753144,230917039886393,230919187501114,230921334984763,230917037920316,459649822396477,477242008440894,512426380529727,442056560644160,477244156055617,512430675628098,477242006474819,512426378563652,24430153797,24430219334,398961164933269543421546568,58794086473,63089053770,55033827403,63089512524,63086891085,34536232497912903700559,178141555494992,204530908565585,178141553659986,204529834561619,169343313154132,239718501879893,204529832726614,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,521223545458784,21745864802,25503961188,29798928486,21206896744,56109797482,59867893868,64162861166,55570829424,208931102888049,477245766996082,490440443531379,477245765030004,490439906529397,490439904563318,208932176760951,204533591281784,208931637792889,490441517404282,490440980271227,490440978436220,244119770468477,230925091967102,244119231500415,512434434576512,525629111111809,543221297156226,512434432610435,525628572143748,244120844341381,239722258862214,244120307208327,244120305373320,525630184984713,525629646016650,516831405510795,31947657356,33021399181,31408623758,33021464719,31947067536,31946543249,31945494674,33020809363,33020285076,33019236501,26577834134,26576785559,22281818264,3664450022650534889795930886297,66311590042,67385331867,65774129308,65773605021,65772556446,67385397407,66311000224,66310475937,66309427362,67384742051,67384217764,67383169189,60941766822,60940718247,56645750952,302267762492004626020765865,274910391472298,266113224183979,266113223659692,266113222611117,274909317206190,274909316681903,274909315633328,257312835670193,257312834621618,257308539654323,556419732115636,547622564827317,547622564303030,547622563254455,556418657849528,556418657325241,538822176313530,538822175264955,538817880297660,279308438048957,266113761120446,266113760596159,279307900653760,279307900129473,279307899080898,560817778692291,547623101763780,547623101239493,547623100190918,560817241297095,560817240772808,560817239724233,543220758712522,543216463745227,279309511921868,274910928015565,274910927491278,274910926442703,279308974002384,279308972953809,270508584964306,270504289997011,560818852565204,556420268658901,556420268134614,560818315170007,560818314645720,4107749085576597722,379611858025047785011482844,3723878398533908715133967536350,33946116849130403926241,35421892403824187412708,295012731564574974149791974,25962752021863400147132925538177255,164844231180928110042057451347925373167,3367337155829698736959615799536,30506011840789485172599468301488369,311907879299243541086212339,23909610725211147210996,2416152822,4026765560,6174249209,10469216506,36780085500,38390698238,40538181888,44833149186,3490025732,4026896646,7248122120,11543089418,37853958412,38390829326,41612054800,45907022098,129756600832275,116561923903764,116561923379477,129757137703190,129756063437079,129756062912792,402469848453401,398071264547098,398071264022811,402469311058204,402469310533917,391706724319651455163306270,391706724463766643239162143,31289353326164871090464,33650536567599693697313,33650680682787769553186,394124871286943072905269539,33945864629959086248228,191337842970917,200133935993126,186939257491751,472847183614248,481643276636457,468448598135082,481643813507371,472846644646188,481642737668397,235322603573550,222127925072175,508035851194672,516831944216881,503637265715506,516832481087795,508035312226612,25962752060549764262585005237047606,110874169655,86178107704,3050428136091370625695794991417,37635807919851809476923,379619974628471217820340541,379620269776376397173166399,305892768649057683332469057,2079954478262363281442927644994,3179184782133857213496648732997,111947714886,86177911112,110337102153,111947911498,102821105995,110876397900,3050432971794649084212494340429,114094936401,25070326037989090763931326180462932,25475964284228668315065503156441431,461828554846805744978694489,461828554846755158853521755,473913975381508598435877212,2476177510334555939557612818781,494455678061052546466845023,2535607095586705494856107430240,115708039521,2297839181240535331792960917858,24339961177120204072243441976840548,23041778044314926414897535674814822,295012731600610359648588143,2060145022143449308805405741424,117296390357397353511685126152612004619517305622897,2476152119350389026202514690418,2198811231504886504403895882099,2139382855178826834701491671412,2436553755900015486631912182133,113021456758,82956423543,116243075448,301056917940763964056211834,24989077512599129068293972283920763,2416744296976998214624686018941,2060145021258005580073207730558,291385511383846930658562432,36750364204313750999426,20771653705709708026163038458679683,295010370147117758516138373,278084965896596592349352327,291386101679666085457367433,3060342529211794655077981491594,696982702843496172789981111226480280605069,110339330446,102823137679,2416750342639168027681126224273,113023685010,102284235155,110874038676,297423793991242605182685590,2476152119350389037211321176471,308311653576219430940381593,1045469068443875006993270147807826942661033,28042366043830084112811,229723062631056051436032428,229722914912994870753530286,30550979072081988686257,2535602258997767020459779199411,1208819892635047853922058144707430148411830,673540711636446077992197927454062937424554159258145210,33208120860016988361147,12846432577155258007261554118820531288676733374,102284431807,3773395991840173693419877044672,696981374102783336584288512231770890441153,30551231273664879989188,15416443854579744614076152982016453,20690286317518332159677916271907271,110337495496,3119763651097492908273139454409,696979375635865440794415236090395668845002,83086161844304760700203810415336296909,478750269027835068952154574,304681923214942141158134224,9278231690920500760665839330852634747803472338,718439138061593769295653324922737709838769374166716884,363695078315872056409123240411068246485636812260229430406212489706,414711543958332751684991706124585401287289698062113592652620796415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 189740434878082993767102289477197286285360606705583306070517819799694682049007231257364098029099123930430626046336671197419511784527744909867589225178899717800166053704694289210872959878795744563453313949549322940856602469074575247849347527170276929397648217377782080429528511915941865050633628397365868313206077071045520856478393507445861935172701687790387143023029187191884388665027260052502145259213280462526040879594265584117954801335631783495071551244589673462378896828172385148316197742160905347473329228096113743124757584752014339595084051813078050233745844094777135171177398834177316522317577898560332091201642625160262616371003091412839915496202268206682318642758694322913184078994919908651721160296959309489717245189071573568568642956773002028048466129660782279339560158502668062584252473203291445939520790265840253125674844198390490505867399673466508849478609549422898270522044419424996996388174415908632805106022624724099009203034242174316009105787289054745495831231631689242302773297379524017009726164721057040587724456045619318702053137544662506637629770688000753701370513007399578158704128544960750430059709339726034406652875540423040498066583736553875464072574103587445363635856556232451576232348913789936224891186756271263616137794785016549495683008670920164048295863425666471611199397341916154181545091332423670485774116896065404148668527867738028146390546609816165975280461487994171934279932529940372515868127317381127220082581929523010483408998055847297049336785101441207205957691225489598127216712685538653669418683589356590229758851736240958381523938110539369198096897013662968753415774151402327787019583253317635213562398679759321709672999430817939336497456921512791488326033707803368539819761061942476819974302362927284679016141122158143085313313455644793402782172078838557615093503807785877424293538305602967058211115896509640427593987591827281755744107957657627403535716013308939300776112153919347717721059396906906825399576812718818269928005957850176087295524443676262329694578665018919027684410458117228974486399254259837747078961232045942199357287374825957867413739680472411115598473717077470457146841663255890561423995789641171004123305442561906121369324911156877222645417103746452529395165334570682407044973388868055365806290835935178951247629810015380451536783820918640048220898634217037350126959024606599201535136049741859519295087425337517223749514503936946567969993943285024855598133730214572193419417053117775972415083787677734087418278457700668730701219759626534331357604103195736921877682362670075904524955228425224716305347806152604318199908918586116552758740997973352697436437140687039180311818730339172185062617147374759132414567891113267250017914407026373746672529628739133572786424963896807141123602225380501470598951187357357228446571195432812957671643347349785854749689427161392431508613613013496560747022306365968714062708965548015115030040280797516812086575687635786428910409604143850286974871567231265824043268024058801046854911318789356003333540666881547254655038928586301935810610701723519618470089937665437871710586283096281574852275603616198428101002871808543092788923877230158310360778190151892312257203131707195985200400635036349186043276779332627833169544785619938914695982098429265278119893415786221644085140281613657211972849529631441949130927472853271264226577613491470892282487860368822865686100931993025938696870548107798242563365135113010732384159596407888874824088841272278662536687329876020329507831076225335840935379711545768319957061616633588129360902179486576518751623834596542173098248878016799563110102961539868452708858494432936646374309751752199657417572408360032547594367221023813502044276006787020185640296692960169428058639966094061453257460310163527022035833356229911816921031700195676917316297329641027416645100883661583276439747634215720951334157080243776235090271317050939176297302813399319480788560557232745400215413709924632185486682699481028025362284349390233298737962959426342114393936236758311054623327350690323815653684998709025815321484500288119752836856474960284292819790217112955308809453874337375632842847080771656815863747707700313095495396874668247774448897430662798384242864323244007943569410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [484784271504135513069195817,23446762641284667271572897463931442,21012873488846466820699227309609529,102285480507,3819501137640591933,38571147885525112004515547782282145947763697195490210583319202,267200943162201960253231780,2535609512110016986025940718247,295004909280271238586569385,22473206980309387091223429402202800,301050571450086497807700657,2525627403204806843238224007859,162185370026511246986551563982979011252,113022505653,2535609513438380717716632736438,27585225980556892053241357616452279,37783417958417406104249,3783299521305122794240196154042,308303240906006947791934144,2466236504464184582819367490242,470287788290532664729211588,105505985221,20771653705709708188292620749050568,32616671994013257274057,1938474340153056681989179226570437772317387,8600633083084023788327799076557517,67797605706495997883648211980384342737,4139789973480088190715560039122,309522645683378482124133087,301055294375075096216507106,3119739471842978618173023195877,664302963572076130396118206641637491348198,3070244840157428127491185906407,2535602259293131225968621687528,93547479530524013749917513680498078073007888339703,9278231685602858590967359121437986861376279295,2139382857244862184151906390887,102283776872,3773371812585659403319760786281,1992894264339822927009259099388007521129325,1219698294552690255919228737937366615790456,2416744297419774144189433156473,309522645683402684265075578,1881890119114936044387171767163,81753850605307540441347916236635575166,27009186215327559357311,2535609513438236606922576860033,3723877189608053071708579173254,309521760077484981921518472,170161387157184808187556202357419348878,461828407236833154376340447,3763492480381354750471275680736,111948764129,301056475002715806500066275,309522645611327497235796966,309522645665370692764242919,309522645665357482517566440,309522645683343295872209897,25475914766627096899847914416870378,256320609110236662459962347,3451189148238760115434918922789063434481414967715059510113284471034871,3050424501049752422387882791928,37783526058004213339130,45676029830417534842284465739242612801151256925179,1393962083835076576896108357208270635734015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1722699109948874160105083838368398721752812613030119860770819372430581237398930113596457132188682552441238457441052856357809516826942707218177906203933920800524457367354901514567474752887952789137037771861289335417976515073056047390192035606086589888428059174466738079033377561668795030860866717253281300032919261098108699352671011335450283681182922007266811378803214903199075417000518884598883747737642262292865288366615415712596527792377403950071147717400099404488381507150003517738748145594621099194320462281977527488104852669241227961986219196219846074290596348552963112698117980151810231693529147177511041180583130339155200053745434187791066746929345885413741599429203684134817091279229367877148553951047458782893383036838867161112085558242973053323153417898864184419551204499525888694572411363603403897051063480581080011121923332216739202678087022055671142716410520853419306355907766718760559307582715528994718369337052952192528269413849800686467043562408572652970507786043194522652619007615426555241295154449938556895830851812451399625660414972846480384130982354624933095905612874079409253273948726868606101380033669912853488106652156149769794531065691109768221131559407407278723246461048202213016793709604647786541746514157514428863768238370950614217402639073992968419899525010819157362464861722440544410315750907490965253066361368310307768887549577251522634121845177813136054816496366342860723455034556809733118775009898560352010089359786627930320540599666972639871020373505224870129150601161987586919264278478140310513734030555206637796687017642981305859933896996354927683236250489575960634768728489377817257867934677455863092030359393477549449918678113082426326108492652241808767439581712178849070555463260637206743684073957083994662156838403601473866683919999619282888290438457428040054262310936622387144165690784344084981181482289083238269670187483979831106174656112151707459104109708211201645696842441780122131045738829132996380012210775919576604619370146545909730039261498942778740137035228613559292244063500201510037195264044712673026325033568919176566306909463395389811702668714871677803449092506260108051494971461063203906739059082903277264066299227054055666429509788495281481388106278853918205393288640858951121898266071921466964110443927260115790106009705913306983639643708125908111781501445156419286412450794984779304227258608047922283280406256268909965640172372976105105856730331236626782774265909926978961460608335120093387072769574223638055594317005440057850775152732958890755036565405951930581304733513202585299954904465799443871735810108253668440468083292956802146367098295829290262699081998337234984210890585062134165095338202475349543175692405962375839167393778881496443002659051535111716327856697473673893972722200597979035614549119254500748458906013680414161190742579310789044358588421926414765772154227208763922751419166349992435685346525241943258998597164740131003284176000339672906102731798444031737382742910306499154381731468318420875601122633438641767636046540852586269286625717637867396829155262)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111950074882,102284039171,3773381483992414502928971338756,3783299521305122734857978090501,2535592586410618522293267633158,309522645737421677652579335,2416724951802412891149093213192,2535602259293131203978389132297,20771653668229170118764887961441290,25475964356764217491936660864537612,4169529558678970041954773570574,114095002639,2674044785940832235261180187665,112487011346,299846219936483630902154302,295012731672674566863459391,3723878399419406515654096589888,2535609513438380746302056535105,2357267556681259363553881134271,1881880445346907620353327535296,2535609513438380739706865816774,12846432577157530063012715579229022490167088331,3451281297096645438340944368011369291442015629365342628347885411276140,3367340786149004507199609902445,3179184781248341435960600040815,46773449806549502104435078530350984275945695024498,2515715418195150098764623779189,2218609808767253543252852675958,2079960525695456527984223688055,2377066133794935306396789118330,2525695103050705262467712062844,696982703330274003277621201394617241900421,2466266734841771506305476990343,232141652194001265284781450,297430878405763610013013387,3050428136091370625695795516812,2466237713242430244858865784205,3773381483992360453135567820174,2535592586705838537842948085136,2357267557714277038278685791635,1897323059536820483440288285592848878335004324909089273863998588031453468142507444,2535609513438380695726400181687,2535609513438380695724521133496,3451292827280318882991761752383697133830916206739905215150039967208901,2466258269556984976330488747462,25962752021863400147132925269677511,37783526084398935414217,17931819192718556835133232883602891,11419364614695528661914660605008422222464554450,3117171552541889097349477799613208068475755646900580853204453934997345400538467510517618060124084999947999385085158757887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 726096945606332431605175897168376643134185146969678433870828430039430211709030837404025810857396015081092696665098739589968957456948653231489379276301327309692205685490408401351665867028715969679082308254037616779788356780709201073039298368972565872758462563623963334818252641579049379012816770389015019688906157296732457920329395871773307296785665112756843309827285387166254080915278732224813656086841793977894241287830845319467847889359665685983533976285933154767327832878437648029067071665374942981837964020147509938639473870083450942574217304259491912215849108041924707349404386269004000911001867300941975204397519778303136944605685401555186825251211030351014539085912952487448654499470556518506343525574234276780740184153899851240651621055413775337988695441183792106012955968765627774134981076513254838951660696901984909442794530865511474766908117712296274770200854652048516747797495319857155012779342431431649747202059240049035967136589158801470627193465958657290894014058901773626238858453596573016187191785318996485095471952098554378643832943361704187157944051372096175951540666530454860195983205373870594051807565022619144932781195808996270204650715352722400049030711762728262372397212888815977108535118061408195605413315339196893702111889655823745917140411534962662752898810372261060326132734984238592884764962330892225204521074525803007667499047825916029973837827897972478220876454591162424316003114305902080276659629274942161355804672574967832267561794149746695637902563818853042822110906419173217922846011466736869156998976809323687070194934192082717201011137457824703432345660264941964530671127295552825574185396292902240291628680484271869533677935347080634064153487062139282730218928231152424426160603907843103956304781676010762589023380613124986249106278909027521443459159139529635396771262879860431180763127734879779809847848013052697833415658575668435963039822660725806242019618151326842729769091723185081239981707324703636292917117017377535706832207706261349358807417014786416193566895310156899819221513919317779067008558825968859223592426047343241715018899251584657349528113396178573188982210341630557941128789398005441668931847554874201252765727980952118110177552501013770943577740727211023560628004585030296976691391712373617266608493738968017950526590524661640782699707191952846043925384279203934989560073267745748879539386591848618914179132934217473987687520079399414265300091065341683788672934392126072479501869083738345770515768020183781344104594778355322931360839832178583415648738714174334409355117335409266627687568009973543292225883545032427925511868168349037389282125574159464714989186746114303964234705139535506397370937220616246706640674055091677602250146646050741976393101749010739947534741510195419174063850737029961171311615711454271771439081984366908742662710129386362199744781219425356948520677063629613075349265495661865509097855255594720948128027606843916469)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2436495720376259463441191573074,2466273982050450724810612577875,421287737822114271903676626317024020501005167074419405530088249079,308303240906033336071001848,2535609513438380711117683922681,309522645683349892941977338,309521760131528172617111292,23762234693481031800577,696981374102783336584288512231770889918211,26043228021892487421968038046603018,2495908377567178661045159597836,301056916859763688808912653,3763492480381408740881655830286,302266581756288516842919695,304684728327017044555896593,37488324078818037896982,37487819638276377057048,3050406367162458202950262495002,309522645611314291016177435,37193104116044647143200,2476152119350389026202514790177,24339961177118580614636569025353506,25475914766627096899847910121707299,37783526084399740720932,301058836456188620449814316,250274653576205597506574127,24989077542822864908519858592585527,70456386216624323759461067773664434063,51428197099871434424532163784861417711749809068889360073136016,309521760131547963826411416,111946930073,372358007887384040822151067,2535602259293131199580342622108,170161387157143700134229953839619020704,168165273167139914855662565746203989927,6277859084448252952826037529567560958404157744947947116477,115170383806,170160981142492359185616031845250144196,146896489241371623978127049508409874395,3451289536069650310292935969607769201122180674513275621527542939686899,37783526084388465645558,1233273552975465299238685126967776905249705959722326009,7699877249895386593550846563144062881912529568939738535935]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 24715371815026784098123638596050021900808491629368489490663648787883448779520423835013271111659108476112221820749204304749998948439344500089048957426875650709835612455479902433658978945887520527366422249923506849921997929293241992083919331090033088280220509219967908543568704474210630838020227358997683640710436846015998601824533119380971861359653535213002229053348900035288333367482413081688394996627450588294029766659467691771648105756990658466574850100505075907459723496980315351791452271773719589616490061246364184623926069444263944213076187860332894304160822325282977265780493463259057612893574745696369242605756171250187342984298134812371759075521613930056865389232298096244643069212916628200723652167326386769501528270094496166093126129410651935137151395556900441470067425100387888323096365209181389125963509005133629995041600604946186234742695592381652341950858625307008464107716072147466323512708842696874191483367202641502178288351311302150424811581092615193900723176633413435486300618117144143538042082954801563623687886562503360059764251401366239502876204654333135343316599394772160531787775477191220292609940436704685803665873075971712802606089701482313132553329466697419069108164475054526074103790290006834290475568323401207516691194462881183624897620923360879529104363907121760783652701446568397002306797258296967133217066390595157700712971195216457676792447250642472838218058157120111582436998228048261403835464389256697323608525819644207558035047886337857798389789262779644616550526541333589647836377989657741011596277949961576723375194729071893997854830038152762438903410138459507528866152726076012940726295517849598937854060515101761340513651935353102275967950575437118619810737993813193522867994621503518724684191877747678662258579850045507461393636082875717207761929947031027925659941570894102617145711557594200780096583598069239361229702654897696160405337514313054314800692696236298059100707269051134792005224401354912665952713236985093988894078306332680982290432194688007550600872925271877930039998940090420756100096153003126607469565473412838483978485727637400413773639005689050778134294988924599981606974027634431349794279362307340151565929030826979054637053206317359484114394345140940360874899258081836742365898728460203438575009183322430917305102401628373609971701577075695822694475583900964302212101337298193302449880319077129560097598128400465945618002521638672469754087194114641209168322313587194207712450044076296774558356743700478390602247622621677550428901502756295671580884622779759522334106274234041876984380918852820993685454266523495085236694346263738998126369301562798481609845564599484709710009996146304892515687051492663717998595097670954409591700046724697215679133134013021249254404053619752744766568094944336227672433640707580579454700325133074264936906645398112836859530798296309188816848848696044830350338529695483259891638932201908006853953365659354605968439392041365550039509694467789823769755275233)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2436495720376259463445487065173,461828554846790351815907415,59818018515166774244110451217749121194,30992789678531565930422283925428430,116242422025,4169522296563628091306930739468,30506011840789780536677421177149710,479948568225676996370372880,301058541254246842370398483,30506011848043778176238361639557398,297423793991242607867566360,101210691865,696982703249649478249851455884525466818843,24989077512599129068293976579414302,479958604479581744309410080,70457359891139638563532955323616925987,110873778468,86177716517,696975387951878086046353748768250269407526,3060266366442401038075685771559,1709726168700643953528755985843582200518953,115168024874,3733781910583005487027845077291,24339961177118433040683979348941100,116242684205,3773381483992360453135567296814,3119763659362643182769737046319,25475964356764217491943257934305585,84567103795,308312981777792938081491252,24502240263406274219370601326876981,455783925748717205942376759,3733780710070000138491606800696,2436488466673677722497690835257,3723877189608053071699988224317,101209381182,3723878398533908688737902827840,116242880833,3763492480676610742045980367170,84566513988,102283123014,2436495720376259463445486868807,115169990984,3773381488715303467134850046282,84567300428,3119749143249625618192473397581,3109858921119466429900986947918,680641837828544599656069614922436250605903,5709671416650001142840271284790201343992961362,23041728506161468258095874416712019,85080734083956028483959120700346538325,3060318349957280364977865234774,631635856185396853927771860908292044888407,25962752021863695313052498836363608,24989077542822864962569651996105049,301050571432061101766023514,766323411707191597151570764240276920647179389954857307,25962752060549764298616000473766237,253892933046530587658666959617190631774,3783299521305122734857977960799,102821304672,696982703330828645146361929322973008730468,696979375635865440794415236090395400509798,25962752089563983969367094224263529,3723878398829110705295390939498,3109780340941191465814249511275,25962752021863695313034906650450284,3763492480381300654490599135597,25962752096817538850997489246411119,111947454832,309521760167611944681118068,36749337333016075901303,114094020985,309522350517430315079473530,113020541307,86176995708,110873254269,571742174032912832430850755511723606808958,241814238730091270764697983,109799774592,2535602258997712979467032631681,461828554846790343225612674,30506011840789780320504639868672387,1822468994867658184605565196676,22068053988433240810515013111552390,372366714822651027402135943,372367305118461386107787656,2466199027616526871086307973514,30506011840787714231125196656089483,5397335743342004957008384139956039195459459468,3050483746679072898637832460685,25962128096456822802567501311908239,67797605706496000835523644320311875987,231611346997318608388455587757340867357069475993769895480583570819315584637334,305893801864919384413313432,3451289533056641495266261233269410989134652641847749766940389300148635,3819512132756871580,34831632655246777522590,25475944477188039748974511996180895,3050424501049698372594478258593,111949289890,28272963882771977150709973456043422787844986736257043825013709554280995241,3624823851101936661010415196586,696981374102783355927101626065837685217708,83086648750900355681845256572353124782,252695751842387430690396592,287123632921345234632269049637967239603,680645824944624516937202231289189549873596,2436545287220325404174139562429,30830530401702795198825277953579458,489630011036498777707059652,10304464406751048211630740917885383,3723878399124258614864468777418,32470161148251430590924,301057951030489675896199630,25962752021863695096846731642182095,454574999821002989960436179,379620269776376397172644308,3783299521304906568672933288407,85080896283817780883480220993607145944,10304662526724177992460846639651289,30992789678531565930450872033057242,116241963483,114096773596,2436495720376259463439580764638,23909826915584906828256,28337117550869238258146,33649779844097590303204,35420667275173707651558,36601258895891119217128,23909718829193849739757,256314707179050564647131630,383168100815253521239532163320635263188547134939372015,34684040540910610684401,33059484033738884520435,32321614270791040506357,3783299521305050712447506160118,85080896432399606458278514808098429432,256314707179050564649097721,696970071039894946381681397786508253993466,297431911243254763545631227,303476393019612087007189500,2436488466673677744489534003709,37191554706249824999935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12272676903961882938129560033224100102835789486320489302086845071495786172859384930651431206003531701456886236745376623340016900713688559640452271566358667886659465830952885168946259434982727523783372465188599583416288988080050473185181929541996767131658689580443828239175955923004903011541919721402566164973012860924898667744522469311303912729667925707076367150306134926363095670807146574176537464437808287360116027858238480118248721394238226503461858912557829529475436617003976591925973508102911964365353274367430155506061857429725461492061474652447963626568713543219035257019921005031613798359292653542789250823561989750611226396917725430458455510115057009444452497426965345839247695622768872563343318393265657304974874940812878273529036583347755753911188650684976961650307243406580404345247554885062309692592956452996114734822145369806988149696117863145109863632134702745495627697718051660555169426864346132959468933174515586371176239683201757087122405885048473640434329960649658478848494502822407942515793482405967253908501483864829287278355232142063904668059011552480324510757983916659551033253762180829223225287275914314615842176876678846780488398070541916521970132738286304934051486357855672537840198255706546861127894650042738237786468989343054209117339072667711655547647461365123160193932938408143588293546519950591871942854482495230912456176727005612702955423390730082241261253275993424708108904943626696245107049983637300085409046444622090720721046699466065705346493198068382958655619407710324613152290620875609952836769136003329361733131788786976436409298622257017487930703283287960397879018655253413869902656794991860162812403931001654693923992844288309924587455087946212535429597531789394037730755053462301961097223753665240212480233078926138817753952293944308437277161141962701152645092120403636693864940364429569849892591493161762321452488182846730489107888998589993834519588005402199205596728933895815359394012530984234315272017272352375825623449388765531433200673359486277099851078605912334042406862596303479286113332474939216690914261396402598206872948705727889680058061311864255278068965104328382881697467707346017456109471084155650046366858747332592457299370567205874989971272083620572855713089824315840840253503098977401888990737361677483820502179979493602703852474221227106616802233040940724029230228241388685124938192547519420558111725694375995577364582124795236126200182614389260485213028506470557089643557552019128283079148607685236747447923390690681483257464332979816318983695101604624805186255404116605572385931667251824945601420829121177071978543775653298649425034391418807164612695461207270686852197843362323266885184579407427649861116749890313296712700984413493976328575670001201064158836346776863951614691130655433090480424804228660354145635063682960497509568480219699343945857565215634059254656902097864390345591684065507164373808427569532395481754287809814686011944154285907131441345946448118845564297568389606493257703962567501626747296561438107630532861080887599939996768370117073192415481021390572553740024014347544205645548212387760897085280788896332786843087721938825434170553560745992300108943117243962153131425695801706566666250302812303364328244042201268322936342318284920371853138340482895840196688498045262825775142935380251807906012560052200480572433100685225228259170124910168842201696892446976344381098672918317849746379549651848605742809394824221821096)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [34240472037204135483905,102822353411,3773395996563116707419159271940,3763492480676610709047746140677,32026394321216353147399,37486702611429177891337,470287197922664710911760907,459410703171527897864083981,25962752021863695313052498836494863,25962752089563983969367098519755280,30506011840789780536690616122513937,33060384698677232179731,3451282950234845045740623380358479845694074102439526773347326939798036,3451291176351585448823385549956883645339912326602057557788344412707350,3451268136475298053580233493533973440365664901751336173379724607134231,3451291179565853904090313420647574390965289740041122452597942802356760,3451268142502051407205723251079018588058219981739003582479855921830425,421299188677877386597151146742636208682552680079498360010820721178,421300393881410580839857803214205464554504571731743697105447197211,421295371390864625918057417369459668086008440896693869364894931484,3451241811214865812642120900881406924824762844526088550392443954436637,3451269786801282547683767776224034084286569327279266827385446027663902,28272909951363928014548271522740146334020262360166644566858605232953661983,3451251683036883541190347821301387921770352581571748271129065208322593,3451289533659169639220062345556160639447035785412498648926379995568678,28272909900345251385289608512277877226730770623351634154278794532427831847,3451282952243909985773336923963646308098864059562732195935198337473064,28272909951363928235203683068342069065806271235868273752127403301040200233,421297581396596030627862052156744869489804542012646588746730740268,391706724409732243803740717,3451282950234845108597982058734764779352313816454163351188996403665455,3763492480381408751883483224625,20203716526246517828588604154878514,32174472690159508331060,27451890065298370402869,34535655962384952007222,31583672463447323908663,36750039967126250625593,36750112020318482078266,3451289536471188617030026056645925633281858726405523332217166636685883,406215605132538870822869564,355432160788891122726410813,340930363327552033328273982,442483380261475680100227647,319167042423477278177630784,324003335781555780356020801,442485446314837330271345218,355439244338615427194231363,355439244482730615270087236,423142632894712303955417669,423138205676134613663029830,406215605402765844656953928,3109858921119466429905282439753,308303240906033340366494282,279289906697023172663089739,28272802091830602097881019282498408676232474062679111170642468669775845975,3723878398533908715125376588376,3783298311641415378067088448089,35049271596843900279592537636477530,236630168396478300677392952305434892891,696981374102595161235098419262847787506268,493256788495342665231178333,493257378863210619048630878,4120007117861997082942353644127,4090253029095270880087980481121,4209126711137056274081923865187,4209138803052015969734732487269,115167763046,115168221799,4248757717651027156438692469353,4129886453165805148516367047275,4129915476241102157048018442861,113023031918,4169500534422937317313139022447,4169524719433412293938318613105,104430279282,105503955571,105504414324,475112864947218479671548534,475123491568991181428038264,106577566329,106578549370,106580187771,107651504764,484794307758040261008235134,484794898125908214825687680,108727868033,489630601404366731524512387,109798791812,421296174957978442650025090042145972991104488982498993193124010629,421296174957978442650025090042145972991094817575942076159726361222,421296174957978442650025090042145972991077892614467471351280474759,421296174957978442650025090042145973050528028719836475646631385736,421296174957978442650025090042145972991052497498392001880640559753,421296174957978442650025090042145972991087564021024388384678124170,421296174957978442650025090042145972991089981872663617643027536523,421296174957978442650025090042146135369225979818898120419799636620,421296174957978442650025090042145972991052497498392001880640428685,421296174957978442650025090042145972991080310466106700609629887118,421296174957978442650025090042145972991052500302315128679290018447,3451258265255759402189005537625259810824277419199867000018259231578768,3451258267264775272432857840250067041231563966507898461620236310715026,3451258265255955597537196870492212024490504283671156137194580818172563,3451291178561125229747943646290189757497535590043595740590482472213140,421297380553872403913983578701371332347468971534282413611490384534,3451281305533781302511690716475094413394505686374847021423527332321943,421296174957978442650025090042145972991052498088705839834143824536,3451258265255759402189005537625259810743098263183688903111474261269145,30255578934535570725530,34682797512225863113371,4863953572553267870,4863988756925356705,51426725808363558582019006241919420149237283494530407495801508,51426725808363558581991776341730509870944220193752655982926503,51426725808363558582019006241838161765058591133286028981738154,309522645737428285192542892,39845561740338169027246,37783417951811477478064,28272923426401953587403190900964008694788334287529680865618880229086239412,1198451700629332496592531135160,4169536812676645655879899421369,295011403236843491831716538,2416677798529620899475105159868,290167876593017188353743549,295012731564574964215749310,2080038451905889861829583647234448985889472,3451189148238760115436746335325899537480551671939937843324152683338436,305893801810869576514280134,291385954105665107338074823,98525485771,421295371390864625918057417369459668185071449333375427827843111628,2416750342639167902335458450126,3451222058932581874923426789148049730785288420529886639517853935901392,454590496815459948310567634,302264220284781501363100372,2436534410725430145565474790103,3819512132756708057,25962752096817538851023880478268122,2416735833167861145145346497243,2525695107773648276458404780768,2416739461273719756116578147041,34240472021809630517987,3451269787604751581785884327009771836381796227079338370687908013578981,308312981777792936201657062,1897349295007214056331719528586452456807602404580466062969602076546142649046276839,25680461966938727684841,249913038346299138246847887147439758061,231610021605867615746807689542926043162222301021377823945177217222705262533360,27156778182317086841586,2773168248785530329362929949427,2436525944407211570107343936244,2060145019929785945975989377781,2416739461273719729718365952758,388084079814264776556419831,2436488466673677744489534298874,3451282950235041279999834305523391353696375205641457046818035296803580,290175256731989884867222271,160190797717480926928280161294508759811,696981374102783355927101626065837685742340,277154422952952319775224271699651992328,2535592586705838537851002166025,631635856185396853927771860912690896706314,1372134156565549409649652002182636223503116,680631864886295929437690558272178448931598,443691420259010822885677839,2535573241531253212169137593104,2387020430027524740010880539413,3842681951956134581177951197975,85080896432375420563080490960859601689,309518217960342649125509914,30830530399283615123716574652308252,24989077562165678022353925388540701,85080734083966908521169726188792748831,2387020430027524740010880670496,279289906678997778231401250,680636517184281176642360187802761217317668,3921925832277013384419533462310,82955770665,10304672454427731070294098092792618,305890702469599640033041195,81091102450450547264581125134820907821,3060328028448395935792596392751,307100218566825491315858226,3109858921414632362678089489203,26043881727984345999176293940337465,317309547632615659758158690172641915485339541842369342,2832520458062155433599218326336,26043881727981984815934859117730630,1125473186273193690495435806302118689965776031868656459,960849642022646730094657459984332922870753053791951711,309522645611320897482627937,380168002392596665094567311982422365111180523290696552,291384773153545293903960938,421295974360472057022169623259718318589582232058053502134144899948,4107742508908419949,2436553755900015493231129434990,28272653800602990093191516977632137934639821247535992529908937208024701807,28272653800602990411974535816823098798815406229528079040069196743653628784,295011108088942715088804721,28272802078662548024448583568287570658533096812569988422193255736262695794,231612340970117244151659722422253861824603345337121635064257678283708158090102,2297837972314715717163786214263,159526183382859106899611762777817357177,2228552016921805903403476982651,421292157171473160444461150847366659680404590366595344975481183101,309522645467177120492657534,309522645611320900167080831,27585275530803593029029814809533313,37045314008291889781635,2436495720228595432264582241156,28337495925805704813446,304677644146914154834729863,2297896001934901052658784934792,272041074704264614342400907,295012731672674566862412684,295010370201160965587344270,231610242556102296446608882556976014208004735069987978469679576873364186635158,85080409585200949090504828480282991519,1393966071032226643761998914712220319423397,309522645467177110828194727,37487080986365644446633,231608254516120531226476023219400191750386932107232357034027312401784533064620,36455018197933184129966,20771574470294229302108401752349617,51428074437366421970135224785277924249505404921474937307700147,34831632655242214120373,1897355631142237424306230205098075508889944832187133073785601182811874681087761336,2436495720228595419067758451641,277154422952952319775224271699652516798,3179184781248089192591434488767,3451279660431228175666628027737397085377794607848161761518055585127365,28272869493342773967780495594865619253043643956284685573397851699250895814,290163449374439498061355975,230931840426270136929819593,28189921929233952086987,307092986488422860904209356,297428959638095568348847055,2357267556533577324573147831248,25962752021863400093072131648691153,24989077512599129068293971209984978,2535592586705766480249178594259,170160494612241415298551199362852592598,295010370201167567220513751,696979375635865440794415236090394057907161,309522645467170511610944474,25962752060549764262578406019341275,25962752060549764262578405214034908,295010370129103360006691806,276876482834883922386099167,309522645683378491520424928,3109856503562993133419739552737,2228552017806835285577062620130,27156489905753658498021,680641837260320210849177688211651086851048,2535609509748473419229479869417,168822178809387606603971444087015480299,696982703574168047623575859793126546119661,696981374102783355926363648201103472466926,85080734113695610434880810926968806384,231612230205141802549594173066892160632813397485982805424859596915505957870579,2416720116099134423836301368308,2268172147088005049414071229432,259947093583189105867267066,2297859734160186512993977932795,276876482852898333780483068,3836152894397205858900489783390719197829012477,362693684952231313743911935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 63110921520832365879177346005817797287773875470104894173787207878860979110040180707938399732520808838759457384151935797704657835782770016790885609589590862504453649203513024028997821353358962682114003612059001073575605121718131201129262988186034513215139910328559397028099514384170984325322530211269991939279041853578748971465674695788672606940016568780626184032450036384855010087691413056619141542787752525359050814693583710441807966071443244101083464184476956042226041282532873120867520335619613651947682150993229551922313185015982267369503035498223237694369558338873716032098229765081523012796769477176336370952230583022874908115097676094865098185107701823691533457833694503052503718860097810773166994107058910541654788936341743484346164544746193774430818303787943662446609199321590269831337477780862729694342010686994206284039244996629803204255037259023322293820565120642668059579157044553410783710598102317814939711321896547887594484048111590509544546527689763510534387836573529281582431319807404544465765860116236718897843525005029538173656367498674592305261926632226447365241333847659869516907108105323802061453760468658134321223869037767377964624459276778654406346558739890064767869928649919224057466179980713495650086504543718615783163598271654715757596017713787740449213027529374796688043132289403457734737382502600719225675395628613005656901337444555494622464149712062146260007847062014849645170752859714468398270216118877429147988659074295619854441221282418537001158680854003720991426579321095049629658147965607216984548762077014774584216325525447034154538977789188502102963238955163104184602058998990304365280449486273769061340305885759320582065073821615703218287528563710228625795038734167640603114435411921514212274246264231451345086759594789227928666197844148796135808659175044245063492673844100991080649684475849813918799937667869683551230078644870918349590384163153056214899443745482932058089286717738850775265003784580621256164300145351823948475182841386248215795787316156446091481812016479150510746838236885819207960402224324233173925836716032334752949136052876830829781341738525047264231641747370409262835893253191846175054067141411442653424453938609794984978759126762134371582467313071399002485095715648268421683181862228276229197576975724788032884042393990141829088814530316419252560246026335406021105786169421430196169380212700616327878726332507635551606914891792564023425064542521236253393380150300228038614465872237398273669472623370321359496768893121028295915228031199448351736713691596185604059675610162856848553877678968023062130571549088228340735891278803439919660289175997614994120207843464849665632546776563843398861043523451831902452789238117608786926843608878705672577191411220617179179435394255573884219278689983715926709604476544937672739798462374663108831949138633350095038503024635637706966082249290453091296045283169037502305404957410283386057833499917991183895605922238060695151542226976490371826350301901073093393851900842326329845764126736525898824400188395550019994458379541109558307804063302256927074549889522972595686225050619772804056591246697556476958473252092080980117582355442315038115540131655810595350294134248622989173971508804813230137224317764627946949272902702840991989172145243781285864290042681662549977354946289527628664798157449529297380164162014429564157264846135483865296249134939426134618511082412223118198383494448193653881559846655770574099286182182511310826868760614254340109641570988584563288460697806957940930439544680591048915622357486081228735543512394323766337164518398865708560066204739279309456507632005445514639548378095174048700258417744818592720294879496957528664063781648765566311544307400019111762361932379035588610522423002012366484362036494934627900724682726651863818746166933933779359043573769707133477734560978426085350340487597989974695099062693563725470124673464720550525326005705493609611893392160097099803733517544239704717611281574015624402789877416690)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [461828554846816746537982977,3050424501049752422387882269699,696981373615817302942164531988236096936965,3060335275214119078536250989574,290175845820747581702446090,231610021646307533337053011085665165993286375495327878306264038420751542819852,19311171596153290128352630305922063,301058541308287839143500828,307098446706524521676905504,307090477604956506113711138,301050571432054504695733284,2515686400138556622119386913831,1897362869031346143556658887813330619144830893832629756326012055254883066870930479,36602375944750834129969,2436487257009826217531498339379,28272909951365735231336848292937539059628729822706002964992641597433093174,25962752060549764298589608973474871,3050356800613450082206221507640,3050424501049698372593137065018,3451241811214865803662654841120339395381323232317245677626394410392635,3050424501049698372587767831614,18243686561005654557808087485114705637470837827,388084079850297963568536644,3773395991840137655824617053253,13782557511407084996526826511202370119823334474,3423140386208717900,421299991828203299854602362657852301693848489436825630193546075217,3451251684643919665163953513730284948321252803881702864215677794163794,73112570400034631188710815706995170388,3451282952444777241305710708406391569641509411476146489110965402377302,231609579934547926383556623758448937661389427431946695312099021344068053933143,261155133526676654541413465,23204334450932379557535878146890844,4129890079943263992403891166302,2535609513438380730910772796511,2535592586410672580881959853153,3451292827480082580084225678588687146092177792057132654549409997986914,3723877189608053051911195860068,309520579431856254428028006,2227012519653604516969650643044061765901415,80808483944,309521760167585557207358569,295009779797257610433043566,85080895838114635599865756829499792496,295010812923025336249752690,549939509884731427354822205739844720663669,1393961417436008766705761641601685162564726,631635859755516942799583184777927449517177,2387036148129485328603557600378,309521760167618555438472317,3050435381382074904257051630718,3060260319746997381907152772223,2466267935355065087440246283393,25962752060549764298615998326021252,309522350427382521722150021,2456268905473147156973986946182,3451189148238760115434919146041579210822422053632862622010159528320136,44214974365898902536844484252674918008472383724682,2535609513438380704522493205643,2416735833167915194939288624272,20528215254729396253992505972137105,222468326869545973668158610,2535609513438380717724418382995,308303093242002159461768340,64481527938966921497869624522338571712732813491945415402265766,2535602259293131206177143954599,309521760131583148199025833,3050406367162404153156858977450,231611678348552994231629620959056331221440499389727636487190124737938419260588,1897360154270669327201743522473867131453963502751662555243432888302867473101135021,3050387024349290319090063023283,2535602259293131225964594633909,231611678348552994231629620959056331221440499389727636487190124737938419260598,301058097577522590191426743,2416724952687964710671736806584,2436557382677474330519436205241,3819512132757789884,25962128096456822802563099775245501,2535592584787124941598610726079,231610021551931267366933194898918849972087296220350628044008906559297200495810,3451282953046373615996947731821523667725663591203681341194103443332298,2466271568626570575564973415627,302264220284781517201022156,28272977366041141562129223735058249196133656509426791929240557685694700751,3451282953047182782623087196330783375710583869830746292121935942163670,2535573241236087292592080788695,188755243625473333767035448267299757272,28272909954657347756912483638065320374059483989737528787885237216990371035,421299188604392429519419823770847580042772912956405265892208188637,231611678065429117567829203130246666868605006794705240895323249103676995181790,3525934928721257509079556955359,2228552017807249618943145876704,307102579966384845935353059,362686601186334227162307813,421299188334640289618137594118837210652407064215640371539566042343,3451282946819954582118345919501407998154497142398218012603162538974443,28272909938199288365700811470239794939061092512979155820716449411599080688,35049241881443712377145271124761841,84415795567531677508404396564602952947,4413800345921789176,2228552016921805903403476589818,231612340970115597843437189725932202773678108990861799584409762773116770491644,170161387176995477069626962895728024832,282916093842033505268505857,36158356792969037356291,295010370201167567222086916,5709671412661667999505739748164389141750783240,74445774203715786664649797383481400586,291385954159734693022899471,3723878398533872664338930375953,37783490022612004642068,3763492480380868238557358759189,3451289534463104617817116158184813439177853127535186774745817210592535,247858867972308196580269337,3179184781248305345582339824924,1383071049058662320987088582429912394997027,25475914764209097524529881393634596,478752777568851908727479590,162184964348604985494857252019271507239,3723878398533602450560311926056,81853547887129930875219642709465898562784730422583,275656338476170452218158392,127329866736474418869837348792279710181811074328427935383499740756426880178970671401311547,2060175245436675758910058470719,36601078573765005843777,28189921856644709293378,1822468997524277513199124159812,1822468997524277513190264511814,577188687043804881214510415249475293617487,299849023337181873363262800,924931777783629687219590047155542843048823326352022883,30506001937269170547213320898518372,15416473566350498960768513977294183,27585225980556892053241351174397289,3882326258719940343936451812715,231612119992888055161907481724068841210459982266583436981822085500277655772533,3050406367162404153155515981174,83084944741267384262372136243547479420,37635663597914204380542,3060255481682175350000681491839,37193104116061560675715,37488324131611509562763,231612230515204226285530947875537586815160018686465933056911339521293340286349,307095495119485308169362832,307098447319113042078866834,421295974385000965142083606060981314463619939577759542834596584852,29518339688731844582805,37783417958408547638678,3451292825472170253296601645470292028147854687293102383410953428835736,298631686324555234859130267,3451189148238760115434919146041573228890792829438401146399443241049500,47815762257045511871901,28272869506508619188043886951516947720592696116272072483343791815531077022,442483380261466868974722463,3763492480381030368143943835040,276876482798848542256012705,295004614078322860752018850,297430878387744801109089699,284131661318247369256574379,291385954105702490733387182,2535609513881102575493447622063,309522645521233511772429744,3763491271455210764510153842097,3763492480381156468933510471091,3451282950636481477090755532362489258009927918165387555375800485584308,259946208121428378947198391,279289021235282238562311608,291384329711228145885453755,3451282952444286776882119592347196611893735846002865923381442425298368,302264662988605082016062913,454574999820965605759786434,411053227052551430178741701,10385831779219303918541490603072966,28272734687024206109205185859005861109375578011455004915753082979846888903,421298786673733908162430179167161999932384766186787665819259542984,3367343204443599790203704843721,3050430545678850488933465333194,28272990816392379728981620098837813829813597404692242768331949372727533006,3050430545678742395942117088719,2971128636475674098945734385104,28272707720497329245667270277032412255389577951376281984565549078551109073,10385752507535460148077245159087572,4090256657200985375872209493463,10304553583165017636569135665094104,10304702164990592434862950156377561,83084944444127921073936835725778918874,33832327020622881016240913838644699,170161873905238239389367442871516470748,10385792185693475230774514389130717,304677644146914120743427550,20608176124192823071773857920720351,28272680742444085162172559884804644862028750847601394653043871160924020192,9087618921352024811390322480586209,84415876746671973370733302711711669730,84416120006802767036113277992681086435,2270449032992933756500091496311779233275364,236630168396478300087043061359214992869,59819560017913150879960194246011723240,85080409288071160260177547784528469481,658855789354739952179614824804237683334642,127329684551969367399518037430819409669309489727579272216553166178862708956144348641533427,2227044420476902056935878351458190743510516,117291216067192362033103259118331719844494982716917,2476152119350389041610709868022,299849172784728667197677047,15416443847322498311695915800862201,2060175245436675725923904265722,5709671416650001142840271284790201337281912319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19033154811396978040175072012523928970341367466029469389777158269765705351282342516336442771791506107235296012460442370304071023993385324714393615139471024670897325902671725854066450993230270587962914177677784178812139882390661318430492837158953108589934635459772283555956324793548836821211223452904233292234335473094968425747516249382997428067901402539013673698061457161066624476368429106585264120146586416542183440887389962386730922138306050758223015909340647707531092908644160891238658359770682007319014829857881850761572625608653716124951460365603526931959457749584886540687250186944726043293883237589434838410488250995266114971381204973045103367619622052835039322533252403677775891415336001383733268683689610221292684077618089670057718796235997758799677169050689428335028173751696958851550017138865624052649831843936167039107790625739421464272493216277678654438767967531538032703517116968834154782807695184536144495325633023450779284081695728336369009193575091843399430117591049056066631665879790412376724181641281404423835365456195095361871817944729959239491891856510414552201647948888998892626050540543160537733628907085128083008144712828090547123557210024591212566919108267301975620446170460572404162307656190421940894666889193974290262190520260465567760939512860894466185422301247071466161769623604720154073294906652470886025259305768074926286380380795602940003589645008515861374129833449171578316415389014293089852192155849763671798081733884835330185133305872230463439614261460678971898760835704923636695694441244956398526367251415684008570966902895096929192395142539674419500594643277427908820415369944517472054884988828831569931714987700465636255092809817563184027558460498796090652610411289758776441847651623739512466473108075745205772385871594326562555870334606533513935037991541952560440551336087255776332013080098249423553435398249444270388382827846612098018352817494538668556288983417642194846249639694164858299320363005049858171449811519197284905286905589570718847995543096399559726431239589671939641031097300983871956760333400869056299393480643936956894652015934039737319939782174195370030107951609436837189823010359839579320815976864158541131678523062005944916705063845684753953605276543684183827713432018558748726603674160816001113594404970808284818971232464669044226482758141560123531124551850221597593427551803197319951898349737928578044831462520144073226192419223079525248708523945247022125712802766004962901821415618511795227503370133868436199882114183685661013359975249321310256489373812592423248274450778537978571901744301113757566857942152558592808953119497765650843694253626534126904589345836805155744273165755914897779533308355898575229701721094275387625043150859015694029145256939186954097785567076241205601780803679325230159874700912561666303435422213637608303310888038203009038151972191211007532371412437879648782203708551286375540377539832641102711886931660518604066783621994847953832265583426175813369412432633981605407525709438824915990798843776844485835775814484691340472132167707081793827245827111004511906333030832166966585275788579080720631082898407022820440271150267406152866012435803288811326795721329083878285147137204336215219455624365705414230093442365743412483145446173640458650257187530330538687932061800373025362372040040618262780970319962407632549828299345337970434359996027186010008613853452308266300332981846057917082085801329543339076957392942100877534037520243536777753671579112340914056545586187864978682960793097867436061948571957222089998766938379291107210244726326490551415857611709468775897607389252103742357812668673773652359928627320239414317781873306413954520557232429975165440017758965351074981329056542247207000865415815503613072933801868947156545589736281371870760310)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [9317956058758073430759218042018397655946250032988809207303,2416744297419774144188359548424,1677068371670753600593998911891938563759631,85080896392752877563098810300358762065,2535609513881102575485661978195,1881890118967272017599482240596,3179184782133857213492353769047,307104351141907755173977690,231610021646264749816828148663821567903604177838559696244097049590538016562784,307103760846097396468325985,461847149182795861154799203,231611677917108272681867792829914190060663922873018507017450383930652198608484,2228535090779487476296339365477,212794558696989149895106152,280504588657422124186738281,272040926085408733606452842,231612119925494770512554415185978493900212731759893029713196224760703823388270,3451243450491827050601975071394478313925026555669747392988355394018927,139587679539010991618061380283449617961382667722352,309521759915322405422931570,19797890041790804217986280237178485,696941492394576847198220270884223137619574,2476177510334213606610425716344,3109858921857354220447924035194,4288379048182891887777912200828,1350389322679107626046644106750268573064836,2505892903733876423708277284485,28336937351888429031047,296213834703536110908841609,3050430545678850488930243747468,374785747035486605189783182,461828554846755158048349840,1897358344135608800834630598261207780892146868533771841323679805385488550898081427,421295974066167062661887332480806361326490230281936069038374821524,253901135869125508853243543,475121129304775871720660632,2525695107773648283055474548377,2525695110135119790055116447386,37340209683300512243356,290165958942384804478852766,2535609513438380704520614157986,231612341010555516036210661211341664435581289277430956014961355150526149729959,308308849382854663074553514,23041778062448813961316353404706475,309522645611292308568743596,379621450331966117467987629,276871169560024181851692718,2505885649293406934004113481391,2535592586705766480247299546801,309522645737445878182715059,160191284663678515975019082395018632885,17201464286141474253042658635292342,631635859755516942799583328910709858901687,25962752096817538851017276697386680,3050424501049752422387882270393,36601799341020408356539,32322569069099636367036,33059411971728812842689,37488252021223999971014,290175255597014609049984711,2047303560868891409645643513775436011085514,22433835009961551175372,23319422911065019686606,308312981777786339131891407,2307781386147956292213910675153,291385954105731089848114900,2139381647728746745968543932118,2832519253416520878227651763928,2535609513290770771524779253466,24339961183164980852353369560456924,20771653681523959663336487344152287,46773628005604124896129375003566685446248291573474,3451282953449383172332257995434668659732429046486056622548986984046309,309521760077484977357627110,2535609513438380717723344641786,2535592584787088904016773521151,28272909951363928235272526737726947275269451467872211222320869075112599299,25962128096456822802563097896197961,297422760703314519340654416,3451282953046888543479240945675432396521671821948692046049989738536788,2466199027616472814692344635221,85078462147038648756967722251363065688,1822452069906255648387078725466,225993748123297664182642430146966757211,3793203037191682791815397777245,304684285785520993186750362,279289021235262444668559260,2535609513438434796092506742690,51428123561032079569681989193854896080083675281323724966895523,3050356800613450073411470663589,3050424501049698372592063324071,4238861446611476676781947232169,85080734143383198392956350007671037866,1897362863067509295792915330501951859730790775859528131859313093363860465402683310,696982703249461283557848303131328972660666,309521760077504764539871164,85080896392764966821294956594253340605,309521760167611957567561663,309522645521213707139391424,3723878398533368230394339827649,309522350535468914121023427,3763492480380958365525756190660,85080895838114635599865763428180500422,168166896056856636431974375341049618380,4278471909355921905637561999310,3109856503267827200645590228943,2535592585820268684139981971408,766335836433677926489824875189633713867331390006468567,160191202484109768953749057672938102750,170161873994417070322897969642956234720,10385237520852339971038999866613730,766329988063037243730363651792689235097347612026970104,383169562584652237701885007136658990751278436585381887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1986904580936095631841771326457248341450040028477486560294934661496374608164096459842537410402276354430444340803958619987270810317829835527568526713647491076972297090150734072555333990366327654569633345163570351996671104572469629297279245751839194990096320118097978469410195827765894063231756670946357566348652472575490116691264665508090147492933769499442681512629916107459151959510410961895563353181828508584508411652530573869549745387431403272099238154780259809156631699138511680822885640733188127915092443280685987108715564647608339377547483014747839244095059107053655657239578237595003423789711809353943923693223879491840318190571299146616217895966460580038271808511971460969740270455685028784186126474323777615147641193538388633935725828245428549495325201077991920480697408023446997840418252776034615669549796047084692540091412391891959835796241269125926875231208481185705437478634704576407093607795686847070968639506071336926850891511434373413352735857109038416049228804424586727382660741136747657374089477972685426051383847743034941233520790361224536731754486748512309033316397873819034693853492838929872389998586212793040519739982100115705797194423053247169386042520655649623786648472588332665417654157175169110619913704757353804889982799711630080853737422087915913663299068867382327310929971557476154507086980643109405238902644221668487954865845650260470104244191560737588910966419013386302620202731029851290402673284028870477104460085808299450550559612845514011283927936435486099794694432271961412881380177756223227504098531367095928172405069048953315172266899806061424426024539356892629022362633034815147424956320002387112884612141746674124828085236112879275418631832550446928340983768208902910662476545630976719381497937963134623620681620900196642927049897105995238424017681597318818586019923301316341352503271846710086700723923454264800390513371388635678688875443818794020166790016813425827345220140770062403876180754541235330918660219519887304601227750222902190426561355735535478721056151812748602636987238810239066641603429444379486530327810754455734535225159541246815516270796737261448154740720528362338443162228838610666966885832942902413994647337490762162650973634423202181990812582068966378276864243874607205219992822841929014414248978876454605279456322422273552571860282856231065717661846013094582477324044548236741860677262829370037871509796049273335027528906444686940118777233447979839944872034366290796522603192951099974153672283262812233913013783034937692975539550800309941146997341734335458528465386471099652741373008703453332842570822360681323863780968154197539618054108285131300418544858814723191592575818468698424594681061806148599475851753115506496658463271653000114409603689571447484081459086253024379898977114210417798092810262751543761382761624622171544619733806740953821616022885323803955246214593504822816074266174743508508790603296807045003188288837866542913722713816082879499032981015996345149415263758041892994435937687763353734973242621926267545037128385163085376582221271413140117234577315246709398562350742084208052288963487595411548791086338340292863230810380035558359431399456408357145863074780563964631418911772684928529909774445409380747885119392175611845651893395032023753179851246539689606926809198446312620680544434365236913204020106158431423481004911664037769461277792903717877195955460169703113408)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535602259293131190792571592874,231612340970117241539379975670801403720183777419133063757699916606829313302700,276871169560024183193870509,443690829314598545023639746,766317930942230799525853629014862272926630188656468179,2495882988353971291363987038424,2387020430027470696815352226009,15542774161993179537481045471176309460422605039902424199156103936259568415106666733787,461828554846766162560098525,1747775317402283200554601264791981019767010,2693850619857224027070871642340,19797969280835569518415182232166629,301050571432061099081244902,231611677620543922226863438143853494510305066044552619001023695540377846456551,301049538324314381729177832,231612230205095722596299303484973086408073163171874935319661811202447739724009,1393966071762413243682193445886827522007275,3723878398533872686337485447406,2535609513881102575481635447023,309522645737417289002295536,3109815400085126236027799544049,10304424822893084197823454422933749,1812555803146926324958976581879,3783299521305122741461758976249,2466271568626570575566047322362,34805823222997214465552374582714620,295010370147117773816504574,12549966893952766648325260922129247995266693442790379288377571536002314975667910536248481324081407,28883300214535330769677722660806912,19797969284462789789188843414659329,3109912123743092398884730347778,1897329391916700649169725512131086425253361062562080169781082505591853405190627589,3451289535869101855737237146379896598762506769469146437998957955555591,3723878398533530359980925165832,309522645683396053100896522,3451289534262163811478246870837934506421344157271404816626620783042827,3783299521305104727055732285709,1897311299071433049008916683493207684793887701155800250371227969832783603738747153,5298050807832922833923972141225674451390199884196296929936992775577874,5405890594501525393102640201573752974084748461886459219861407216574739,5500250407836552632383974754378321685174748873794722107220282226155796,5338490727833648793615972663856203901132926007259478672333660564660501,5459810487835826672691974231747792239164293157160911248498626810781975,5244130914498621554334638111051635193775196001780586668649797928788248,5298050807832922833923972141225674455122470290625667813612005149286681,5513730381170127952281308261921831496779297039576621509785821657571610,5351970701167224113513306171399713712737474173041378074899199996076315,5338490727833648793615972663856203901376423875734160814165948152324380,1043057917419914254508398383102990889387946214618119365968484989650147272301530626025297486109,2379064286674611349573957662293330705423813916548842424956239865502575059185901854,127326405935048126771044724502889973522756720869304112862684283490297119057741082492346656,370025925398298037826483756947381304554704834378198341432896595335203501842721,1897311299071433049008916683493209146473930996305419430758178178104604272279822626,370025925398298037826483756947381304554704837704523423579305152741387744256292,28272141502371922865642855815488263578187408805218917442607162315767193895,1897311299071433049008916683493209147009214221932203687138879816806472476180816168,651671231425005956251949788068385157760444556899467223686834463017,3031295802896321519447838776032325904699159269057146271073736734905605777766162730,37340209683285479629101,56377825827973983314222,33650770781168596033839,231610021201420692491554435840956666761473773757775360858848410756920518385968,2297839180207463620469697192241,3050387024349344368883466543410,308303093241988962637881651,2525685431496448285460955177269,2525695102903041231291102732598,30505942512520507732433790361706807,696982703249372151875019755751536235389243,28558900526089675608296524681814333,2109703727635435256167126376767,1897311299071433049008916683520149737440947975692426420122839971950100809169183040,164842446616102005132628977885848904003,2436557382677474330519436304708,2228553225847157128277437030727,3723877189608089100496201883976,297429254335577019732664649,85080896283817785163665322033730822474,2466273990020326920764349260107,31732093114755835896140,2386991416988733892787251749198,2416724952245188803124070228303,4040782583748739252703300100458,2535592586410618531096072561003,213351479115639299944514897552012353905,309522645683327902709424498,20771693319791555742423152992592243,5351970701167224113513306171399713712737474173041378074923393278484853,28272990780185252837208992147323280866078403424678583360548920848742261111,2535609513881012426525422100856,1822468996195931855299094815097,28272963881131093570174853393806195616170081969901850415399361476918944124,18255842529252478087832706872779140,1682441102953482770619957652218176937107846,3549170796561998215,309522645737393088470425992,2535607091896906265157354627465,2129479336930903436314551296395,2535592584787124941610959249804,27156904261108635738510,3451282953047182782623087196330787364368186361078963652235168981623185,309522350427382523064328595,421300393930582136983109409005438226767660732008348402004000154008,309522645611279106643567001,1897311299071433049008916683493209146741621615762391203698893157258180632660287899,302264663042668083249226140,3451251684643919728021312192106569881979492517896339442057347258032541,631603954388920033909855359428586725712286,1897311299071433049008916683493201106876777503300648812985576535835604915434168736,1822452069758609631605758140836,2416744297419774144187285807525,297428959638095574791594406,308312833789489389597860263,37635645818847963881901,261155133400569264143507886,28272990799931307525063464653182883832847703106888876407174892666500850100,653316735982327162294104757250941615324398702763948207610685170103,1881890118967272017603240436152,1897311299181901435416892537981749947503482148637806264561740829914205513598804420,3451292827078053820895069539172625026150404690728655037390788564001225,304685907117057158766305738,304671740017608549830664651,3451292827078862987521209048365058850967161039149439933775744008102352,163510622254010374931683968393425199569,1897311299071433049008916683493209146741632504798294933006553198609010027253408211,1897311299071433049008916683493203299129233499655026118515244052303260407444939221,3050424501049752415786249101782,15542774162898136558935183671146495569948525777977122204569649064187043449970363900375,3451282951440342818078712337675756218147106019647528293313154945294810,297422908529473087269970395,2139382854588404916952391393756,3451282952242904593867452594050542621717381203822640912541036127363560,1897355626061918478620452375523801764816103253952767748515055088673781174028902890,30992789678531565876379096182628843,1604554069186609381551642419692,15543196610438481195903676535382291866478087259117124731797496639069273389295048499699,1897345678823412162722241999133084291552464129674937891351424045188954520808759797,1897345677498276864138453751945611165906050481944634153474287668131482833213891063,37486918606071883735545,3451189148238760115434919279873274320587901091900166750826583001833978,3119749143249733717782233752059,421299187329251377985376371137122873137793923689357778592598499839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 32895474417847966692351153598967510778747460057733562711034975838224074831662232543230132542724486809818798061063507430690520920047021256198258845297483062307613890356506840685595286354355084965109134947084550856943068733164202288515646123625535712465196332920518756776728274542956862894158039022735309413802452631223230186760489342034175169729650542160131484727921914304953042346315197352918005387011694334693450457955034746164981407655163260400468703723096961765161505770422911367132869742891981946865289693565688960964943600164912015277925985924514273194601821471207958707836333750198008063790867350984444850408643548422797125730634540627044307315453849785795988833579471013963087030456563280938835570432796089738527286859819214275922076761927084971851997756403804888541374404973192098239387292992630800493312479055460249539204880188425872648923596223574247236631537383788647996835940854304683196979412031078423701577728490216043598098588546007195004792530027048537819580872995902765821180074099381833135708577617563343583106858238428071459827042648129782316207344629776932104304761259731051876576851926935931953289929991557626528078441924891465192011723449443342987392479005615539652929959495393842291614757738219879572475345764847765630788241754341659498107319971115190734485277368851913906046316834777659294498070584005955367392373923769599749875114770932379772580691310341874627154679959755003321071389510897587037866062039981712474784332996604969347911542570050954450939161675394857821340598991893427521732342278092228207169449089405689859815520513206036519725293585062848765614731535169683615315240321353731653379605823474255281575051949649884911663823288592445407323387458850450924995180422958084062139691988457614582010011043596337042540579765614425474129092962554531178027167644471072297691383614705489856474480808996978161301585582139661227142865716375013132956390244834065178705080764447239492724395776233576284353601563541303936632365241502560430983186246796067355652044601969180651771693115100033244512867028289491744587913358582314428085789012456282843845050844897723770195489259593407197379683556066099738837925656739422798133657702952672471900634819624697369016224820692018343004025026381008110709880162012410372985926942035627883764451156526732518484989526279861427561796188876297234871446176036151878747917837406493992167596904484857363841575918339712817376763747581597063233562483653492427549960685515369549518804506550744037900266964094502543084042372361886676266807693089900370221138472675505133601278200169700175273097895178712479129120821615075868426515446879019558275030475443980258258970064245531435674197487897649101912197772550342598178073368840999023968581070113169049930229769236247828701770714288507925755542601388799053110476100116713299222203798344397606341893753335385744711651478281308920046929279781386312361908260740753734233822909552378242905928954514482198957908873475983374461239111793767418093442592589572697939038392536595803890972128324460106161654087792390786033702574711367650163396991317225452262204579894102402390291020774059959115907750606430577522727469101391902577661740331689326947497351414133500743899417243662770262292369934292850469791152895002865553312556845364394902867972040541454997528515794839989264981756983597913623110948573702718064454513120685928636910576695546604391662857195427537830982041813633443442019018991436756569536254114276227287656032477659964)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [257527470606111626542817792,31436548886215157981698,3783299521305122723869572932100,15542774161993179537481045471397066650212238202275755010263978101199479224412892439053,28272990834496746607065270883266477890119531744830949822591315749513896467,1043057917419914254508398383124383654155450082158224732956570385763295700016725452347685413405,3763492480381156550302202995233,164844231586989370251022791634277114408,8544730459503937572932799554595415500624825835005896349242201039753753028118545501179487118631480,127326405935048126771044724503091208646071342155425175525380419516711533179692188668207684,2456294297195670428757219091013,2228552017807249618943146271305,37783526016212301488715,2535592584787088897419703755342,37635303532075701674578,28272990826266009135207090438535493314811971484744099412244453645151019609,309522645521220304209158746,18700085398971713740648829769859901598792332064379558190588595670648268086067408872031,3451282950636898315877871054126508904961012017380270219530439337878113,35126762546024131371618,31731696813386354172515,309522645665370691153437284,309522645737428272843039333,33208012896797813875302,3451261558474634534815086164429426404385126380561320743667805378224743,287751354254497071139168872,305890997725591199973974634,499298908349729660140626539,372358007833314454061359724,305890112173789270858408557,3451282953047354520907290861538933993563165462383496970266819455001198,301049538270257989645083247,461828407164722774384026225,221258367852090647583957618,454574852247034997724979827,308303093242002159461671540,259946060457416992473522805,28272653782501636297467711225636116760625076864897143131728648452401701494,1257880076069948437562737533559,3451254973442881489523017519423460324899274840209464319039146460357240,10304662518261697255158442416710265,2535607094258377719380438393466,231611125993116308695633617951807590440935897037813944262056198123410263810683,3367308141019678125708656026236,3451292822257239688118098712546738749126916881953120236427780883391101,231609579772738875016901092766798238025640927971757098809531692655810392269438,85080490189922562566457277885816676992,10304672454427731124352693495112321,85080896432375420563026447766136464002,45169180346471928445615692986740881900991144060215022306389117370183656067,7302192384999163925776390898786948,1897311299071433049008916683493201838430493779284963891498547843781685597547143813,26043881727983312981501561618965126,8276074915343750101992632363328135,9817716331555491848114816317956745,231605383187430792115346274846326486235351577922677329622816778003978821771915,71786750255154611560057517348058440332,2290135962140352511488655145806658392192551591584965786289112165562835737180840590,22828642208920745747578658951779113255414191878880065180383022503031056469465244050063,855685300840716469497326031714619797028567477871735843753747346108540395528440619516240015406546390295184,10304662540022362008221769708741295,421294366735803945209944242778976532176303658070730733912845623985,11240925980007823202727181124497498338212225743,10304662530350955451304736311288528,10304662521888474714002332088345298,10304662511008142337470669515662036,231610021551924682938247803828957108300828854499462211024062475126972244992726,2282725268429164274981546602766099807882170488727857124636931633413441924647559896,19489294636438416175709861169506944181993861571983417693750481199610604520118123963099,297428516934256595875504860,28272909951365736040503474432402053773160155043796111230495408942979916512,3763488853160777663870545044193,221259253493999756571615970,212686865177167964631703080961106027237,231605383187430792115346274840478918486850123057588030275032874467067793973992,3451292827078053820895069583850345319704219028075313082025858158732016,10385831787681784655843894825722610,299849024472097779044852467,33060024428309432410869,307102579389785554093089527,421300393930426491808480168364009507678406086987233408389802795769,2456294296310046483452294603514,307103759981399656179081980,3451282948226074410702270119044092296057883229499021431815016145134333,290170533644843099149214463,110348280337824833009084591246181799307020939502338,3179097725453571856390997418755,304684728327155587585942276,170161630585714130017259703864313455365,85080409060286565959042813732603077383,249905248999749882155722799963804705544,137394891865125884497274734685390753587377608631049,3109852884902137712962876285706,307103760846235939498369803,305891440447455566609851148,208709404643444347192955195864965882638,295011107998866309462500111,421298986461992851359978560549595732709877780087674156719967478544,28272909946419379014812286543326493526674146116921333060023568820497457941,308310325320560923475485462,2535573241235889101223127458593,24339961177120203964150449554629412,259947093583189105867465509,2297839181240535336194228265767,309521760131525973862294313,298640689669089370341253931,2297893584083135722607916262189,1901671768758992858270928642874,163514354633383330987262670050824364860,15543196615866456531350320948883190513111718090765518553990086899762097365022011728756,231610794493575883489703001181163818601406009131070069207971323127551552299893,299847253584602912997942135,232135009168210984311366520,2139382855178826843498389611386,421299188408134225065668629345927728569343883403242668285253297024,299841940597955952402441095,1897368296564484493945982620728125361786878874964894742167695457116005340678628235,231612340188193214121011575754312953355995646752600842070171679697800317543309,421289344833727297418325308779700304024730642640932322233346859918,28272990837784541036452538482006915204272078913415099004385366733921624978,299849024472060377393963924,1822441189131085194763027260310,2525695111463303382172450366359,3451281297096645438340944368038623125524097580420654001858908085724060,231605383187430792115346274840478918448749131867598270903640633403081385714590,270827720530973847981826978,199392962369020299233556538722950226851,10142205174655927168805367458866111,2535592586410618522291388588993,307095495119478693920678883,51426725808363558581991777006344319559031810996247437310862317,307103759260823715799802863,2416730996874286876269943759856,2416739461273719729719708132337,304677643480245037524755444,2297839181092961383599183143926,421299188506213939681085516280862100605854581625337541278026867703,18824027328157957710540156440847352,28272141502371922865642857644372567893067216852436756000659949621036459001,2080014525801965701908995551081076813112315,1306838495002627783661404677102453683692542,12133042793893494673844923473066356216504132607]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3689680256702442383765930920237659201554834837802508668337656847061217905440144026225484264018342242356668092829774193661272893723909927156139715002533603320883235653696250564217510371442460193857336497171526571519564659803583940187190572924618684101075091746309778196860388655222540334299156484163770839581460533320126407180804749522584965902148246505651540675956502855118464033329857293994087247566611895361861970400037143490273380222199760793745218266706160487823416569741942583644665364267225291046255055319327367329535125553068812076885246691362805721503159613446096442573802901807933293509909588546906535521594248988303989200190762718714184430150050745686369688184923987561260467984256404964787052964946799616088067261164669860559976580325687219134385881113720201699157022127430536478209412140254126528728160376187587505201791352552606950311770956487604435759984797893611819609877335755019049235429849063921154676308304093106458645018461250372682489438754327635265095604199200467111634955187703346298548218384134495140248923698521315226653650872943137020450321539011131064357717764886436400726509131662330766623395824421513692267808041570963089423070641196293387409784912495723378091133630237855853532891950590387531630533503408586515087425256826533716592718111665361515755750147607012244677338036040084444630403350900034533840061364382103292244726365234763858999129126582458989751158676015663363723395384564911444360336576737096209417480371290174170303621215653349476652910143213611986791980886637790310838482117845540717734306785835597716012109647848220434693974396079448998447174878182342807205098465479715928296165857209604161398192953015735263882259206098223592862945438335808221907674324238413327682730754232324933477795474943410428501912285714112297678561256933706512913218693344186376769892554696854991259122641336388768817000952413228959343195637265290020700699133486704143218819289782739995960784770336633437625811926559885681146907999915061466694393849866615904993160251812375333190710698352349668111596681656982367180428916667758211930811211387988462934626726769057545470441418959192001413510548870059881535752634224313853522644807272570872511441095684775967500068755193917377579186208053298517169305911714534958081735454026259194278924591712226903419228331998795172907974059804268965635428534013525480559321846318187569576206379168669227121456886030632763376543789561630070154619523055204627603079464287614253809486521031474555363409457294186792472263677645776537273243392315620947277601279470614810624682196653146073072387270935490136086351740132582116781762926597112793361608015151835905731395303510260631316855010037094306698031177366780809145303022686102771822937466326298242340230589862555340762418405460951739334635277380190614067773821409524096002167469194769816794486899099919866806061639127031517446509666895374826536819906364618064055991615233373600062573768954302675727981251743647841298158659930626709785569620830995705868187774636033266765613317235583324474128721449794902054558027258660879808736651521434225648093631289138943199316831864105778892531245614337908064613258727996044559330923673565304682383400862671932675938042767675108742951127901702042199286010996553549629739763677159972222333062595057583254047970160057256827456349928984357717782203329726913934266540594283974276001675781140259468689145542285052608657638251121665134296292115234861488895088482625595755200843701237190443267424806710264955316610628769870873460769442805213980879149964248121612833417098723720851737420268798)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309522350517465499452089372,84415389364680805607074517873792263233,6277676490278754709715793091594749847461356822112786359391,328834907061401578908132449,15543241082741827864563988209609539575611144364725192185132783887665416035889004848226,3451189148238760115434919146041573229134161913455402369547570405450851,4543172301152704919673295718789124796260630246794531784141104062309476,2139382855178916906694038692965,28272842546560143913234480576006558143315168356995463034194553110988760168,1263279692931679371526087973231215791350889,691534196964572167663355462722540650538092,127326405935048126771044727799925498224838326901160284092853582561762296854027224137245806,3451289534262163823461464304544146998276778429208808231876270205871216,27451890065298370503793,28272963866319341984564301519907043906739951662189966932008564294900163698,1897367392932881486954218757817179916258098684338311200696389088460676043688551540,2535607093520453959427827049589,309522350535468910897964151,307100218206544118195168377,4558181610442859643,25475964284228668315058909844972668,304684726615631593969067133,301058836564314606005331070,305893801810869588326655103,85080734004689179900673186414663607424,3723878398533872699523302990977,2981110748332759654290761327746,153833931377792847520508659304428458485582438933640,13828062789775710001088009932119039520344319115,3179184781838330948760569816204,1897311299181901435416892537981749947503482150631972925347995631881561506284217486,297423793973223811311674518,280497946928776286155482263,30506011848043778176238358417941656,170160981320802880477821166983538058396,276877220794718876200477853,297423793991242609478182046,20284846164660682256897749648843938,309522645683385077314593956,309522645467177119419147429,379619974628471217819821222,8544950485253347205674980041336255163123128725442011184522138351300065712905444094083789613343914,85080734143383199721626390246577939628,2047347418577496177410013833326671870895278,1350402616338675437877422097699664854394040,1017791214227927064858658581561290757905919002899260605,232137076788919857973077183,19554303001731214255016497054393536,19489294636438416175709861169506965137370382097718936864979449884600577603636996285638,256320610803686895212602568,299844891680778949317240009,2476177509301538271429877998795,2139352630262322930508833760461,3179143669062061910571241383119,270825063190952745406735568,1245216940162605270151187159420149735922743102187185364,3451278015931056282727606833860714078189220414955593490367308566537441,598938176717083698697919056325898242925795,1822468994867730253194719405284,2535592584787088871020418606309,3723878399419406447471489754342,3109856503562993133414639052008,309518217960358054099690731,2535607091896960308352077571308,2505867516734332337680407635181,2535607091896852204368834634990,1897311299071433049008916683541106575240000126342572684273743003711276091825136880,1897367391938719944006806707832469271451740178763304565628535377008714147486409969,10973262587139491819096032550400008889999762674,3060294170850177880286506001651,10304662507381364878620179015967990,766335836433808616182557345210467535183934344572708091,250569781867939844448132107292313101576,57424142141661306063615957952023192977267002730797501307136617345848878943921977246629237389438572815869325288713,137757279540889691803220888449577798779914090849553,309522350283232149005575442,187012236975478749164164374132974495788353059604138424662652802613351346963890290513093911,2535573241236051261608923505944,1897311299071433049008916683532125647678726973090346222288520387750350073142388013,33832327020622881016240913838122286,2535609508272157360015061001521,1897368297116812967399466757221436719568473675380723943247479471997135563691304244,85080734143383199721572292067951682869,231605383187430792115346274845229780106310470876797654838837437101958387410231,14318407026049481629844376046253218470037202233,379621450331966111025308989,18256159463666447011697726579057982,2228535090779595582482363753791,33502710378242754946370,85080895838114635156693484116245718347,421287737822114271903676653569527981953174819239446560832131147084,252563705050749298268038062467525551437,46773449806549502104435078530350984275945426691541,20771713053076344261945184036824537,2773131982339269646157919528411,3451292815628546686783239452795653178640332170201809731224973550527993,1897353820454686663163339927095630378836207740548599645168295983805855703254869499,1897355629706080994582786187723729927041034949962178592039842397251708765873808895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 519499441503215372001680855703469237918229995062716440384364760970220037540413122201315397140225501681134972090439068708310824920454350198973736416877228794668830832458952766001387763813521348388375290620689638551603305374898550139638136157539059897170436870833887389144748186911599122343355664784169518060301322062260150246106074655023767273908164284311378074550885395787792135722149706534219878830555809228855636153675446691972836541639151222222035571915333220366802707689911535148785942565641663562166450223734912695679696849393925919021766345428604235836037356743739591472139774756572116435427745801061696049923723466557603353541600726405344040101548747066304438964026868112018744029754214758814519886556192962326809355729940765678459616123909657718447168733722747365000060475586742625877900074589683745273462896491968290478569109601116298896133800870818852750008300160734427918615249821172996678691174714364861554481078487033696790452576558296406636271343193257185283034797078981144284169544948812302855391851911646255173598328914126241711893752078956692839874680083354857125310432962559284703148134705774435475490758405478663624848753910048903142876988743731530849597162930939292881820772942635446730220656413612229568814872683187485249784529320419652816444885055711630692201810246872798120193705956639621708045203486337993999972680618793334134605695424217950647273481410652452861427719212758259602437719541568024067611186492105912208680005012132161463004285966010032755917475670550759748595198384213600236250906662920341213215472309937116170375525748863939867257171322377478277076199354633800495517500918063239233563988596134663788017277799866638662398785751848876058360936748946995629421001204288964171318275034117396490029981850217851541456429684153494756895984681314078626227169228887751821113335626879660830867532481391238793389138414865894871766302314432220214416779747364819844104725730670204416905587611132070828970293445449300184632535449926713904775620034822923653585793945196590867966339239063900214201161203483976153070334960054989906924679724656300203457864280993104637704035861069797986244698547450601969323324148195490282505366357516009941586105946873153714172687121484231967940464478526771626985412604265290404409169346638081436844737665473178903966113873019168307786507560066191540408704939095114177692303139605444318740880613030304383132441068742012354033612833490903079951517334746663473024671532781990566301923202395278704664542526272157294521136783700914769242506802785014388622311955181951038171342714323045489228260095169587654156334311699215168605310744231385788214323407664243530450107847283371674170514380012338464187476700341144597257562429530909242290805112432768934491958452026071183259750166089584166271688027682410979439890636223471469619386927834259735108418244809644175036924606335351395975969833491777412518996729490101899397196894144846501634683969363741618371873020793920692111678047545320881810759830750365296869874193722854911033753695471290437599205066636293232613955150614425022271426711446105805929823327082760707500178313668514038082504184684910903969661661887693583621901900134842295940543510781169480564918655639956859362431010798580175389282881015750)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15542774161993179537481045471568751055428585983684879747579448664793140889830112044564,28272802080304637470584901984077269250915117020802435592106884853235361501,6277676490278754709715792928978946286933803902565586544500,6277859073851563233567785833397069069532409308603146807175,421287737822114272269676521879437907287993639075197526171856381904,308312390509119293929662417,212686865177167964631703080961911334866,421287737822114272269676521879434905342774763510721351133018957816,51426725808363558581991775674844565134608978031181459515222011,1140459426828014776944388935624327477203513476944996351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 814883027596195517981444550104719635760724046612056651416878238693617601067901876209296667950662234156103918428427518740416367279931493379063351409003594267289607455104272877256888367173621757335645879895798026223469839451207088049907779961512967437709222847449569246186388491406486951156403041459918525348597603192234307078365978403310853008114149520518019719642256478787789762279210625230749290152158040229374863567428468382566153539831032265949187717195857473741465891632842684649643205332297327966071681690958891517498454668867213745546491922731941196270962446542729636168431319261682012849650942604164980766278623020050180048321925487425311882944068213356601356658957390169062918384740374477492684980903183094594002712472745633308508011815092124562741655000157176019520436286111073195092628293884100834894746661708695643995197740072515024228077289555796382727817727073288491014882370558019530936446971320898235201733680617132560879633145437678186335153422271441723065996554812840603338368965681350412385723851112121168328207754793041832798469931164872276159964780582087643892523207912106850485925518777220274489538423925111533380261400474009842831745324722867625817366086211696252206536012944097056111906098646750550198037824452591574733545604091552608630569220256003561375659594986863663553692233913070660954467109067360525392700098153643134466961236762987912725390782405400386301498336698178612054372531548229632841252513035566258075869216332013423686103340268143545308540833332067285795264119382357755711216758994008416420073699090800358943867774948204190008429366931770256424072269057276722296517561509607989770135955230171367158168419573827822077664603770439279701142204821125528668401538564525282794054501804033205508349021115974184363526771605528165733587862939749553049437628607158552848546240731356192966767476765781229661246229768638716724833616020362833197968294349012726312800834625751608261357962093954412780609578088888800551051843156065180228684598552620960742815647178536901417146245432034832999583573345345173058394058950187349084113140945526773172809135130755092867286481535506984266704004734233821986204704540343465147606997531609106448537251220552836664484895392093122985668012662709634594010100493139189393820480845636076081492445035976686013061019812421193208072899314075824331272202032657190495148341654046650362967927585908381621944059517970515100311699526102942842654796722260627278642383512405453046766991819950060589970880519249850909121790723767949249538013136467818189335561977907179099255598602071449558154342182552164019089685146021469878235865887870009723576542524125381940558546580513518029742023468470216781159827471522673435850088389285879534273703005469065758912493379695258653248434713167795692320984929547155988490498257902625403176619968)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080733895752874442826947263336458288,308312242935166704253446194,766317930942230799525853629014862272926630188656339029,1897368296233133280957323073048353324497732083772683271412079624211839409840367702,3109852876785534289533021268104,3050430545678850488934539241609,304684285785520988619188448,27451890063096927398113,275661653156333624854227170,34535655960183509002467,304677644146914154834733284,646734717753042338125484880520712213304467759301305777580199258347,659898754211611986462724633981171017344329646226374416486988130540,673062790670181634799964387441629821384191533151443055393777002733,653316735982327162294104757250941615324398702763840097033593694446,170161873905238239389367436272563824879,15542774161993179537481045471544186221039638777991224714683140074499160041228159494384,45169180346471928445615692986740881903650492477807414725695385172754344177,231605383187430792115346274840479632137931029822438895356222922131909701150962,231605383187430792115346274840479632203273220450708457902695290137508847200499,282916093842033504995944692,28272141502371922865642855815488149212736390525922568418312726984818075893,370031225939492372979472506839883533288471590461077425668180753772656955304182,160191284663678515975019053803954940151,653316735982327162294104757250941615324398702763840097036547041528,79750578122842671178479584625359083901904138520989771436796153,28272141502371922865642855815488149229351821662303226351932723933968247034,231605383187430792115346274840479855232511252607854639579297230421931410761979,1263279692931679371525645197321452721187068,1306838495002627783660961901197088123169021,28272141502371922865642855815488149224700821761181429553667069507212028158,10973262587139491819096032550291913697477961983,1043084776031902735067746587077179585342178799492432989587564488465693295092836440033501554944,231605383187430792115346274840478650741794128820879982053903385722119740598529,27451890063097732704514,304684285785520993182591235,2282725268429164274981546602766097981005042130079783713085778291878179093045094766,766317930942230799525853629014865076849756987305929182,36602159508052907960800,275668146175924032565717474,28272653780851913454211559175634550540239371060578517556196411107286886883,2466273990020272877568820816356,696969406425897053925368457537443566365158,24339485793635942417332294083848680,3109777922941762106782305298921,28272977351229189746775299273138021139426168467083342313894790602092358126,28272141502371922865642855815488230908421566104660847039063215853708519921,28272141502371922865642855815488214564231858045952419586480121700600130034,231605383187430792115346274840479632137929699296358985031593012557175263996403,671417286112860428757809418259072471295189294287002213050723248628,645089213195721132083329911338154863215465520436864935237145504245,653316735982327162294104757250941615740379199765032834553888549366,640152699523757513956865003790482811700517312839964195647099677175,666480772440896810631344510711400419780241086690101473460677421560,659898754211611986462724633981171017760310143227567154007282985466,671417286112860428757809418259072471334808211837708650722899700219,651671231425005956251949788068384265275015381450105692362716391932,666480772440896810631344510711400419819860004240807911132853873149,640152699523757513956865003790482811740136230390670633319276128766,646734717753042338125484880520712213760067173853204952772670564863]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 223022937012449695471172841326185205923054839020838591693372713842678719299829740958584486215649163923816576693855405009454696270009917969969244350531916980400630231855490420197039366580912535569606744801741007814297525176692810877891294610455290291995237846872853123668816772475340862825605881916521969892376853823233034707931091962502916702033618515933909031672097297164269596353751287025374409236583329552087298891573191950169055088493978224820390800551370356125781142854593762750236794822463898193147706058575743375659433779092748618148754401905482197369010732039839108102080954132140362783166513409592235836298806978113391498824398711415436603992839684445883253668872031126326414650340736666792545818530991913884272125283026409727183640453571364802132542099589324311224818974354266184021888102169969078270672000232188712841046422299615798307492315533270201777874597019764362164141124817983633030721774990422398239304414178204213732222159150971485395324117953825639782371372870406711630701201766539969517513153685960315310528698368939771217658369610814477242273803150606035448168168779176085601129914502520772725883271175759971638658899525327413123392659586608462498732672855045786162527338751473679393142153681248740584515697804046255619128888414104546944224608232099472421597576392652975126138014607821742295854809274477435532593435088718310407998162446867529141771411503857281766531191280904820244600436269672894389192891141414687388845016868775709454124210702565045629696618634597348774173305293063087226381325343442184116762894041547372611138447603553618168420572405986632576737239946171372639449022350885062371652023732919995794542338566404814558952311201375381584226204690476120610749869292301507945959525691878383918697346651171794641934904402180053587691785145905278060150019840673598874391861281297879249115340302518856995333388257236100898877386187236214403527840292538803953804890997714016632075564783526316086072891241537644957947801477664275946549284944352484730742585431563704636001300827132578120443817632997623583763863425649322258893670816980535523436099469233246769682810547875872641837133993479307833794683420911208411800641686600435604039831393496252923307269242121505624738557338556658758344293179958863932044722245510819391956908043784286883654078387912844675580729727438541413383682970218705264856784971865134512100503975125179797930915313988048945473651480897587757721421992965240631397677835287240578111952810007176686986061741610279334479838293662597021776740301366558577514439128856041556403106346824381545871144887742507161897756001433022650180285182670355569705109453285539878391080550526072285450601064048321625778242633003702654907317435260463022641536695334532309321553968215831093221225944219265651012841025994653352614334684370123490809794198234184629470754814689063817218873605388319973325503084232093912896049828730705981049085625513023348300128461898230992459324082063025069556971577712953427246458445757692517405123312179496731024131053087174974871701256944070539179545235173665277944619465230000306323434814870764211442972949144997527734151861643490264686112303301)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [651671231425005956251949788068384265304739242643005916136686922240,15542774161993179537481045471176369330107364276320190368216333307957203323306866452994,35450820426264574372380341027577678940054981528348547134623916799000816132,28272141502371922865642855815488236344962121496137571414989394610346928645,28272141502371922865642855815889682433619320030375809620627790714637036039,290413120931959393258539753697916033595708930074792762191888338309469770131977,28272141502371922865642855815488236352938625543296953860423894059560905226,79549710867310297394036839363816547578178971763504238940301835,34125685127680786125192867902020490053185099237933242440589319125720672781,343786037064784827086592004600358383801556647771952141809311009517437358058001,3451189148238760115434918922876216266085847281441787255131594094848531,187009079664241770629961206348676204610864720386123348597877763948912444267492430575708693,231605383187430792115346274840478740010109802493047700008379925826883826100758,231605383187430792115346274840479453710187381112442222462551766413434275572247,231605383187430792115346274843768278512541027430799130144398580177429340498458,15542774161993179537481045471495146366290004285547505810189855592401529433344168962588,34015257186132137104593911808224019525679506193516506945674958302247430686,340173277391802456193844362374828953376623867137433069649409620874562177378848,28272141502371922865642855815488263578187408765600000482196535002296396321,3451189148238760115434918922789080715743444297030164175296349530630691,28272141502371922865642855816201963651775260929571121636904022570221677093,290413120931959393258539753697916345855152340199335447022856045874144125004327,2786699488393645721139973016574598786061302715601599405698771494574919092301244969,3451189148238760115434918922859874071274725057023271227852933794081323,3451289534262237395218951153996106727670015030036875216110792461429293,28272141502371922865642855816201974546796341523158371347009038426680633933,2525685431496448285460685859407,34156746505225290970786595963873872,287758586387105632583101013,231605383187430792115346274845229780171652661586018571879273417227748772031062,307104351142046298204023384,2535607094258431808755455011418,231605383187430792115346274840479453764643860367374756950940209069644455881307,25962752021863400093072137554733660,15543011324998991244436637506722990549484054790782737794718660768258199158586885417614,231609027619551158438222775090724693320824997693851299007624000935816246766270,2535607095586705468466754136768,15542774161993179537481045471568751053966682845828117184129785565776115475309059287766,28272141502371922865642855815488263578187652154515244302241622369311828695,208713946784002256839533280177427557081,2535609513881012512298602769153,28272963839988657793103083986229781296090140203592629190264638231604013893,231605383187430792115346274840479632137929699296358985031593120667757724183369,3109834742898240070094595468110,421294367005523160402340681850045446368615504712250162958678010703,10304662477157333818418334572784465,85080409288071159965011634803468315571,1897311299071433049008916683538111958385212552102717299340772690374096496171461590,51427216215917197986296218471539098119896646654626263670893530,170160738040838450701179124436231826396,232141652194001265284787165,3451282950636775785078271167901503523819392616312034963973903213833186,2466273989577551046188070644707,1897311299071433049008916683520149737619441060201400944954157319909512224838167525,680645826161727554313344698854611398044646,421298986461992851359978560549595732472166696176849622097492093932,2535592585377168517397398989805,3050356800613450082207563688943,301049538270257990450392048,307103760558005563347119089,1377629194755591236724185251129220162792435,231612230582595864425990415545716856942502391813521014812226075744553689066490,62074210763773268099119433504121693497024721260221755836607487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 86406080827055845243344688431195788502279927964482044351676666112499011846175587626898824294317305250470984483554862704514642123136895895199282939284171396010026953125157744632282039952773712363413376235381347442482082478144374480806290225795194444130636949791089996917141484526655988690276035371481568459412950315972342623668690172962721507947588071652307097497045178008418981542075242896766309041422265773599778046657220557144535544867752747065676415186194725789796094876500673871937756786477742558916010384000412821556994068858544101189133927602629507797740168477593804848628002581395197858714720289360034872593260932371643808220369319184354976475573843898242818679533065009745366958704270978230445798842353326894833482019438056775897330292467495644968057966561039642773270097656829641021733913809967572681954140322506598470671648721167142902279599887230255960189421558807170492498661199147264476674126987553407661527865488984509346283184623530862449250972291436703564397848393480927196890813532963795923508075614797094747110726868142131804506696983778402468457824367249159957881459392468786506470708756611298132095386768012565663152940551294475502801057419764866401200302876361484703818263673439067230307648851157381672100669362371286125273877457829455446918228357092602507015309151459742270431695097098529684367979917079977074906520366163828359694433048125779447856212940982782486248539461438984110574087016470419550181130785287304075125340086247291717095803947849505831655805179592908976623826928637105486717602631222533708547083881283436620471903067240232884530886428525659694326918492507444797739120488052697444156183036209253626977816278697945296163937153393505737371469924051789391288322984872302750612648112060550041307493026172192186066184137432879061736533299328914436160633053243710978188989358556565603870540211571048380149796890539755633295714586287456680175721019227177532743461847885472409990423210407259921407896859243435965814620688385974026610267679538592090549171061586191445243476460879158737917722485594748041358944656432547471550740119046971541669634697533747967425941307052302932385802212957488949712608158565934804377459785605856991585815527330130058608032279633814970316361289273084351867362780742908963784798256822648272345989973678977301571623016353852655652713557009594385401867363011596091425471542697995560953044497709492913697393607433841019563753869268046314089187992859255660538273098324254406276742037824519957939104104616288079845023690929361564964222542833416680638500956199399976838890014137655087649761625397495729287261171659065106824604703423895692735597841413361385073124624424389619059508751800854079458652928238068479779740441443860721517676422395879634764715104973224145072330536351113829408759356741855957096979725454386929649239515274428232420313883814797102703015186573601530458628970991918778072103947821866277117438094178567157497347943817310952597750808701722623983176462984615770506179777076096984128558896997985322991238808529760116803450417754548866410091617884158329970)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [24339961233939865276169993921375593,2535607094258269659375781162349,2535607091896834189970325155184,421300193161361421894443047857463189765183952158314918098163379576,25962752021863400093065534578929017,28272141502371922865642855815488209122373498076939118445110911513949449595,177067714916175242050127648631944902484295202652861757168550735057714490513992929021406596,1742414544708474623538532827010640441781638,421300191665526045602685217019833245280009499771100950421325655432,28272141502371922865642855815488236335656227441517751547765096894391528842,2535592586705766480248910163339,2535609513438290645730796744076,603951599262690981029455681774221100630516041346731876325606731149,40530505737502429319932321342213482548144507833258276027617228739617140110,2436557382677474330521583988111,421299188530733868334939738018584148324047995881233499559749397922,1043057917419914254508398383129320167876444573741208875700402079043852181812207748256841608613,3783299521305050683868794793382,297431321127621364546645416,1897311299071433049008916683493209146964612730869798117745576886220433260065992105,24339961177118580614623372737949098,4129890081419309802662298824107,37192095100820371058093,421295371390864625918057417369459668086024156932348859544166116782,421295371390864625918057417369459668086007231970874254735720230319,421295371390864625918057417369459668145457368076243259031071141296,421295371390864625918057417369459668086012067674152713252419055025,421295371390864625918057417369459668086019321229070401027467292082,421295371390864625918057417369459668086028992635627318060864941491,3451281304730214188694958748802421727089600615714203428206911772077493,3451251682433963015520726363090613600960759411191373272596804698647990,34683500108955326229943,34683752310534458977720,34093276356190658506169,30256281531265033842106,34093528557769791253947,32322316867520503623100,307102579389785553019350461,421297581347601070650452414026925468715756229056548584679940730302,37634672962161467305407,421300393930426491808480168356033328387500569351149065222984478144,276876482852898336198143425,301058836402119036642307522,280504588657459513487666627,309522350535453520957976004,3451282952443771852394077947177956031052318396308274213877423053123013,231612230582627133834031178363051157617697137321971402662744348639641357168070,1257893372483076767402978749895,3723878399419406489252126830024,3486192698523052831414101716425,2535602256783509215467315277258,25962742157029449979542805238558155,3451189148238760115434918922859880054018007236825516663677775749361102,1897311299071433049008916683538113420288344964347410013992083808752413340395843023,164842852383184686497463024529152028112,340173277391802456193844362374828953376623866650585864953463263148063639514577,1687995946017542724742188712394883097898450,127326405935048126771044724502890292341701828825868036682076938053795807255130026950995412,1897368297337628402347835582929680401217718810909023834748429976234395620028624349,308311653486127635640921568,301058836456188620181384673,680641837260637130753822843051913214602722,3050430545678850488929169845732,30830530399280810930386994649017829,28272667269052769816137486353917071652931940509440765161791500443763256812,28272492024462919665015202891854098477660510353053811051169633680250809838,127328955902884719192357402237547684488342552808461133024756973746408976510658556435279348,46051902814934880349880126032124550908162541864209941696284568537317289462,28272721182364085888132251519327368961963155567342374377417754498964041208,231609579786240240512396920712073382696564574597781186513018924889890077715961,28272492022817415107693996849699129295102429651614782782551665118276922876,231609579853631879657486914168530145568200864529349133890042188193332360293885,2387036148129485328607315799550,170161387127404122905548843629330443775]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 179140964905391055360672672783913920580757170236274201254750639460821307344488354623684580421787705104775347605083817052589687449031090968800075392735331617155000544627160281041626633339861626248113211283450200958492491454971372218865382146478580790793913787877587595411254146535189382199218186269225590580072746534044711223741261511610456427807852155473276380000681515110499193060936303113433760287872655360345713517791115885566568261764817280123103529332825530425947235573919635029646150635895935768961137280615350419169490986333331276979395487326923664896940552997415706434728221483905434636066811050499478713487281843220019698086416813983499797224889251091543849355483095170710721323577731090536508256383539079518313455349688555223104404441977783470941838067886091237420409605626780196796851024208324641377049498303800955744523704813173804453648654382908264868833083444549765498293341236239892589732225951696447132178872966315662948099747322637002315237413769430062098087510233055542152535866237876578452332320801553011286574241446534536166717834205764436647073096970396955565852166210147620011572197783880498418147258449368137094067803855719159279352370653740964180711867651833975638042676226532533652153148780378299269244681695875855979062130496532157290960013219460923121388967619599596530161583207916763378128840397801472319601315025412258919704596264778783100907542609117661949312281635650468808953935737494895243231964239879021051639092026907079617708589003525020137662634638081940696798506936574649915745299738891402919800880749482490494218153728335401338431657693209887590424750130935840442872082727203102347085995439055589997275573476746676656227389780632024194321575586259981246745016092993125369902810243643037635551229124812441357710141011598117569407304362345359787987857008466480787534988147040789761355917900863134396508101710101213595922325203954196047098966269800051773783303174180707177602379711846515630139386073187979035652383649269624306336490982903311355851305216388409295926465005498534823711504392634072048363437640813967104667694084070782826906541505488365173316723323099447062041949801740136253879288708812548517028889820978175330291152685417767672956155180276033350990305769847324537924302966983626210912663234811169491194573388755239994359929335675956510376073055833346694784400581537989219861369785643113548154559643235287070707972661409180207403468365874318198373259140389273465059674388425121477337095061313715816298869015365648084102090997198131335791857654787013011609925951364612586114658208455804219041955056339973887432732760658383459028001851671721499958335361406207101752825770144628871854432153468910437497754806745175116559924867435297504801154078421264261027843311132267698114280158721951312929773584709814960784794499538944261103174713139802257143177947376751692876912192610592551028132077503757140240019718991741029679183703782728016235597382832478256978565413765161790731798201542759466599463936480649874085030901847994424505118860008355430291764955947643334987796370259793487814018801011753530920307868350880156052300969860294704449287940505778389224)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [696978713618045688164835447572113396641380,26043228021892487421968038851882598,3451289536069748345109124738421243901483432918598803057668867898125929,1897311299071433049008916683538113420288344984950687337573523658806516742316043980,3451231931959925802159679718963145074888427279851186017426319584177942,421287737822114271903676653570858102513655766376067467201635331951,73112570400034631041100810131044085616,421300394028676817375292564386254842237967534498068982572990771058,5174360963117194438887455758878790776087785336,588077058089870051169119714449497123008378,231605383187430792115346274845960530924982568475898230084557205210485174022032,421297581396596030627862052156744869489825093751580037442700750739,28272802062204087340051635520684878569912890858192988914973385565205344148,421287737822114271903676653569527981953174819239446569630372900784,421300393930426491808480173809857093286072109057051531084335329201,170161386622325797869040726342818672589,421299187329248383733763003296851117279537693085128575327520862191,2080014540567569833150925644613477519568880,84415795290178702028559731273328144369,4247099190447128521233179617010182825134935675588022823673385543800498333003619881359167901425117314023968995793976668159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 15371331320918498228016226899398663627161768072434002682657020648315552912218525987574689100367696369257346552952902694337649319054140577001122072070732933314783574221071201043178088059280410416917717579385683054378091768634950015612279993514750072331452797123542270731489810513424558138542640784674634490905100926805211009714898790294369581231631924946711840814130954869036994494216823873952253306098478316591155807225146877485633620646343827632169180723397956715522816834173842125523731112760595440599833644625254209673899044936051873573175321367861212365841942322974785203559413703989828879980579554142003363160485125976951186176907689810645866149634755827671584970054941898676524867218664100395250800729238863669348316384370877581490010755649873886715352533075955767850380921482175117514697933402278777897427455117617717473290316138456553265676110103953616027688589816316560475293485978017102581940791911303207197606624244911093883025247646390947265990871978380113135893472701871753026531873641897227892842466824139772158256000125038823400443980507755706375714449565337506309035546809084571886681796150216694543416651235438150134688739818133228912107283855820919250381193184697427403244921369260076028774895686389117765617280609781282730840798488603279676053307692222241274752874968132358834762113761480695201954345360488865967322096911134193075667641327027017273608356104753655652492211933915035140384465925414114725522418932567023258131590416335446886249624925009912424731634409794828132063982856007513430281057029515344285595448470181238802540549814209339554821169509111462535752671373772881572182140501810208056357196689071546737802627495286919111111552223032371250294189708317402673497889206029424230621347681087405467967101133529777484051457454682386702809126001085396221361009033597122768438813186828823344227546557040569503833789113912050017231004139042407819201093229410313724402989731828836459592110128233242237356417780992027017435134635036992127773048372265189710975466493906945806766662382636033317534007380972932708744817755141317563579169842986921071563192312942094525251694101252341807657048144018658872041116498896761278044766548173707259206017231714820200955694002847134045000362151355875128718468366189468701365134297042915878290669277062255475452989458103025781369817856270254967246295218790950092378745585907528187984394642316119969616872784607692523084801074973976897946321750411810897247724003621876234287064874603071133181606249730229990229842186115420190074514944914076908075817557820183774176551233756387732260239005004091249428353766914440508669142113321420852531117933178161801296353320377595348691663671512133595141296066065013353539390258151895175655222823007099936598331879777870335133615662606613650067499709573243184201744840275024287166486209697877686622071691631216804675374055231645859032366632572238126524692924671718634981654341659213346776)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [127326405935048126771044724503091208634095064490361400109880363534586974387768627905409033,28272141502371922865642855815488263577522632508430713332381239893877338122,344690662761951359863338652920738758081666302270097875306837592075843432067148,51426725808363558581991779000186521234518410551690254007840907,377257187859946539826217992454432142891623004466199284672693981634421861429399,308312833212951669333340312,309521760131561157966475418,3783299521305122719464814522525,309522645683327904588476574,309521760131561158234910879,170161387176930189171688992230809022626,421291956108049218277523064467435582077553829075980284165786874019,36602375933722696134821,34535655960184314310822,51427657640486404531012868331232869639402079694189304841941161,36454819997761696739500,309520579377813059704205486,305892030851352330064146607,23041728526713354999686539709657268,421287737822114271903676653570858102563173367947482678197600301237,51428123617904954418597552092606959067691171391308993641492663,1383075031955436439693682247426704028086456,6277841117842580806901272556796621609240889041307475292346,421300193161250674050112612545705832913459515141744815568357601467,305890997725591200510947516,2297839182273552999923379876029,84415795527906711638746654649821343979,4129915476241084129444900548846,3451279651592088117134902213053105682899185701435153862872960190558622,2990990087325772395229620810144,423142632894703492829917601,3451189148238760115434919012237090073113410827651090419354946200056286,231611456764660824928822222269079894056753096819537025276949645452363617972719,925102350499719592267175331611672972487478465566603794941681227370604622486677818376244015226074866987519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 795606501617162976289230513140087462501383255626081785153594211393243497430105920908467799789678885674819138346444273134146092240991685223231079065887449915735210118224920741924432648233889565023666362323730847653973180336190509062319264730236977268997816284332613084449507141027290191173357518789023140702508082559943396923816875122844212743579223209273687725834868617324166868034173039057547313875959235930038623362569719709003469488626187383666986005890782071498840163877567166033236734615565411550157051206981098165769523751169810789885625924832787985606124660282594817792545504648411820967193263419172828092885948919683407635258181296357537597756136613490223485276953510550513028490446028917735688456496914469813114825868034854314416988469871085991157814936873485391711645883458945081674628647040974647800845597341830767832203031104732445969679166429468298933942867291317949654794367486369679318389470227255336850800774561974569850107242064160296712573520605466143195419727048308024205452288414570276800219313014487422638891942996606088823758130667555613112963789796691856120622502787590980675314636320715682767579559756581878128024717103946971489527551430381480932624604646352009817723723670791638624898641597659893735198809462649320656679612964297705525870051962620373949289841451057857589985196878776686588949582157053821322100444348143307975733744963464492464616784136532305960026652853808286837413399478405261147436700010543416258834077884595137524144107150527712610141300276631586509684872364492792421866525449668929637869718252781579564405358067575379961312021951867808038586988384410394242606461379897955356761908934293198942448073314672027240788728947957964525817939023930345376653834084917694684700998812192412024620903652933013870687187426000170185970905353927106433732324692319124107906769870580722279280500429616284254725582421452120721926948426655726639664397579031720611108065187079182459255146457118218681465371929784522982862943389146098784574791691446406065611529768474413441695291795176722546841808103826980033497961156408060910420769531667937899394065558740055152045824130681027684196403138513464001914471417442631456332870367533936991753867931166164852242286087116373748314480062400941652246262984308234750200365416472313222004174608127716564973698693415122244716134470131605753883200599846495892407776991419006529536112651260185412069468778989511059984525662474701042642198337292423805994784273063769882943086543541667726748474597407326276161700819316650842974744297770825878683882341261380824793955428090764476534493139057174936276822733058652575797450947238367173708588034353708015440001420273689825606778893976203455080989197591848473021085807025386252969390427486117400482072997973865723544931410842928402424858728489327550146032416831726808650051103119019373752919829848074679547408277172417433434968265304385341433220547570136965906452979264319539654154188890061)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272141502371922865642856548246209211173223092132782294941502290869236237,28272141502371922865642855816112689891587775003987695991338803748075385359,110348994016129655678080628776676897047343280894630,231605383187430792115346274840478918350736511188357680482817877478426147959538,2327189430696293694024197861009432673888822617234186236701094199720950823202730742,1393964073214098237050154241428089705280265,421298986461992851359978560549595732432536897260748984635008398176,421299991999890700417128437278419609274640269191297512777287381888,2535592586705766442863904207799,51428074413420082884056899146036888386036253947219634015351756,272040779574428810957796301,231605383187430792115346280843233213488657483247536395235465492464581479281629,309521760077504773130826718,23041778044314926414897535674627039,272037974930653506043425760,3050435381382128947448821461985,51427755732175102862551890874285397093634338073534179917083618,588077058089850242918679794960739932812260,3451282950234845111591137411988453955833460376826701548122300571104229,421292157171473160444461150847366659739853517546144734641657394150,3451289533056641495270645872002210437663135103632547594904025500660711,3451269786198582701378242521788326442625132772772653072388008413934568,3451251684643919731022140562777053038555079781358967316307282488636393,3451289533659439436262774825372761973116279006168615037456961555051498,127330231038766562975770498595362103102723374827724063784625561665232696098539383504516088,3451289536068939178482985229234259911449384795132567592104762859598844,51428221658716223126782514972882361046612364361146459013690366,3451289536271081611001199457300843325004349618969692758987040735278079]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2632493726593376733117349433559255726206072436970437757415832521449286154870847948709593831983552992946314982136787336306256262935929685139297688376479546375628353811509439892131090470297791226278888741296619016713018893001478143671501082632167060515365643083030605768168502901077536453152059324081695734800402025867662525398383591464679114859972619812719871590230851305612657265376260754184505638408487626655468471284737051077938396614549129175638099849616829674213168146967549356819611035683803545357318004405871714472400916639449276694722249950262779345546814665375745171682467707060447336107895816395697894903009973708616675213217406315993806528833485071260864319971271021847476871440497607137860000167469456159380074549337542841577288309244888890979881519993458035464714580096379024779812586987031741896601087470636469861433013651584146150300641848631322637199612770342758498915338844898685363901874428870381791202159521942223942573164297183015491876990603195144753300478973773680468402385631479191790835823797405150846930990134685711017515530179064835200574852038337199084830327811392272027825155837727234516509338264887928065708519735978271005788401757375566888491872955885986755947943711197018455939129404932785712958335389550736260655492479893483651208470389833219597912160264557548072852954301045176301432064484860463097967652044478216166361246237006272690921812800840999676851919345402404324476536925036619868948746711798763925886015683788247631092034811239745805499511161080269750100689871483833047141916468624164211022370049304158047998083503086416731642383079648477115287779740924141846954693356500398075851253564008463037546847758329374115974554112438719746266799472234199759337894039000719385588252491533362768455565671246649697357642624112162547943982920679662312717200197483982323713599100909407885593863199811948424947705717970438618419535693235022005098960729319326826664012952211916700017341826290851654619991308319674183793945865640145704285678257458798504311100112653130155516424645657518014681531159554430852098035585731905993934338632260636395342711865729389847639149836451160291766756089691965302327558286916412650028813764942294921612587031059095674689787874195266964701181592389835946759168504803113299625618597312580483607319461182233356770225720355921379184424495441857262043200562040206765220926034384961226018741322726162976574315376934587176464503105842779209557072268956709688390782641393411348945010947228965327390018857699778806552946276270778021838647797761097609431360728486403448430415491991535421347043193094358130042714555586307872297508361695143071326015257113849299794353369160369792654560451172183734170037243574490501233110660589135410304396545352608363750657712958269875348149833666950569451054762750729222566133302123409577634240321727133154306709506520211973832594983585986546555762557675568078533268316907683414540697485259162052220617141887090750196532512717)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421295371047561678425012234771550692968522869658062792945080644659,421299991901787040558885520830073550364721257858704166158752724020,170161873984532893266432414244949898296,51426725808363558581991777006344586954080296638378017280504890,231610794736276292184508166804867629382917187700856936426922037224054535402559,84416119937478124540857959035077735490,231612340916177595521697840274102521817392041858575462141970473233057144288334,85080733578837806386502371849901880400,3451282950235041280002757442618859899306653955994809376998738898629714,309522645683385090199991381,25962128094038380723412692691301462,2535592584787124941598073861235,22828256794951388016352686321859888258162018863240136414472673981833761012184913720437,1897311299071433049008916683493201106876777503300648812989203903698358750886901005,19064335816264037941446228877389299423724132007177953237531195095655033118307846862096,1897368297558605621660583109762718468427460936709025020238353907781608633483572500,3451289533056690559076484785159185848183134503623616025392960008271126,3109815400085126236027799713050,51428221532992006009387301547189186021286358679782246486652187,2223439718739658382924678258441648310504189956935280045790074741831796814999270685,421299188236557581847367453494726519768223277000811337938447545634,1897367392490414756676460388505882458032510665574090920192816270648021786492155189,421299188261089490795652106779146091229530491925063654309679772983,421299188261125408659891151049263864987979327296554718507855951160,1897367392380647393060525972848972531040926306546081661743700778022000642711369081,51427657598579306448365751314886539338807403244097119614055802,3451269778564744189898649595502892951664421300123011427950932012742011,231610794197011533034723190372288895664586342808008982257039150296897917728125,3451189148238760115438208060008800033218717198085493469413615479469442,2535609513881012503499825984901,70159126455017872998844341213748784133522611549575,276875449727126210991502728,696981374102783342633197795423546388788617,253228319048638126180440218127293560206,231612340983588988757146790455809585188212929163193783880920503929034203641231,2525689059306906763283541833104,2773112635984218767575747278226,51427608534775659653843958208378008984968757102914180723684755,421299188261089483122634689985165996788827401835386337678616606100,28272909954657347928665737272250884843993597512417696866840368476526654869,307104349664727064778847640,307104349952957440931083674,51428123576005894728776561782084620440964411642302891533186460,231610684213942018100837517532651489945800387646628165232979953599129142605213,112910458045182349659016021161914458053604048319907,421294166408043714268924547082433676745543829717547953383246575012,307103760846235939498374566,37488252021240913507752,168167464004140318298998057034499405227,3451289534462810363714435407853691282778246449084480309052186864039342,3451251684643919731014467545360259058460639078268877638990651425469871,2535592586705766480247299552688,51427927416576663895002691913665145201388908443695252032107953,421297581494720652073472207886935038620817474554213491969499772339,231610794790201124242658813844516314566846221353216137533334402709960237954488,51427755753133401717286371447055788515994015646155166566495675,421299188334673223461542438824661515908729389036040194629209339324,3451282952243811840208207475452191087190041022808187519051826642466249,51428123516134749270876652212387629745949095079733832753526220,297423793991242603572082125,3451282953047378942052318030110107067570359943857040615247042810656206,28272990841075550347263360724979727352825927456298866214563017469757666768,170161305839356538904511919130093041105,28272438079887017028446432142208734204268324099443993192889176483194910162,28272734691963934294847304887229863706709409566107701528159254475259164117,421295371660634732424476585950509018796324767003454290402007758294,23071475820448961881443591690132053118744671166948419567805467695455307416926767625693,231605383187430792115346274846326575509139686580123621784235308953657113228783,30830500685095894941901859529307632,664302966736151836816661434128334300034547,696981372966463282975254021078151513257461,231605383187430792115346274840479632197828702498754653045114365993705231955446,20122527403839832278656700269475319,3050424504739119251528302048761,2832481768008691151386056275451,304677644146914120743433724,28272990846012063823058568692781793790812358126236761389417956921535018493,6277676490278754709722440042870082759082948661347463116287]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 84879508286921335930655190117157732105633858088167326925573723860824016204813267729011101011766646113686581439351134546826806050347133140109653715499841322754797442288713012648756010750806987475466088049273459906015386141573461018430408665453014888387821339820729977096679865430335961302082833159758035532898945055231588236229846878660338718170359141347227900728615934674049475114869669849247010266292952469020904758799445420776274404690178780235047723843490819404867244965735582341641490032303960951362298011988109553247157742112126399923238539382398237884074316622070406194095120317094991585411012814113623442977525996537653987656466102750701826077248705339580592178292583473284322313538004420934661891111833890519005927334553847111915570714058407730438386437793276112528801825557039410487235853210746504200275456997237867930452608459990682952413605662912575316868994403385562188396169874614091054299437786357959488578874015318730348616930772948330093905045567737919579844542374603645289682743127523265130680165051695543320707556338662936332160012916475556953843846414046078984135965983699741982784084995069302445205316680947440553074795558264038546031883528303553098974242198541891640614419122686241946511654024328787251062169708064490162599677330259624975279461066232511303656362142108481442005832224257938706206856687734797843176499213995828463261718089629859010934292126877237493541053302844050150466657782381619331575666484132151698867704404279574544575133840368591816630494412143612821785374204945853582000610663235493585420067627465620742626484154530123662143120796508187689709058290870832070070766911235751890522291032232290278886531817403052208149111818729450989600314251513309587760611976654425606045390482043005998592221104037990713059446045409395361190411403639595728854514265110375903332559264551101547485791072373847258231197029538968995698558435955332599560735097513424629100830221361608626127828479799188210804965734042515528645208532845480592892140740390236035296629607538917044383818984362541912847326764723506360026566685234227902015908683554303630968014696592122360385962613126324103004632557682916934143600723857603450261452605069610962816400760274554531401036864483891781221848860074940271282945213042218213913531442857271513735840204158508897873144048596243475844209500341772919771728991931450036571388790949409191996201018727144212866699074263092482374838280765084219197645391203581259660207778747820675433385065707445615228520359817604903273928079247890653326544065964459479045521130849071087265931185386449862649243276111788390714060235011752470439757127979255780091007021455025121206046451105276816310530573809094428484161124125291846398558451322339235420949746988775792485986493679883165194254465516564576109616114620769555575283019112059521547211068711527400119913107270655119433976777010214319263482775494257749474213506288384472427316228511666019517521270801528669361731915753954519094659581358640267564604169899298023264342283643396201391053916598815429131186537197149175374461054795379313549453766069119623312056874679569747118485914509125969360964423746273411318)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [231605383187430792115346274845595155537429243457283155453907067192455818819244,11882650236222268960022196079025903765054608516508641619398972823283025763577034912546403457185457,290413120931959393258539753697916345855152340117958219391023692590186960303916,1393966072005861598183116054334546319030065,6277820162831970935608491578492082837263844072826653292526,421287737822114271903676653569528550029027753019286003582913394671,231612119979419602168676300043315686447064222434890860446969824431345996576752,421297380333115218509212205571493425585452883728312821553892341757,2816295215634717303493361701686136245477761366682762385532930797994788834727606271]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14805079858800020109147295171509863914189729062185723033354179025442952750017189641034679713169105855599940268646631251754119703385308730843359166358814075754891416692666217477128475415882069722986845885044368650026741325600962291218233361611046065302687090034529427459559018706032522023474141708606454165420665893500407191482403454427487171149006126348137883338300855417712345615948933963251874664485700326764437875026819519431310483844417734537093619622282854365779339493389354523667549758319700922444314745892801625956874466882127536540377930388505708505414011197997973462027903693017892834138268610766009378193743438037619192868744016679319397996208332725558990931610534195271991493728353229269288926005217036946303148761237248854002192153739105095484478088243236657885747425894197464693979943150528791563065662995290634185171584677755392670402077424217627626757474551396029069280251095732955663355769296886980580556527017289233623658625338284228974696368527469326164417744021360899317878448814202840806385135438748265766070675056597864765404301493368936821441952407322613907412282525398894401418352049805852264629742387745122745399253949266871912941405271118485519904718525146073827839607721559487025850864190291027429191132268865395209310302810554535441892454061082494715036239048174325196713547376896395865509286637042234862444358861818410259063581406520225454261301310466184521871169771867405805273556800801609178081435536261985309121510001738283622531271834885557130670495877422457175305662369811741577246661245053310479716694246978251840713326647774188652262868007855971656609020427395142906766998337351072858630593496724651367999781433416534812444004862435910174029259689895483924999073256542371189983187244789209362577237365830340121949923908544818710705503844133428724849287633748522908696431226577103164506190962458425804455558174545394283855185715687624126099638506216205465985148578051430281424192643465350831848122082160087888084497849850296042862169547614497650956205389838577403773853678208591049103102811695216236459526895555746567567153315163266197653908190121189698417315519673513928955235387931845800784179228855602857984826481968330060845299793108845321507278846298755163807695190094056504786087336286943546012560213018367857189353428901238447798663113128241294680805198817166382679605919041580025686896177691449812210414813375843890649343223844996333199283494216899203371759197368600295177800426618510601567435494209934341115371217893765786868752917175596322775142608895452494774696427106810710159403154918189783436026358885152143915538042708072398661832721149670997530169511121320831216137337847971661558596362243828312998998027267869084572495351326289727688305895107392487195091846825064905254619971323381329884023076948242806488087593544632425917801526435597440906482174551597546190)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1897311299071433049008916732667766484899033096117642213003368977736029523600521231,6277820162831970935608491578511944281177606294024341600421,6277847118768303687588654701126544742298967748566496753832,15542774161993179537481045471568733091745515573786427846717900879618567889488559519975,51428221676664559225613194245838392197065602043707985998821746,14318407036684603828876869458523040495712254372,51428221676672232243029988225932832901364617540639246236695016,1897368297558470793951861856097154769745668395590860834609169584962738062102018541,421299991975331851243787454127783059739914565507039368860677880319]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 630297875085992079402463834690721384931796500225427478141360321231199443759378263350231034067371153704281201905568520975631325411658026594373600284547073235191906412970727178721705334595949194291926294202485636524208333200726291916024366207529895972037742114140594839280015102802366163364245485328698394337604828304446691072501873634643756972615555273183627344626657609499733688572358340107781975570343898723411818672263511545098918327452740884006477536342301362002735922127449677211568531467047610383171807821168830638048024436405574510500909493116906232454075780623897443800167475318280603759613256668495610245946534670488494324888991078453768757767458190283178481248316535437037189625965543565796044691007900339056636506032452835279657083225737623750373561801020679639238731218521792192766554584257287297357688189064539106255168581278680315979991357023153967050406675182399948950075853256054056621288298838214721555205329916364716689972501874230906089261235324687857617093057751820057442218789736404851798528657435565309791116626231434187631109598713637605111337241088418387406452276108445372184133705338084386575706850602586538578886524451895108766777577724959118233064454818852033859698333444746982781300629601133196184894754793291366888931932932571227124471769358757969638377148302965314118526815883273115831357422517929200133938057256057219589662439775905773128075306209357538567862115248699989225371966327718057200486505874148052105888846835848173130902120160555154995532163324322854519487589000000777259884011474951373942136499072927724743149895847465648634901285895101136080411659892238359449078970427278038286796784001441124418270270839381238567706152968354490463384151642595956871744075049105414731470399004679543304182093962897328401287613911331859925568419528760288963550007482958916981035408829831878048433391017938043415310310270102748338235611427753456534048349982105222501384867892142788150617679465946871667969281482495057746212417814226341548329072156066418887996551034109269951745217956925240479550670951751866287714503320914901676557326819021538954709919888361231498215491322286021538299298877877742058767235059289415800595698226259475223425441479714063890310022213277249978502113448134818927421936326866572854025751238771627382682111202279204624892423758396369972769970691697568533935168713824942324036557354465352433282127732135312733925787400621394467959364127310187115936112416886294632706242155406964525258949606680037733205146555339158130579550338629725506410152391769327520967685152644008182237577407319376363606880653840088354660112986293539744465155868393590893164785386685880409131146166368278300665604715892884803215602201646758645770280666056138126672670345361998226022602244089519037568794284785109983342164803732310427073253)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51426725808363558581991779000186590579712349466434344328804864,37635519740046482913793,3120133657793435000284811966348933315506357657490678510850006285945543637552773834,22828642208920745747578658951779113255414191867991028140660512463470525667045196577493,51427731245174811648214065339321083812201614748066213138971404,301058541308287835116976977,766335469095699577100645944640146829982091551398345559,231609579934539693236413294055613825173675135925508020264007136056042510007128,3451282950636898315877871054131962728401312825232922425094988744801113,421299188604293654296502408669619588345417915600541924573975067484,118395950399195983826317429840086650120174567570274,51426725808363558581991782323256510696808092811207904708705123,2228553225847373309856448691044,28272869467007268888614740680375123433496012736672952009622362141178116967,28272653759460354233564789478329430361313713137173415928492313600220117864,231611125993140993674645764574822548885239664989716370701248062816206206712682,51428123453277390592500370601637040984396709855222125737458542,3451291181573496499689027384203441139247117947765962235997231158573935,30830530399284500495442688662485872,6277799224263522125901847977721813005167201358915114023793,28272977359460529109316159201234166147116359554100681643848470651689417587,28272141502371922865642856548246241880938903493795106524711425457762384764,421296576962235660988169697806326465438469702116101304997786336125,28272141502371922865642856548246241880939634126036516049322093228535364482,46051902814934880349880126032035190035019885226514910940410904380932144015,11419364601399029962878819856975606265803717523,296221952586148968490285981,51428197177687992844167284747654003367024555177827024256809903,231612340970117242946382629442049592502930575910843168868497071286344083749861,51428123599955156684308735176958852873477962414649744131800045,2535592585820304750312342207470,1897366487313238460339179921684371519070062445248659927438345327499932815303556082,231610794790201124242560668279386866049941830194543150175484395456307985300469,3451292826476653638557772279999664031169872920321566644341748249574390,25962128094038380723412692422671351,28272802091830602171446791554767581255786093658968757879590457234284788728,3763492480381408793662777605114,309522645737428285728439291,51426725808363558581991775676710665678522590400910434570615804,11329638875768803432492522061850542391353064447]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2436751060526530143861605460624275110721793452900049218514430918491597952763517625592317710914195073536289126489625834014230698341759458138659284080230356701428638125998962328397827957117943235719716685242958128009215037781792100288595096303612696905731981752994242105274975503721841952635330272322534504491252347098648839231101932870375403387416571118376948382549247743354771981234488325317172617463776125474334841816917564494890484035338210162599462052429471860271248874846864493116433911111666419559219517844894820937270597002348529535572987156285867730792251750394314888185898476864393073602465383666314992725944261532696254111979503761377353108045537673607499888384655374002336848482532299519425396184657248461671238927194258076486437438490299041214788987194631755707174450501896215817260488635034357267268148145447516363654277702534130721939284130157344691163621332261649801941917854502255839276462705525054183701563609158458607861112884103941204153676182741968747717207730902292266444524525790299410389955220734656560291474387153921844363592445231719525059139432328282618120131188882928595296748948607217272211787528448048323688837357772972822179067758913914677782804683547435781473594724745203200538996234277155890577490241094077636867651707793214809125416115423775754968704551278334511870143877600661681537459077975139533136607469493956371743003554656608818982126832351764449596125663609549750446926325083904982946772421233901781032786112549488360355920007037936688795804007344391116307409337925935875278641219334803259731084498115288353113366969904052411503980795268544873019433579989465597301892804869746231420979778977602108891152940577740505408575899390093847006024325638348164846043742982394773665245209837448267558299094847478659466938166639699519851314220041824008677383788323935916925709958351845307739837061816575684236607994800810445445963780720180578245318717388360388710193287222005635568249607536491989307048227043409545483225862800053808168958986659115632102483751649789175076564166695668470159820831616321005027287216257874256349102134870760165859887613363546211929487961263546292603920652379836924662232265545066583056035685472511486761171953252574016344569183287049803196056865331115019044824776754324480235392858139454215381142023588237058306394806376439662442956267438041148766551861832985275376791179744692694260730986942029258685434641720608750657210992507466111314803897622768174184215962900344160208900218544748127471792493737767140228803056710417412957113556513936915234917786161786947773694121131883326210051630024357641384454774509775497289380503494405947248040382515982381923748294714444640541689029470869667134508032181552826896532500865511719653830017790794738050022712270954399457601025984743963401008972867399948252730214113010930018835041998005101635681996863697777979121621825126633800706516830775811471758962124255036451576266245964835274114952847400880008973836813563862530536503109208274023538622)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15542774161993179537481045471544225139367497531506566711915275571570138912156539665431,34805823226624287072301441459665944,1241498965264318165498629969629585763384348,144231623374467984417060328283101477917,2416744297419774144188091251742,2060180081139954184440602868768,28272802098412821169883488238928984282931547371292509103092734437249956898,51426725808363558581991775676710546773414528702386750224088099,4449958886924631077,28272963881132700679879574548428528996241400394459521121880245835218205734,421300193014131102126987282143304518307029827611369728656878287914,85080734083962077393206224299293129773,3451287890564381857276943074265077354098602513833952583427093637282894,1897360153387205333496572061716868508425446846914475022517460514515846215419477079,28272869506506810426347149680492042992832291280620685048923403918983478370,3451287879114874723165113255562407362388453115612257443549025932852396,3451292825472219293153909353913759495171494823569228670945082369031341,421300393856965481069834923709883940803369544406867475766114172078,3120180705397116363959857453399619960678720274097668376760360554768781716078509237,231611678132848730290393657089420064216344771684857917751652855942750523538615,28272249347095908756358247537585006921551820598215739700994071008711720122,28272653800602789029767574810738729273009510229858249379273808178018958531,51427240735845851840517952205497507577821376699737527406738628,2287990063768978781201242537157,187009079664241770629961206348676204610863258438449329673447675688962726813511470791539910,28272141502371922865642855816201963657761087296468213333368495770868432071,28272141502371922865642855816201974549455528146941807323522129653130509512,2525699944805182400079638379722,28272802080309056819943790524861788310812555898497473016974615097164348779,308311652621324353240776048,421287737822114271903676631791456985721619003023580564538646281606,10142403206372897235152077845872008,2387028893541549979299991535029,421300392532781577976469659765761916951921640201366557277069196758,2535609512109836820040680783320,421297580391204124743487461335423390184167987054222981638447873502,28272141502371922865663814482260948270356396978310265355674580602875493869,28272141502371922865657825979123578934059919839750780367120263687456112124,28272141502371922865663812289830086312413774687650730535068864226928836094,7761519647993129418065485932969708274441993727]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 34785737513205260857401668103413601962249553978814128398786046270461277818417662171190154815814647278269087294826011056973026945984876313587166875326948075325402321165181557739856520787967728932966487157820031216982423124633194988122757256746464255991256651202576695122018676822581388524547671562569788317900237738285516627847035173924169971404094309122104233073056230027222174713564529545235739633260660175855426219446862457675422832699180164316659060533884049819311778593230442045605095004639545484256480116874671411184717034711996815784328510071771224270859595479522332461822469769234755941183752442717690982477102033249876012699312822082710336058392730449296502360299715786017231786459581298722543321302886329302625623267259624903630954894114912745621686030930580137541086801709059690401639048240208576944633642335411984278585940109599446123669189339855232687271795133092664994006269773563160354061896603918402692900740620812631504800921794219780480753824548952033656461968736779590719021986741300517348122691714533228131445792830574987679082816696300960944719682518246629293617852992114271309833860776238953725329259950791371286081119311755745046256685341326177347899486585452858877199650238238113212083492145011794813615376146134530410754564466428356308083713120605294899514577352201594768115253868910075163387036393530508712067020419159991242741806178571577954192434278653745590187184541595321149687270121840663433463871233763182264898332677691380173687721481616965387860681941078729911650868885747527352789834671648918014157644841852301607364222341179687976826550928660631090373415964069780193585768585829199447123915215267195011643181479418781306904303672829372242427535437978135010535997293382345890780900960154581630238636662135169609968421247204981170129712573406623455560391836257486961194959900064177535107157089226006398005593727261789871520054725660529580708374726284206468067121074597317152995991297837533870233173723579363809095336669482243816727278443613306393199618482259001290236778039019650601387896240773977768336675534168700318694512296230026227816037273703540611591846372923335078204005599971273272924301002335901468502984944528184220284748063073431258206791221207092237480583933122005113324308137252162246189709052881706531904873130894525118631471673867306369166486484957323899754195101737756886595584480544184810643326958636452309591133280843262520286887821403387886413267826227821978882579938029059410697466805133869777835383449125465350327687890083139461026934599573929151562487751971463858801970657129278176060668829901116975851181042137148413479974627639617977996804483444056195313612534419599081332406509220777918026565992543416393894119493045641554220400941766038558727409502247294993076000033874885720575990124886068558563563267995254797854102764833759615912217164923401671035361572472581200912271499267236907740345689340388889737299175197002701885302045440564877502538215875158978615500646534)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51426725808363558581991776341730321666573874544335108929699450,28272141502371922890204693031023290288228632191815072585648172724024426115,1897311299071433050657233848441143164122228965050393413318803516477910340041358981,51427535025879185370682417409712719533693547427557350829375110,51427142695043352275977788792691149561834686865126319839428231,421300394028616964498872772725784933707693455773991336963929980552,421296978770291545920534980052168370266538182874898075529761963657,421296978868443096264429955527338127521055641369479507745864859274,421296577035780481172966094561645284975887552324149629831553138315,421296978868443102110570325657689006180836708842356214376961588876,6277847116210675822259574594270096285045472464168614805134,51428270713528711580802972536949011148332570803858816246398607,51428270713544422857225086482606675440435485272643913892937360,51428221667700804442274240662539513555735714224481304321638033,51428270713542961355587755579688471755602768989624257960394386,51428221667689843179994258890652985919490342101833884827565715,51428221667698612189818244308162208028486639799951820422823572,6277799224994272944567299436823655421525342868743080296085,51427878370725007087225719388260888369957983412600738460122774,6277676490278754709721111301771000797767021901140897218199,51427878382697628500240476094185474519569773909622137852182168,6277799214033010664585527550296019176153220221323586223769,51427535025877723869045086506794515848860831144537694896832156,6277847113287672547597768757862726619612906424856749719197,51427535025874435356540285235454686190597483759362998233644702,51427878376717529309512560817912521785454137290268772241161887,51426725808363558582035343784108038575209669324991250616991392,6277676490278754709721110814874313559245699844466453954209,3451292824467833966655266663495498190991188448507882639530658362736290,421300393930555198584974743628795060930938113821065834205715807907,3451284597346781880669269517296143456767393797667948092843089372561060,3451254976456454346719273224865070222783991252376894990377726170807973,421299991705618622362097522435066945323889820430861455179778539174,421300393587258238498851499395520869839738357629978529442127330983,6277847120229805324919557619330229575015250768222429298344,421300393489166561127291470494215126013713803170627389641926819497,421296978770282568281486086455006780426573751535123712057500155562,421294366515115606762936377407250699273822747311074030234847592107,3451289533257189928868776234453337434595888238235722894008002597535404,421298987467318906730321521399465528293987562845804706179820469933,3451261558474953356748233460193051145564843031656607239797135791013550,51428270755432886526354621007685062671973837543433714118606512,3451243456116698728696752839115725735530274647383748012938835663437490,421296576962184777347164385090326285957237372320772006249563078323,421299187329251377985376365683298621461391896343365137997216792244,6277859094678095386339892191670985227701101564191737036469,3451274723917556212048501562829843431394640531925789102125550059044534,421296577035759529085493318737409348923800078562776089919168626360,51427682205309465546944471166879120055576584965482399263014585,3451243456116404462613412149122906117259979336769659177920954633731770,28272357186882376418093125115235332125330962601107141411658736462256848571,3451278014123250872188398443440698955119573552850946791945916080635580,3451278014123250973956776714114939194861972874909272249595617082785469,421300394028616966325749819389413581462299496669345111533845659326,51428270689595891652511578539191544850338292641806889260596927,28272869491697671978653914842029581884309281880442850432980895505617174208,421300393856995412623412078427594403627723273007366356340902903489,421299991705600663429978000300008058444665402745115923080690450114,51428221667694593060315584325137147895196670021647766608330435,421296376168524948799181651816383742330562237048775406982448725700,421299991926306959712845279106198928630133055533019736342762274502,51427731200269442956582600986279894124441279996935162023034567,421299991607500003669354935669367115950814990188422884704050921160,231612230515189411521598596288506852910097270401252488876839460388238453915337,3451292827882332078494373571014249360804851210038794544729640458960586,28272141502371922890204696320026444154961742881175070897221286885370281675,3451203958382451341657329084393471111697837825824770094798538043473612,421296978770342429561540292768167981731348379856506664013729808077,28272734691963130825828168547445346414840288088330347192473699947690507982,421287737822114271903988902118585696441555075802654067620129980111,421294367250806256387034051296549997265382797159522230676756020944,51427829324890888566738331176449025116822082630389688822054609,6277799218782890985910962034457994882481140035205366988499,3451289535868905609505404808200228384835292690805973906634985469820628,3451274722511215704106692675291555531519344800302544584480102014172885,28272990841076957153748721814505668989938635943301194908919292434568363734,3451254976858434000199511364098995489355192603922929615020505215450839,231612120033327975565054597286822615449522101040674875761420703534428389293784,28272734691963130727682603417996829510449129415342989342466446295437852377,3451261558675526349188229655440676921857299865774827440643493644910299,3451289536271081563104867798692492889633190281191665638822819436871388,3451278013519692819393214455627750532669641246573750008009533095853789,421300393636298095806559942862987893479874633756266063571067518686,3451254976456527912491545494037649776403587542023603938366290679742175,3451243454911176409490515588244704802865827070738741322524153559301856,51428270572849313717830773002951647400780153238416934441500385,421295772585904333379427509299164414773676509346152178964525137634,3451292822257803655457699679516381414979008575682651919821272555896547,51426725808363558581991779664800588467334582639879357770153700,421287737822114271903676664462552300044585906853122273049828572901,3451243450491827050601974803725644905426949378119168094023167979732710,421287737822114271904078137769810113333657866954672272728982470375,28272990834496144005388469153261578995080797316723029097620859724800376556,177067714916175242050127648631944902484295203009744461071932420945791634285685212371894007,34677824835424031228187648371092012961857445485903887746721647505113005827,28272990846017085700615288196055703532036058227514264912898731561453010753,28272963881132700508255039748215245305988939086311907294702740899894837118,51428270572849313717830769014456363646170432055047684277845907,28272963881130691565959546903624556294440420074236476695338864885684944789,3451292822056372432585724928103993487583865428881403840503094378414072,127330230986886284102638536749452006846373134171695045968838344973766257354094034457903103]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 39423659349585046037838297144747356811231957501676247959891778184189069805942402897480046254262047669311675380242296522922716768929543161838877549503578018028733837091399246180043524615715948968911742473909722818073532273777662625134689030532352707508221173765638456588923414187093269789016925206986915547962494035168868126139979873794198856197008624483060354810314868385955239558812117515234303852569243993704481994728426285580059270108150878031451652866458300944430489283040611793799928989504688620068701162230749702149972711378910781634488423479405057248943909192516865083737178696517299709290566456683735566361641824105548318655574389705009505754707252899608166013049061589856466172878807883908233571973126016049822915559206432563410253875978690366947990906390335258438572179218650722982403982039655519098034245868982791163557046821890021188878035880321272402036555837405176915377657635824109415773908138385269525202763227839718217193668845753034643185178096390868047143420042514290991471410340572630238128288795329122676631395110922934716547419584906923982387021217067696886447962290144944593197634006241690306203306070138560287702838769535748898286525076309179020557325742293320972988837644334688828120482092058970855289516025794500891727628612305885031255481207778158983605539444633507510365573493515588170485909673813256810035917331437319456517388961847268093585531255189526747538967828677356900395264779454414972805585327855721914557264080891307988563706485959819241043651239505764263817479772036227462091478447152064864741318779194115001626762051043979276578449249368813458990078909744331762394810794407201698465532257121914727542035856335458134292773344512136130349970589356159233926667725489597889392393428049766237726709982200841513072258155376245587556292381364268448870925456320430937503356649221588397126347555689917693645882459677143872638797641331959243562687773025042403893329979233674145270506004024568871669312672463261809458748506088911302272127161095019313996447382031354272216748217365978962093909767572617587258877200655718302298079101047991895775536940522046606901217066367650283973105705753234214608617378548503203774316282830767088799806661664356256509178400455638060468771436463987161914710321976614198213674320241378134703146043223941139939556533600943257801143191344983780003081310658033534876537021617333033319804037164707420590626721878372606481652824586353324562051026103839946361510179572864137807532480702615548081162639013375811616004645097235459280365135805638137758638258609791474242434570997167220157655435845784145286169587358300732193860863305325499250304433856670005771253282748975625678174175021921234701097586688426305499332065616657641758372346358619879398309300050626679299539192716959083735220789344952248927469359476919521983079526660770984890090717414622655097534085951264672092927813301768245564507239436078506115625363947031692511249127228218347780502928312450049238010513526450001891535340069163320085431336473978369091333335136954972195348673814253824109254932738322001064302608173652482557427054065352088923924146832986073711360650023716692722446864020707271142278514803531773974311788102058929119405366606153457993533220241930077528283535522607790158290594421443773306080588576325950501990164719727178773055601710397364)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [285340734711847585269071979,231611346848976364711169545245916136184109922682711258595572052758063010463853,61873392380461404363075256348226354946958327167534610234392731,28272842526812281371103220045569380864010403683318566776949285500055109980,3451292827882577328670399258914433047468475814840362713732557353435486,1897361964184685208056546846109266700212206430743414880316118381131618159693316451,421295974385036891044715476457804912213695491069637907836168487268,305894244352561382026789221,6277865060162269740946138795710005325391970124272061825384,3451281306135745506064289041075402654279525212427887452543967091409258,3451289536270885319856690919303056243444967004990702578398776857641323,3451292827882332072508062864506871007355661458874710350693928892023152,3451292827882332009650704186130586073697421737606518855164484379918714,51428221643752638612970065444853933886846700664399193672434046,3451292826476261310719844552690856764887463007413978972900471220912514,51428123567018390276189367546817189204457300021465296942842244,421296978598670004275674950051091822078602318867341073480838201733,421294366515115606762936377407915637869500652965975898402076410246,213351479175073726508293563716667064713,28272909951363324824270459807479581069950353251308496047255543118764097938,3451289532052280697675738456833950948680406891118296275364216892211606,36750094003724708790679,19064335816264037941446228877389302414321589721264111251514970459507809349125590368666,3451278006087555324838076767447754929081929274102754809416089561645467,3109858921414632362676747092380,18214418175915281472918964293153982957458027091514440073674006899238192843995338654111,17243083729802416937459233339742223502309455845576891425341722900804191982020471177632,51428197013063352155165567813717930772355598876863076519330209,1219712916790592719588765359181603856695718,28272963858093226176092113903466791680771502801993523311576867289139954092,1897367392932881467205753025369193362455520705312854041282790246471600934258917844,25962128096456822802563099506819542,15543233682906164925413180403949940375480045752062053868484073473984803884572915778029,87498573974404274429067215953112524004385872865506045817365639844338790589757041513026746906085147126,34130605748724711079990765576166376540797806079567882437176637574887270054360176370068547546781592927558129881446259312542207]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 52427959023765621679182097985693238777123078281497793335601790169803580403102101206343608720287693765075720957274420687403202965388327256013825468534053376304856144640895320394914266926592998283765882270864491523341065363606089093554701884360821390171817142394883467040728752092348032400830497452553430157939134661724155403421636341034846056726380989275175990811169681311713913311595653539802613608952744915567623888044294153582479272318339911987867686811030081698626498876904094296761807180971717501513750242234623398078006404190891117685403768468848104505242947515574057631651144908387435980524555357724152557236264875554723797686713179609804746576285196007274973447423497528692149073896699155656532080928417085446791089900434467643091253663824341676084851877327119346354851756947817558711945030311232664340399172335074150686972088265761922944232908972745632708506055251891753082405387433273225730638969767839886682060862137448991186762633435984113107995734475529789871791253991958338716830356367597890341272271846167796719541941780717756872279851032887836579806410714782787095762377843108825328420530647595247184167484621134249953118692446429543432637906579287929608040775658265520896977791571237646022594290141838195013005052685409070632529696271869315299609755068683839372875802450150990156024255598786480169543560705068358522662448764548603917097734881201209745814749393862722632649640827982651557889142562096056428463406230208864935897289206214508661028911334760603775350934968409808021457192810077440754695754065745631311453599608344053327699540634943854395461134342596743528796948165594016022862547693884004215288413328859548212366790154334763538793708300156788006384810158358431959021478103280160876834213657808368422235307680149481042043293880937862277299388053161691464585263681042218238622418217180334745348793384575064540737578842533778082772964751196641330286842381674064878763360942076910337068723684854121321155806307105652853639839768730632507668352507755087201630899846563856388781935331537308484442674765076212108091214008921741338612175407656735707424192863258660452842841142203931097491904373539634722436301729039843256628736353918568461176281476255265904494599972057677563884293401896201224283550885401274150808783622190427201038687509613969712469975998218194733108651294112345295090900904127481404349134414341950485791352253756016037972970429348215389430454377027009677721086863504419509994751663924164795641738431237099373539975079320208432372497651132934896818692709330382964144968494964914494495224877679689350394781873375504324085945034136337413554944890038746217684947282123390882095993022043594583248212680985452439122188662042314707291696366087388185282784105587924546547348712988167103899655851471915192716073259414556747961101965386651186344474413755057633463675596340072401718595940238905529607947989219785460807002836836309362554040442949325268301126523132627183505966985582077287848)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [696965421338087839006106409514704732930664,549939509884731430982042440486895825732262,28272977334774144296162882120859437982520587858465903577983014037196555010,6277862067006916487256962314543623405115371731019411931908,3723878399419406489255348454150,28337333719231024775944,421287737822114271903899699133136273761009555447630308240711402250,1897368290821678810079125618011872380467548689246149029394541557227423346157175569,3451292822257239688118098712546738084512919004002293619899800839701267,421300394028604981646814475846019294721069863755086854176638419738,231612341010568680072007183805097011102316039288615336620474845123280228500258,231612120087247862872577997332413056477671421342530880323984157434716290990883,3451251685447584909580038163651420796569549075657905612161191622656804,3451289532052108995317802798905529879911658194233056810857385606693798,3451281297096645438340944368011374612573116314869648360463260888515580,1254955416763957970540914210099696115772411542743584590066666368648580904029054976138404512767]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1000980307751027876894755011574821562476168374630407513126859481219781673447895553027173671931376570696927510900321187856261759888423617499356161478261564181851955537994365359679955723302104188472419353984676010829799456632591495983470786062456282583650607240361809842503877221497552722025098799991834831013730112230680377687866464007106962989047865478756527286602127154813162109355690118864733303207425894490009012321546267374529322410924498149945696713002052380166986580162990076316949369070161645714466135705250806363365651661338414663315039213668015033659765041652434845722402139223158478257704353918852166369388713910245317348316374847971599595291569959012914740872263297567812388360478608161688663054775103923392441274215273897146690613441738692168138281787724193367346307921926590573784201661952515051919923748938638590324716859908922999115909014938413031259146918601319455786827461283641625478905119150885284100767970521829668327068222987702495296389438469178291636816560820275599407469473683337508517117419682822953180479635904736750369985574217269609313782812931524959357133881531878521688409506722808338011193396948512097586272837916855499668835818790135577813775879744415148398236901410285975703948385948966558558316286881265074307674181056350026089219975021142487597707071706918927174885052518167202102046977484703842744331796938011792945107201806833684682007397911603651304078255780201142338475744567248926198009539668353006442074008384904777313148899543213959179068933191519099850001712738616533227535730538928885271774574443667533515796410610552268962660861391305689660668195566462064350022826223481031773487992942030663408383034015169066458975846084611923881664025630716281984764502807874250662746407934955927712665583862396488838884531114904421447265982683072812205778862824803245046123744610639380347401267561523021947031047643797686813341210167362757708882042478169232481955962382145415296408193712207607405064883098855025418068556795451012056816184783509500097778269593192076349579782929401031020870710579983678866971710809643558819766328811801994908758569834796770533034406169232628987400767949133144504888713612123381146384471570135452392527963872265256597764388830261820297321897046266933585553357963807328616633836954128787046196877654412211744925118603752991724133808981606657725035301487780554843275331523631432428026762721263093311495698937842701491947120413097523073485870259984306463759302444488648372087009253550106348753522289444776605793399027452586027606886071326950838815342780811914876744512400828325280277452689724758513829596696211392359602468054625767273575690612291834036028949713901360585497618478726951345729369198926862314995310060798524256683579301457888074733403975954187767267961064024259428770933976877114655882317503475736690414476929953868419543768151403685861627873046273680342573339232135038871922961481207652)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [35450820426264574372380341027577591809155801295673536573109580242107679755,82577259591018204082634891873244774972949718068968347785570310438243178208642809854514946629183882285,231611346875987322019572613518673781284184646160382715910696926165373327688807,231611567192602373577867383065676176908606089879549995596996976274515028264048,127330231038770181478545679816018897330970007039433998806663081928224061004808561788110067,1043085767703300646003077994141998388232165831513139652925937957116129559741422105242738083093,421298986461992851359978560548263502511366737654986372126057350569,48253156335753848005186637795018406851515931854918524295011195007173363582608520966163262299918678117697787676085,231605383187430792115346274843768278468970927570963265204863934380590762837485,28272424586749044294692609590297575337032870486377687762701196816414623215,51428270572849313717830769014293658627503372855731097661556211,48705269390755447339846039351372516267958202137408385154695575245188256539962608055983278666683386466572945212927]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3044774958726916111081072608079533686333212902981015992588357862405476289218152604436343999714686941205257472122899978996352450679541733461423767647856894319583692940169601849624438515389832532067264283865983030819087809710524571435188830841194735316972712866945453707883439190795442106580150798452920321997919072218717374383733023843171301747730647617969594157700492674361084520831452445099381255411336551993474895025178809742590240670684907481573964996108550590570749892842786117572178173020827825767547262411449538378695561294980241315681777058823307126649533171730715833625439193754819533943256010917358623010374211264886627876348427697408989561013022619642003590633426742539743916380143020305329266921359392201921333659152441088356503083573477768247610975872557618269772344853484145275886093081295993605692599424893354135324418132916464823496831043539133820252411917606990975311363109284165168229206666209302930380425074873780337746482125970385894510047328692281357767552988125936237359248099504242729054912021429032947116261395461287499200708282028814982509239380075074900674000233291395221691847577817044495983842888463937064604726437882790270504060525951068114799003344384745200400829487358286501999318559299497916825278248743737799818741637401906527953913598355496359444221143152259214104227414235063996436199958703918901704601910645461664180303065046835405746610124852858178018410248000674807898207065911732216214921686934501507393403633748338855321137188283560750198733261778066201720628866182983698214674429980579407001251648169202468236374321197964674828528474536223280472126441520590752470788583224500452215593973553052303208483873471414821007032671939205300191327875126963808175265791062640515664487194781986913306805891223608074994265480469874915146051507703179288977657595306754732411244042544053099743555938588161197245928816110368473601691925528392669747394257013340110388786496033085729987258122663003451498872400890508012510623915284523143199882417118621606317671360322640860999598514248597439239741146553101398471210300349683423843787748765440459845296833471805285338126888677524051185913968858960311409473648563356041207425226094579272962382302492524793274464337896404732319974923526186350905553617766110266540678665199027939962490316119236195113653503904353752508736762901407802952241025140290211797111050823748530077408208773596493790241612098589898245838283135371110457589895426603722862560786846794534238251034064355717230447090541965076261546824632911309575799917466853213707481349476259606240782844602981355246504354491259434494771471573589007769497697868511526203976419204590976795190528776145676053840907321559302071269276827464369413773033188328092795739790126593238215665384355658039586301535876541085213163557135944590614222165372623134448)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51428098933348736738278632879426617837605948452535609637389963,3060335275214119078537056306829,10304702097283367730719051308517020,46773628245162911208470053281782715366975487362722,3451250032510056335426143423640488754090705876165278931206319398897357,37783490024808610645722,51428270671624536635251324066212959624691304064283918374193015,51428098933348736738278632879426697083902350011092640801933177,24989077542822864854470062235633530,1897311299071433049008916683535115514162484247461290971231670787360736140663801725,421300393905906563154625946622299613248053985911159299101007234954,1897368297558309027683211343333408044799302798210214464043162461976997528702273520,289508496084136505243580223522333582850169289442119327511670622854331233650687]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1034107639068427710667843354059962976005712935909545213072468878938649264401563187734704715173557386902463455718392465206333141414784289872667412649049178107726273069557275436586935102230869058631849581298893884349804314228801408264890589604323745981576067108906573748806460144938301052606824306977686660207062880375368418723164680949116223257851625256320373239686997038337654714941549803020468324593386799854742203780422728783227558988044599491340938115995675956147339737482480498009087226758878456159909425659238215529603299207177851666526342973895198186327997180926735896996658405108549526561296769559970627839968581974341495296767727823607419760995132454556343568500614681933706065286262891733244560078049401745963970159061598557413063607161517947275315800750371628832991763084728715138746688698765616472812139096095050403193883747203125366645841272979223858670433584507674760533136438538333920052371039949023079315178915867637168460749027399757841089683248634485068210257227346212589942645509463437293101028172607528729257941023408720036675830523003336458558318166409239983351893772888523451537440111255794629237597510828293820149810529868010076840721209053930928318386460761463129184599069957265697216803964722396890163803636472740700682866177864499371357416432673304548959370882789916676663171640754027462029678458090032892484900082996262174436705560963156596908365017346094728445722273212626929496829821514747870245394430090358330402398875308849842334388161901010414676866842725129543918147328029939061366995241317357278695499867701371383707838758328253377670634728993788995399927001753635576448861295020199037319557762287727140339194171447946533653113492778890945940786390335114628810922417705212134609367135725911215604638832632791703226946263895073756856784029300014321197691201801964262370784015038580321191708297867597128767694275786689675578874538596383948089848721924014348325584021466810761240672884387952593367986552694782345821903357877771902141481896192050051915778693745434720820304872338286516434009581322617587055273858687035974636050043998265727791372340685817726048906760925474793137931871657498496172384317685056890624965720868665176650505545673371699306711920578853699013818150671352016654184241933044804341872146169583060465558948810508697422085561630556104325459130983567195951567257327999020369448288769281463607104584470351145096154833585892125381720148317686014127865799896483003347069867182123758462118245854367615834143505945820965407723948225866153631802849924015841708186543465267620517675195193265839214858074885908209802518304012900402604144437569617289077109235115344494863257687991332881167811900818550858024443544427910429993525230996408946077505873561680309390515286595441771979820538408449336644661071632067060630346926588168559776297984293687066675912180)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277847101230150218811079908810919463644888418385609017654,3763492480380958378719895537975,680645824944327377474013741934481136601500,766317930942230799525853629014863010814420731836156346,28272141502371922865642855816112689891587774885128524897266423519694277051,1897366485987887473953325792594510598227990093098449817313985343238658413150259648,231612120033327975565054597286822615449522101040664972241106420492229196302785,3451289531248885172474846203351890821969074193596254728572109657131459,3451289532052403234461649049566334682216362408293902443486404729555401,421298786673733915835447595961142094303758378373205228539272939979,421296577035831364813971407277644896440697749305758218315520985549,6277772272346318876581667880147484389363986224280702994894,231611346835540821607628985022270410107339849462771859987617107613326618577362,28272869486753323600998122036899555090899322868877971791683534424502618581,51426725808363558581991777006344319559037861546322410599795163,1043088755285660562857754865748777824845964473289478312322359497760888662595517200114673207785,231612230528675966873403201010008980341229673708161568699336663201716089833983]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 60277150885179877532448029963387379766406035306117957678877580167120770965873206583688908076242633264021929699243563063987527961074182671857978851211849192230274986504496088768210935060744072112930834706669841512332849740286317024408273268238322175313378991726032948116405012813925950921429067880467599778236773187321976528626483258536192081974774793986310981588783549886778863757460217444261165808043078172799046635603530733791643928334800516569047528385267039110738878100254445713217989607564097671438251869821567389700613288300214246284758258121799219947394816129446894839793914938920555500841951961480661020934707007020573758669899517821585021792448881644218475732290048681964642299125091741677073721239490005657936251470322743851072092179724271138554577088421879340419641289597068466309207988995420498582785212037913187523142311395516757510595346441150726612699224785314147666748219177840459258674484113949173625685111539128610105244050983603893017298549065897346659495393137201998110257082954834468952386413235155654945114578715094217694522806228276182094958835437964129459754198811963361578858462035719945000420053164608755293499029781736658489959025143689056154145294537024338688775398060558203361111989195844626247268019468888466508636296116665298746013878656021842623094133138806493819994568599844299667094749498824299917678218237527716887978943719257208707125915238980682917446887788506240416725883340505589953174085564451589569858877352183575348465351950026890232391505194357783229812451725992277833977672227260852105015054679416731286290684060237965425125615160763018590979623507519815166330989181868580231020303347992862092003165049608261715636090590468605993409964729538275796301044317016411557306145264147588427510075993777149452941288794684503206013089705761811664305243261122611617367491010838892015561777586112030402770493823042042049344461993526274687352254534023626414108100981847709623334839397182737463424646361234525907708074646294437497106341833314775137264050207233045883542549091327706447048342584510040037441519153176253219492459083615971953622885980243948304337380940565613799514811522853534826579617191343587012794411435168537148595229458972754260033689244269102156147737396152633282273974387257146268514989908717971625861851587784077154006795222132057079611221033638461281582912011070022416713042490694569783889458960856903419567652511213596229569094956447702726667205484792082499684386748211392940489547606095533954655944592622501700344906072636651524728762767221699476311527181426006813040103910251630132098444550233728657731154456455890207192792055297415250869609393544457597026395788985287478844993349969474722237766233458832883824822295190153562540947900852926779597401776405118792823727823070534649711834699247975396790312715648717805968355437683478867190164460809599681986351810064346593510793308005898535020796613288409874466793560328198615026)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6277676490278754709719116972880633767584704904617684028047,6277676490278754709715792929206764738536585488909412518544,51427534974989698091178757007721032626194637678542728161839762,421299991705615629206744268745890464137738336226105031033158552211,1531978383887929845483890260059621372621431003232379034855712855109795495227713924577529088671,421298184071967311041076850931377371986505300046381955072753322656,51427804721144384926949842892682292345790219663405703763511969,421295773542292299820332668252042141468216182735307812988456979106,51427633054704313508065695930588352885457951858703026984766118,3451282942601227288456203232355302601133444246488868102448263101598375,3451189148238760115434918922870771748945744479630604020950583165242025,516739857724667060795242315098682578611115281957240688538228804268,6277841114919443711432726946517861584482001943570475829935,51428221709589268111403775187131004077065954600536475784628913,51426725814350965548607858612667133332377304811292356727196339,51427878370725007087225719387773991659749871517866109697444532,421294367275323191885535019341107068553227371559225123327526226613,421294367275311219264122004584401143967077759768728101928134167222,51427878253990852050283033266112696902286333727367588644047543,51427878382697628500240476093698577809361662014887509089503928,3451284598953793373966742534298141768423087370570466060890290940988092,3451289532655103179548608737202060452729492406763508260747400799767230,83084944741235948501695320148053248703,3451250039138970025099449691218816477572098149847483038985084850326214,3451251684643306657967044882994895109161495567355883306268262953044688,28272586359593686332436393594305410871617849665154582892865066741295139542,28272963858091819197958271309132225223188692870479502510697557112986716901,421294366515115606762981055128874454718824476229910242392930700007,6277676490278754709715792928889755366740095405943827122926,6277676490278754709715792928889789216663044615560181435119,51426725808363558581991775673464846252564107344944270202620656,51426725808363558581991775673465212684025547188922202928499441,51426725808363558581991775673465212684025547188922202928761586,51426725808363558581991775673465212726342673368048674950007539,51426725808363558581991775673465212726342083072238316244355828,6277676490278754709715792928889751739814954505478014094069,51426725808363558581991775673465113648822404358500208851274486,6277676490278754709715792929038367409262242041124571499255,28272141502371922865642855816157345833809926918713290896819722579941837560,42186924860732164628916662749160055782976492326674905126222916304212773625,628634167622509071661780219512582575298412702612791170323856149242,63078595913655647069731727917319521900736282460484499678251772,63078595913655647069731727917319670516405287008130379530488573,3451189148238760115434918922789091349567410576357147405733042980014846,380875690648612670933204585735953327801604913924525677189194790250948774808319,231605383187430792115346274846326486257152248878001208311350744915396715891458,47377038113518668597067599157592346246142074792227879995493377884003158787,516739857724667060795242315098681523717844383469756031935066852100,231608917191609609789202176134630807658216369328840388536806559838382360808197,3451189148238760115434918922789092681067442282424704409228509321808646,10080231883669214365556017074370700069940151131465862766793250785918356714922217999812117974371079,421296376094917271255706878776796852087139288091807355574618082056,3451284594132390786848052783198824749449447985917286619271620682238731,273225233319358954294740802695134213836957354340349170891959897283670443608844,33352689536840242981000175245445376080250646140735692234250976157168618253,3451243456116183774274965141257534390696880380223683422994511215119121,421295974262326491892721106350673969198289374194714877817057495982,51427535061792299595584555353228444599534171132471922704960432,28272721200470862977155788094722868317291452216063366649749448041106820043,28272963854800408986394777398461385267115580550486754301657817589250182092,421295772978232172403414894135930693018121746252047859624315374542,231609800790431023682112749152929789052378440000391359983141159621820253916144,1043077812535125144980969080645717891290756923266212926703406718815658624412159725063558843391]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 358123833758191201132104894225586840971954685455447237812944673825283687828119751744473051061045899562523762484003300723239380322809377517382144005002706098945319287247126925305834016238121412302712402446575976294401993992410489520196697888407557845334825040504806110304189998858771891671530740306133096376756086385326652644173913290592398365178363998939341023139276684584190685334089427197497697503424747542307203108312520121382900294693353236513423541958555981828077992714922734091893661948312379121175934883075093944073714677797229935520622381290548890719883286471836192461758175496870784513874583317815651009612610516904558615539339785889995328158664122338213921501586769984993108195071930908970006408912371083414114819528265695072312897091674550358457757272531452975226560004879075999686897555926843060768349118306922651662811098568976638087925319891670289369240138640584879071100194615054989351377214888104875680637045766127311749592596227379770243681691410214651201803374442039212792571539670766845312456525034285862543622666511689794375049138314879209750229046440579936485405458690627082593312475843134393603500417252615881099456339456943689912400162709749850412915419452344286473996116288347679934486639334173537083546388805323936982092207663385674156389397488669511603877473469185057866196571393969563113129930798388128203917402505065340202174248358738279744127976338344630232094423194545078669840528816883577217096038720326693799383418596049281782340411232598737504647979900352360581276849617910697481475861641535658288912531601446188582268399205043158962076813615796318689772912639226218458244776612448848963351270259701850801537767248010168087566172827398995327401486549594194125795446613578646346890126562116294190358432848137409532539990367737667646781699034080830601344702018114667565546267248091221072553106465541238164468844746594462072047002567773954967927785626485584847465290358538457123389056958856225309589387026557192456374669307228838231054985695473085437423189298178062835787001454024997962557516797746072986360204962141905450924331155750819486585114452654924695697558788408353599800957551729529651465668235645178576170775341056847428877532960047126524921700128232805007551043566921466356758982114024128664866763591355549836159911726951019238292291187824877832116200133743330406762328547604671013364441734464445536948082718776857127266223172031313470763738271038299338435059911721087047921602046313109426445988316188868206962493243408846904202223407099533303144230547855641399429225788470961162416962071195692915684505362973447888439673570864188303171707213022442199617084370174573747282206286817780390698703305288018769887839893598155175872985293774626947129324917322525922506218341537988480758514258370998382703180310567893636147439861547404460782434766440734975327061862213009582260636965712225629202807686632590905483354574740436994956331459107775336103453065007402494508309400493195275507562968035108900182130617471554007724489789447664600423397172709334531923876638495888490178078250323614227538146446097232442768164176705062718967184073931881323407400428942336906860618215755722851744)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6277772272346318876581667880147484389363986224280702995500,6277856080696209979878609352250546181368483991061366492205,6277676490278754709719116972880596283210433288855566601262,6277784244967731891338373804733634001744779056038800706607,6277736354482079832311550106389035552221607729006409862192,6277676490278754709715792929285955416676578210740569918513,6277676490278754709715792929206727254162313873147025706034,766317930942230799525853629024541353347109480025214057,3050387024349236269293706071146,766317930942230799525853629031794908264797255073451478,421299991705615629206744268745890464108022939579977445918880746967,421295371660583841110453856440528744864485826804164632823528345048,34677824899599311639050051679813360169505974731266931798019981466226052575,3451278013921427330457962024513241056322839376986879904857416913047011,127330109414414334086842529810843438399559633567197623461997241977727662293533929579662821,3451289532051594067835509540379353351043716373132909641096505188601322,1450538723750618819853179900760676939614169277552292156813970234237123545142666965657168989681,28272572866455713623211480258568316270356877910904533880989896455679823354,1283459993500060812379017061581250577543959129635536338927113820068871060967537758672089828863]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 21139802647963202305120074892025757319119902176767220542476171383793327612177713505664292980982036906026387474141870581736790305191318354578311801034608958932505697418398667788293048054497379666237475264570597377602003796639837906828059696209913528419143392564401939404283495290250726751423563946758743041652271797298810398837745081675591153415701351114894034538142287726156186261566418249096491774659307594718492339473502921069179727100481034360445965812550417031965322764172077890094265042761404534524051840624236294366562737609977969223051049398026517600529406080162422069242188542396809969145529655646929310285984886570512606565867512718860860252630171328866099789115093431692519515557186445034818250042528558564705142908581985869442180674006755771197991303508149468355342221218237548894541179205955683235435524242761642707313031634287625786092180633796511321166405475798932604226740641414524945945160109973170805857575180559599786615672649322951457811229810473081684042739774343607005231854335693655488909493444867004233555089354885620023980375002103233878540047852687951705429254378851747580594329734455370469664302420105224920036198545461950222772504990756475365462883784410779341240749298884443649670098052064871754413441312348927019275967049760293459774159564184923618241821954704474185920522832738173499431274181990495493635126055773618672282168934919072006041540844580655007363261064203158018766426481239925519317953098062843842787611787795307402171334582747662144696915433155530806838562304881913394340680205243429457436436379611388270357761255285760849257705643324216149562460768731029861346463507772188682519612093930982965499759405407098684936365309041755462290351764769124305346023956018120713005722395214725635016624674314682783524240168489594888571590936238527384258198314192815446443076492729961751849951438410970528969858395700332856161536774549167024697136184987963351080928947720857779391291625030722758626411876621343523782944708318530467929487835623534347147333800268929475653441373077297075513535876542913610901461394235206156893366305386860515892366222315763603691022828613859378867636372084155887923216474949129961480552202682173389850317462176057233739078273034728234883687177059401222433103533172501048055540326442518692973874059624080000316148127364410925142315059134909562915564245901941976408421759568349939976458548930716566178558759424011148649089680825048534648023640407203382650170930446200046625799788569528534185664568776675605696312973516378078421847644349232695298925648955168015241282117209350267148003330710302546731428795271638897895533540554305514398247462346479618026828159463694639387900511553415909159910954818792092455966537752479070090591275427851692401611830509131574860396681553341391362681834457349522407015547465864749019446103000718882607317855775122722474769257017863566654834588376791194776927121725266592480)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93544669304471533145245804323103304800614036721339]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 188 s31 19968 (Replay.Compact.unpack 188 19968 3513939319685215547876026309395963134513795531691024041322981204067927653349059704840176941672837807414601431908870685185666927632041943840613601395310392548329452077968574791305561094076200183912542539660353281294197754324172602818596014481899149008156239819749758810505115865456887222860768981461069566714604541220548149034196045444228240710733058958049548725629079884161147810953308955613074113034592069645024360953510810183294407114081866130468864165434353213066411369279892576025249818515406069319212071328168625176937238415090172142330351175509931752703447940707407736188535895041747987988599860157263820193277262640779305045699967994778368383925571541848914620794633357978043607976052962045270064206680511848663262164930168211049185244045048151507688169877822768889354302480786124510164551520320171763646762830367011768068459276793347040884622125136405471644939241641121370119885203588187188239964121844776701321637598006903867274569852246000331399322165565744798910212090925502055017634717226578862958885)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064888411793728475710930062964508449091496163707715584 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20155
  rw [show get s32 20155 = 115792089237316195430743064888411793728475710930062964508449091496163707715584 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064888411793728475710930062964508449091496163707715584 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=60 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064888411793728475710930062964508449091496163707715584 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064888411793728475710930062964508449091496163707715584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064888411793728475710930062964508449091496163707715584 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=60 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
