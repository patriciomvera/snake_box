import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119309428007063)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17044376608787) (leaf 50029859676187)) (.fork (leaf 50029725442067) (leaf 50031738707987))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 51129237069837) (leaf 51129237020685))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 88521357582479) (leaf 87421577519247)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470673)) (.fork (leaf 35736342749213) (leaf 53328528793629))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 18143888220177)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624773784)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (.fork (leaf 55528357404707) (leaf 24741763391493)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 125906229436579) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 30239321546787) (leaf 56627600613411))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 58827026571307))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243)))))) (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 130304812884139)) (.fork (leaf 103915460010125) (leaf 8707655931444491223180))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61026049810447) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 62125695688745))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 62125695639569)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (.fork (leaf 8855301943827497320616) (leaf 133602945179827)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 134702859493557) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 9150449853405299277976) (leaf 1531963))) (.fork (.fork (leaf 105016045559963) (leaf 138001528627387)) (.fork (leaf 103916399583387) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))))) (.fork (.fork (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 6912811079)))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641)))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 59929625469003)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 63227757764691) (leaf 63228026200147)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227623530515) (leaf 63228026183699)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510599237829)) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603545) (leaf 53332287332425)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 103972048137830297584173128))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 68725718605853)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 9298167940976811344028)))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212065))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 133606435217571)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 125909316706469)))) (.fork (.fork (.fork (leaf 130307766132933) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 62129454243881)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 1925227)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 131407411994799)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507057856721) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 16577896691)))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 136905775456473)))))) (.fork (.fork (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 136905641238745) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 67627683373115)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 139104127525053))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889525345)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3211535) (leaf 3457297))))) (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3162395))) (.fork (.fork (leaf 3244315) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3162411) (.fork (leaf 3244331) (leaf 3391789)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3359031)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (leaf 3162439))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3178833)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3293521)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3539287) (leaf 3211609)) (.fork (leaf 3277145) (.fork (leaf 3359067) (leaf 3539291)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457387) (leaf 3539307)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 131951596797976)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 95668115193886))) (.fork (.fork (leaf 98966650126366) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926)))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 98967723868206) (leaf 11677589550))))) (.fork (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [44, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 1 2 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 0 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 0 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 39 4 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 42 5 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,81369497767950,310099059052559,362875617185808,327692318838801,362878838411282,433247582588947,433251877556244,59379265671191,59379802542104,332092513292313,340888606314522,464033908625435,340889143185436,464034445496349,393666775060510,464035519238175,85771840229408,94567933251617,94568470122530,367281180872739,376077273894948,376077810765861,499223113076774,499224186818599,27651248168,19596021801,23354118186,27649085483,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,178140481753140,195732667797557,230917039886390,195734815412279,230919187501112,178140479787065,195732665831482,459649822396475,477242008440892,512426380529725,477244156055614,512428528144447,459649820430400,512430675628097,477242006474818,512426378563651,398961164933269543421546565,58794086470,63089053767,55033827400,63089512521,63086891082,34536232497912903700556,178141555494989,204530908565582,178141553659983,239718501879888,204529832726609,459650896138322,486040249208915,521224621297748,521223547293781,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,208931102888042,477245766996075,490440443531372,543217001664621,477245765029998,490439906529391,472846644777072,490439904563313,543216462696562,490441517404275,486042931925108,490440980271221,490440978436214,481642737930359,34536448719079703908472,244119770468473,230925091967098,244119231500411,512434434576508,525629111111805,543221297156222,512434432610431,525628574109824,508035312357505,543222907768962,525628572143747,543220758188164,244120305373317,525630184984710,521231599505543,525629647851656,525629646016649,516831405510794,31947657355,33021399180,31410196621,31409672334,33021464719,31947067536,31946543249,33020809362,33020285075,26577834132,26576785557,66311590038,67385331863,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,66309427358,67384742047,67384217760,67383169185,60941766818,60940718243,56645750948,302267762492004626020765861,274909317206182,274909316681895,257312835670184,556419732115625,547622564827306,547622564303019,547622563254444,556418657849517,556418657325230,538822176313519,538822175264944,538817880297649,279307900653746,279307900129459,560817778692277,547623101763766,547623101239479,547623100190904,560817241297081,560817240772794,560817239724219,543220758712508,543216463745213,279309511921854,274910928015551,274910927491264,279308974526657,279308974002370,270504289996995,560818852565188,556420268658885,556420268134598,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,25962752060549764190503218990452942,2416744297419774144179768430799,295012731564574974149791953,25962752021863695240977312612389074,311907879299243541086212308,23909610725211147210965,2416152791,4026765529,6174249178,10469216475,36780085469,38390698207,40538181857,44833149155,3490025701,4026896615,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,402469848453364,411265941475573,398071264547062,398071264022775,411266478346488,402469311058169,402469310533882,411265404080379,411265403556092,391704363136410020340699389,391706724319651455163306238,31289353326164871090431,33650536567599693697280,394124871286943072905269505,33945864629959086248194,191337842970883,200133935993092,186939257491717,200133397025030,472847183614215,481643276636424,468448598135049,481643813507338,472846644646155,481642737668364,226526510551309,235322603573518,222127925072143,508035851194640,516831944216849,503637265715474,508035312226579,516831405248788,93181881081063554290827707446968378520659747344667,305892768649057683332469021,257527913381994995692802335,2079965361398734984301899256097,276870726549865660946780451,110876397861,20203726429766389912307142815322411,295012141304800008190693676,114094936365,4209126706414113260082641113390,29856974723800339790458176694391087,461828554846805744978694449,473913975381508598435877170,2476177510334555939557612818739,494455678061052546466844981,2535607095586705494856107430198,23041778044314926414897535674814776,295012731600610359648588090,2060145022143449308805405741371,2476152119350389026210031046973,2476177510334592010144664064318,116241895743,116243075392,301056917940763964056211778,2060145021258005580073207730499,291385511383846930658562373,36750364204313750999367,20771653705709708026163038458679624,228513546299462681098326346,461828554846805749273661772,295010370147117758516138318,31288614639056880046416,3268312835528038054057002471762,291386101679666085457367380,297423793991242605182685527,308311653576219430940381529,28042366043830084112731,229723062631056051436032348,102284431711,3773395991840173693419877044576,696981374102783336584288512231770890441057,15416443854579744614076152982016354,110337495395,478750269027835068952154468,102285480294,696981373615926277934134157719443315626343,295004909280271238586569065,301050571450086497807700330,308304126367774272855937387,2525627403204806843238224007532,2198811231504886504404969623917,113022505326,2535609513438380717716632736111,37783417958417406103921,309521760131528172886528370,170161387127468202615645079795671437691,470287788290532664729211261,105505984894,20771653705709708188292620749050241,67797605706495997883648211980384342405,309522645683378482124132742,3070244840157428127491185906055,2416744297419774144189433155977,309522645683402684265075082,20771653687573164220604610439745932,27009186215327559356813,170161387157184808187556202357419348373,102823268758,309522645521242297663721883,111948763548,301056475002715806500065695,309522645683343297752043936,309522645665370692764242339,20771653702081897369456455469699498,102286004652,37192671763905632932270,111950074287,309522645737421677652578738,37634727005355653271987,114095002036,295012731672674566863458741,308303240906033340366393783,2357267556681259363553881133496,1881880445346907620353327534521,165507466301828424719526007485348647357,302259054529800367040696766,2535609513438380752900200042944,297430878405763610013012417,309522645665335495506235845,2535609513438380695724521132487,24339961183164980636176186984206795,2436495720376259463441191571916,36749283289814641971664,309522645611292299977789906,37634654943360616010197,114094805462,2535609513438380711117683921367,309521760131528172617109977,295011697718145550341771738,696981374102783336584288512231770889916892,37192671561568915329502,302266581756288516842918367,37192960000856571285986,37488324078818037895655,309522645611314291016176104,304685908918637764114682346,36602664210315653419500,29856974740725743986936144111047150,30830530399284500837764638853992943,2357267558304590876233798455792,37783526084399740719601,308312391481982579375968754,86177976819,301058836456188620449812981,3773395991840173693417729036794,70456386216624323759461067773664432638,3729391757939380735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1420890518589778121592937349257018362670537329950351310621306455506819595021635153903399068524588046935955128048522765865197300663470088572103052591483116466061555113516776486326971906834345023662337689660185005830390127161985399731426226999619133127898760397025356185406275098583698092796034609072419240706749363942796582421381729058337810382754648336676615174124291198959846543143232024471779964808567112725836972248470083081028703155664038014775468107806610381906136904371190075050804428852664059020718026710977059787172525915107353434716013102808313169859979358140444188560493190936011481881587715274012038979420700197948287614129561184939712871245388338761892554494696890569725300356727902678847607850135857137533953820089881180749216034039160140871413356080837765082750033886906327776815645285272789689893759556445663179808732082943419642245980672699394956997018450636070041700174900838518039382675747539145037625110404215311027405922465196671563191922154840385576881013361928934099303181543103377302120654784285103228746389774805604089039884626738601623609109128639465211702365051983791856642709602039248725122327724400095779464640286382742242849202107362409061066055122060936566919003218341620560608632249047431603531798649249653822849153444967286879551798660254294720394340671064598923893272901586257506663194817892349167645485804363779390334824241511488447292809932657470903155207018823308216060958881601004281708548824231397143714070796729707462996539948770019868635547779106009331256003210373954091883898738767262591694563123642995398063826047958541691953569738135915920419127641146991465849902444369130436323277705971863809127057132611928785522209983752023653463826384644211214192075041310488477034319000018400189424500352776538254782579613548034642569226355465446377388124080974274838637951764676851674728538652573584268271118630166354083593629084344673500651992936975553426189469829724539596727659697522184953550024833331127985284144080842649138920796952591505939599728507016556479025807108550202931996765324852779702323807212594432768324929325675464692671062459429449694097488380661956392839752165212825969193705976483231742124318564961360370037474104972900579809685273082056200909971878335148390107458628702548681946858170511196575231881043478282998191786619969240296771361208893059229762184721012263799940408899977112752499699655381255258550718277589439346703531718299249850490607491737949311372013340243314467641329691465420704571698436005955039521955219824328194251458725847011527251502951110796098007325620817602128862929583959061536178653349058170067411252962399193802318711215702334223950382080416730840598488312482048779778663134407095063454600650959576688641331287398665461899728168222847587438521399668161509821184351165074299536232792222351597392368909532644129304627774922721595076482338705906739732251272090018144825578341142403805137208753309234114181857939634491487328995585940330334021159612357754499000496421942253639822501856315330328506571089910409817265293846269271133733447731704330288241999537366746020667718993142056504712912705694404230218075453449026545342701584287869152329224025117076116290297719049345430291439623612672235522779594045460782634447073779932645116247258947544159537362548982217069468174018911540051838282488221301976159245309101167118588534488719586990617605176646599080598481879710671020966410400441186689668369774602350156045414475836923244208631166733273449116868120316577689383597900869367165995433577784358650431968359943646415507510316363529670026085223227150436325261439457300030206744835259282877040215094070578363881850387263258584283448495511495846793194495726719735300454664338029466103058906250289628028792772015529324803370537733497757550250676089335760049365843823945414092124583853900459332035194224273128942996061407852327134756288492832005910882151298201624212474502941049633501146147702614680944369011570161810737918391661957677133117494491073315764634589375417324987961611083094049038526994668983106950563388803974360461703784339145100462705339815017973298871820476742848117833167226397128023944356446878817635311058423464595929581655701232941050113157612020259236538831082015240894819177447245681178855111808542647203386717435581263442107276625503236935772176015861508733508230387823004798733862673461016928231806864880780533895262112774916059168770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [23041728506159402222755218484400641,309521760131547963826409986,111946928643,2535602259293131199580342620677,115170382342,297423351269384840449135113,461828554846790351815905803,342131024789609270453867022,479948568225676996370371090,297423793991242607867564567,479958604479581744309408282,70457359891139638563532955323616924190,110873776671,115168023073,22716853402797709424417319644860972,114097164845,29856974740725743986936139279012399,2535602259293131190784249074224,28558900523671824005096054492926515,3763492480676610742045980365364,2436495720376259463445486866999,3367345621852282965716307153464,102821302842,3763492480381408725488492253755,25962752021863695313034906650448444,25962752096817538850997489246409278,111947452991,113021063746,3763492480381408776077034000973,36749337333016075899584,257527470516024240295744221,3179141250915274771736566305503,2476177510334501825987165655776,114094019297,309522350517430315079471842,113020539619,110873252580,2416716485041508486718147039974,1822468994867658184605565194983,11419108682474139853204658096576898819628634857,24015403004543193405155310282773226,36749283289818937463533,3080149569840360739476367479534,3451278015931227928228014525119135557260299453975300235561173519340274,51428221658716224063413813975782045537323657278803339876668149,34831632655246777520887,696981373615926283982748220930853237166841,111949288186,285340734711801393967174396,696981374102783355927101626065837685215998,32470161148251430589186,2228553225847625515833628431108,99063206661,696973397761173752458366480077895551161095,29856974723800339718409370964759304,37192743583977506771724,26043881735241000870702729293337363,85080896283817780883480220993607144212,696971400267890731298734947268478200386326,696981374102783361978372380764608531010328,299849023175008303359234841,3763492480381300689685440238362,85080896283817780883372101615322370847,23909826915584906826530,297423793991242611088888611,302267467254038449236808485,295011108088938300936131366,33649779844097590301480,35420667275173707649834,36601258895891119215404,20284846164662158320711406885868335,23909718829193849738033,696982703574168056086794574960264980992821,33059484033738884518711,3773371812585659403318149387064,32321614270791040504634,3763491271455481050852513190716,24339961183164980600127593654915901,696970071039894946381681397786508253991742,3773396000990839745448228361023,2436488466673677744489534001984,37191554706249824998210,3763492480676610709047746138947,301058836672403184003355460,32026394321216353145670,165508845783011474051887919428822176583,25962752021863695313034906650317640,37486702611429177889610,470287197922664710911759180,459410703171527897864082254,25962752021863695313052498836493137,680637185043761743939122031412482794525522,304684728561435151883965267,231612230542183924230800944108885298791310471214642844258861998314888708920153,5709671416650001142840272022768066078206071642,25962752094399687247816819125556060,51428123567027524661428130206628395214574767199753394111550301,28558900523671824005096054224491358,51428246148714055180518811793043739056515076049237016839099232,51428246196610387731380196731892721614335964524456134449206113,51428246196610387552751008581394997379761116422823993416782690,51428246193615405322450655776266096236317273444794073653089123,51427902914614251363346383506532014567060142847230704526201700,15543241090885557458686645149376894127571298226469133438320344398907213866155096576869,6277847121326288364841575911604482280789925174334981051238,6277790239317188036767273694639871754875729410526425289575,51427902869707785519728868418614328755780783645690809159684968,51427510547859457323566446981341805764663096076428448946361193,51427927416582145507375472199569478471592943601314454548943722,51428123576011376341149342067988953711168446799922094050022251,51428246148714055359060887657609861500768328780041812297290604,421299188604413390376393056311081334783513499044699454039078638445,421299188236560573906505265315894649997414145392739146008877765486,3451282952444850801097518277626360900410042052066359981763802973508463,3451282950033953261299398797184562132931487504906968655554716833321840,421299188604413393664281113020215643568982382216994835904792007537,51428123599955156550493372956029044371281610720083646448833394,51427927416576663761187329691761781038217276568779686287414133,391706724409732243803738998,51428123567027525731874791432729656761390018532800353696387960,3763492480381408751883483222906,3644650234838908650420291539836,30108185147923100734333,32173968282603196322686,33945143970446965805951,34535439789602838221696,29517817271173190390657,31583672463447323906946,29517817253581004346243,36750039967126250623876,285340291935891636538872710,406215605132538870822867847,340930363831959589640278920,442485446296811935570006921,360275538129070279925765002,442483380261475680100225931,355439244482743809409618828,421299188677964195775279105160511947360508180575568365231025329038,272040779628476411782599567,253902021312832249476518800,406213243949297436000261009,308303240906033340366492562,279289906697023172663088019,297423793973223807016080277,3763491271455481050856539722646,2476177509596668168808595821463,680645825512462633388560897749691210175384,493257378863210619048629145,4278463442890525758129441543066,4278468278593876283036271448987,4278468280955347790035913347996,4090301392622498481251604566942,4209143638755366494641562391456,113023030177,4169464264581917168233097630627,104430670756,104431195045,475112864947218479671546791,475123491568991181428036521,106578547626,106579530667,484794307758040261008233389,108727407534,6277802213400281094816470782622812411728634524656850604975,6277802213400281094816470782543584249214370187063306654640,6277802213400281094816470782404934964814407596274604741553,6277802213400281094816470782702040574242898862250394555314,6277802213400281094816470782484163127328671933868148691891,6277802213400281094816470782503970167957238018266534679476,6277802213400281094816470782781268736757163199843938505653,6277802213400281094816470782276122707890061749825812272054,6277802213400281094816470782870400419585710579636675449785,51427755732175102728736528651002690361637153980901553100035002,30255578934535570723771,34682797512225863111612,4863988756925354943,766316834726783481018511732944554263414800635743081410,309522645737428285192541127,37783417951811477476297,32470161148247404024779,421299389398127102664160576533504744971087149568467198626432455631,2416677798529620899475105158097,295012731564541987458782162,19797969280834683930549271726265299,51426652242590189785139665434879445713469131292217792042800087,166173459780896683451945461498086233049,291385954105665107338073050,6277790239317188036767273694966687925247069803099794084830,295012731618624756815860703,35569448322215824233441,285340734711818994744169442,51427216206937001041797664136017150357501752569563629514298340,2476148492572930182314990343141,3819512132756706279,2416735833167861145145346495464,231611788749521431574341218037205505766098486107704862700631292816977583576044,2416739461273719756116578145261,34240472021809630516207,51427927428554767098796190493739336955579594487746522585666545,6277802208284356330910658505642746812539308754142640378866,20447046011897116604632826269275124,308312981777792936201655285,459424427603199320989242358,28272586395794384858994854929499057531719299875971223645615937770270659576,183777976401605026627982329,3451274724922064239965733927813783937089941047844588889158597347283965,51427927428554767098796190493739178499254565959071335497765887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 44008853421889274915826786492327098692763871805610137592934637173500797001948479595815082879296998867004544581783947036041760013986298506654172100197048653293342588266160505493886256652247022463880164662799930795772994822697910334114526838137719544240876671312370537834940738135255470658029338056154314222188681959496468821248507076916585723384255042078705639037916886325159788969334632948981574052006481108514538685080235624597321670275341119117407644562212158509310586981880233586795843441203737675838969346734644739510738292897871963411757475052622563250629313312619340789410649054105138386917343153820619356553508192043390638462120901801879730981776340211541683505951691386671087171146557653477061600483750440985141519741665068414113777151721794384466217836528255703352239256529498542105807783710524441796358862188519175017488210107853224645183483400299072546450945686783700644015123392429263851794131266514364565642935130525342281066930987529130715293310688395383046486578328549596994311754358505130266881444665295043854620996034386233655758942096142854417459513249741905026974777320345438374233741803968602872481151266232126981565205770064287970358610653093390935972704086550006152949699409387922276799267101594037782313465121400188962051084239002071150533644127732809030211742743269773428493133699430969202477852894383819048082404215781781219716799966417108735526277204831029902249416280563942708127634543816070194466521703944107482008802517696626055388668869159821832258586331878256075746784388821167407330217316705347850877628999126982281069291141756497040028617529879122925870833873006047597671393705381214063918473006141935923643152339089238221178057127241724475549253798010875862450521114124926185564301089884684210470249006198599271512449549798676157486419378056885520965681303499169146819439691745715230622245627717222068583530115175422171499789077705406328043528625382195605099215481278921358936303832215813104603316594998613426134902886488523638104754184390240799204237829997685248374559121481237680408898978174120724613979646265075637389934007019433811080787362420931298195320170923070143926675951744915579678762049960693442749699156289234360210312935482511265906914329855854221979883416183166383529516678724294196070000692401692978073454093744065698871840543229367173356749920536716349666542332672640922110510512068065558472111839189815693089750017279537133611343414273683008039774338274565669927995058784833328044252296683119969611813340417909818746949650373570521665282741032096725480996964622007787675007901759303769797322450709810463553864185367871029556453409198324693082840935109914515609335466900845141926968163239733305132759452123597955818466038058835870991168318015654081596014383081147324381086577823325677996410550792961091966524650579291020786395518172903506909468651025969255792219437280702693957468943097154373593519148641562882467595779355448116128469556852878274902357449032205274334415787696387628514236044119141818755795220611130510533960460272207352006118383617317599725207938078959890511115318619129045088798310441979784390628171461375110417588961396891779214390661683457145204600561557934063559805305219705074412193504552733589597957333660007838428444613932411944975199841674697731951942602377327530001726007162146814265086650353272449641787389187910688310603173128787813549821441069491109806998946922058835384228476504117469714704911617385091427223627142620282971040821435179042798153824721072084271157284761783948370887500431266428619702751457214509029015048416522780441735111360607756031302545682145545155129286477628302387930931631313475370059492021392058841955019944321430937060861563832916816344765075807075682521145321589419508660820885351454962511258927964448549520120)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [167502525477800362327216208234809529346,302267467019816075650634758,2416735833167915194939288753159,27156778182317086839817,1881891329073773311748234581003,80271873036,3451258262443250010837995054239671789884248579704077140181385049183245,6277865081720087930269125961662620296623851870782856533007,308312391481982578569745424,1897368297227240900718584612961038973459222491104352999911606351061272646753621010,2436525944407211570107343934483,34978161647371867460628,295012731564508993519981589,696981374102476294813105850433238800831514,51428123567030448913555414826811049263341197280026557609317404,411048357058066173695497247,290175256011325970941252641,231611678321573300906772512327449681623803826746461064998012739311121569059877,166173297343346817027320409715485774886,696981374102783355927101626065837685740583,299834856075418936533095469,3763492480676610673863373526062,28883389355890008650011861386040368,31583672470044662273075,24339961177118137820708011818652725,2416730997464582686614689027126,244588337076039802588686110220977738808,2436545287220307378776486646841,279289906678997778231399483,51427510547860553449794445158530458528287633288693190895768636,392916535835196397548016701,163513705180270131314024230653755331649,3921925832277013384419533460547,32173968282603196486724,34535493832798366831685,36306615475246240863303,27585225980556892053241344731944008,37783526057994817868873,357857391305911442713318475,51427731245174811514398703117417719649029982873150647394276430,421295371660634732424833397874350122417813848240916431772610106448,295011108088942715088802897,51427510547859456208518295358584876802207241625268317024326738,295012731672674566862410836,32911838036754411623509,2228535091959916952035344520278,2337507670653596706381431477336,265995560126495510560412763,2297893588806168727225953850460,1388516896887678726222996641882120607732832,2931643918988356115240302416993,421298786673733907066214731851313600647204043198898729363016946787,51426652242590189249905453098220644488052902242804792071984231,36455018197933184128105,256315592694814884812985450,766338027080376830021856422577685320939517319882642540,25962752096817538851017280992875630,2436495720228595419067758449775,297428959638095568348845170,2357267556533577324573147829363,309522645611320887280112756,34978918342278345528438,3451261558474046041559789885884783610637434650581447712628660356682873,27156489905753658496124,28272842546560144109459761782373604762713542274664821408905595320716399741,3451284597949432654198258942464044834268296521735201140639915492414593,168822178809387606603971444087015478403,28272734691964135431825053281647600643974295495443203589189986387768546436,295009779833293012843762821,33208084954392925541511,3763492480381156550297638573192,28272653800597365491253590575324570919195906733181920926547195701597475979,22067737067318784428360186361943180,34535439789602837730445,285340734711810198651147406,259947093583189105867265168,2436561009897618968197820126354,276876482852898333780481171,275668145689535280325760148,290175255524937218701300885,304684728399065841694839959,421299188310165257198366735854742524498690030420802454121410892954,301058541308287839143498908,28883300220580402643788181124977821,309522350427382521721099422,1361292982525234388692270779564035243087009,307098446706524521676903588,34093618750726335108265,6277667510081810309173414040191274830553924627194205607082,3892234614885201898028365321388,421299188604440318908856440929662927469998229047091429778838688943,4143813095423579312,273244834714925284021343409,421299188604392428423204381902840527199614415592010476805352756406,51427510547859457189761975790158066915448786440538279910479031,85080734004727866412416634278225384633,696981372966780223431342817348940668376251,3423140386208715967,309521759915285021760066753,3451282953649882691791086429474906563159259851819487249663421970289866,51427657673417324664946743386726408833568208981783501056414923,51428123599958080668816186382756329695224744076984548766684365,309521759573011450078991566,222466703393909317098968272,421299188334649267987981907864535836469136315462890847547918554321,23204334450932379557535878146888915,28272990841080371774469182925993244256371660856012647184287981432562685143,276870726549892051369923801,35273309543754053522650,3763492480676610709049088316635,3763492480381408725489834431708,309521760167585557207356637,299849025120596328805864670,290175846811524091260212448,33059303711606328693986,28272882986472109188831141920146028477576934558219050296444338640285242597,3451269787403884335240650467173206293154302393972446030241351393514730,577178715886279451109385750502753301632236,3763491271455481086042254513391,37634781048553328579824,4199247365354344507983027770610,51426652242590189249883669045211723394269818200797387644900596,3763492480381156539303864472821,308303093296051953671116022,2387032521352242679496432882936,74445774203701278374186715142471095546,2416735833167915194939288622331,2535609513438380717724418381052,8544950485253225759230062020962398035816832804238481684898013930993272618132921952679010214253827,2535607094700991517154474824964,28272990839433863224068500608872681917095150424506288749132907244935877896,309521760131583148199023883,2476167837747515529981718926605,28272909954657347928665724118513114189296397543264007966439393212408698126,24015403015424706445376282373133583,2535609513438380717715827430672,20771713134087214659384079620969748,231612340970130409393518026613221495809705180750305362007144599501111869478172,11151712112846314364934975364545932863846323487,37635789863667294770468,262368634679266714182948133,51428221703620860933774507799304149528167390975504979359339854,309521760131563356989199696,36306507388855183971666,51428123614927877768827532968840960325344210077378657811076437,25962742118343085810029934066701655,3451282953047575182306609652850053471155077406563470854328552522683739,23041728506159402168703226862933341,309521760131563365848552798,166173459731331928607828339608989144417,2436557382677474330519436203365,1938474340153056681988588876679491552417127,549962108707949380422198944963818795701615,2535592584787088910602568504690,421299188530874559791440076265397653057207899782881332307166139766,3451282952444752754310900125214001438977853934893494317831459517142393,24339961183164980600127596876305786,297423794045288006176937339,28272909946427615234327187887883424374061413525167007198238595186951099814,90473403815,579285906007988436431581652728403278976458865303760303301979674032,1361275700532760972760074446187065226433973,35049261689694890346560749510759863,25962742157029449907454421653951929,88391087549978315664729583319868774333255769018464209820152952564629999473888624347325766760334470192405154304299502322273779153470096951338962080536060,64481527956931334560845644374291665853296894157836212635473407]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2180404605802462486172441015634840865142538088412791087719768937803974875400872069576352509705734032515996879848558890669950902154436088612066627487572023747090806655758541618464833344429562242034019396193600734376113469727963105080891207088371189402777021022973439638384192254295350645665367839397745623675762674876926244231537803014514352434309381841214923912918679169182585420307335763682011815633675012867631030584489467944161853284682193289958209440645705463584037229924559724033644434738757234391185185803470874234608817535842245723647141614113066011354152863735489624456715369236566449188994388389781158272746184767806683735229636548492519648153723284248715225385944001187105818430981556160690296354465995547913859072251448992415831466377610748164563639570639116294020633515922199577770963293157748559718521213036394418351968781640778848745670322174558657861814455859109864310698185185348372455063301913447807778006565105741797374913230725089899354250810181145346219964426953541336533549019405621003965274421866953238336859837992389774679705849597335431623218611393449016221824803311432408258694455087981361493722404683819216642948461607898798641944981845061454726447054852296198514254395425666412115905002293997805817355427675628637387763277657034042693149480370799237504182313390887066134083037655749713440096562448798125424079984702978001327050506343446934000177526487804239574058122242886826720398308009284450904613217231378871451834765205609625001418111401330752849399531618586955150819347083412437635760775728285792089447015824932307495166374821625996205868205771224272488593750145000096050382936939993766502939166616323242991092052363514024697821866720918553512799183047738706667803750700247979489773645580772922002372787103965837525823621056942528451656476433493374059492233672391093726427817187240366281209255840543341435836493210999190190670854809442888101336651714309007750132174804036041582372051414784564780925497354013025021456923762011968876587918108428890894530744459955012105875635142699346525434167786778777359627521942006848105653104059179585074281757984465042249033084152818648660397835107493567549501005689806203035594604415071528153523216712853900698492126850792993966245204165801358419192645281098994662938981235013296823010474562690356019950165994737751367618140798301279518339033767825821019868468788193670700508728907964220481197687323911561696630788385324985152845436369416346571425262572332609862728264714136682221523185027276210323860267107505459470946655731411835945172376837181710624740983521483827883314399259581848585081653857924637699139509081933109362240990399468662880596216231846925575543405216604681390529851779459262134899986400095428278336059615103221614518725987445892026287519326183203979729279410740505143471602954648559844995717735153936907107255666703977192653122359673606982037012780056526525140414070499647077172445482231261359093104527587757193553147764541550178766302917043943364133553873403818494606175993729079447598053210920984758897123034350156332332528289858872452847526181053869375231241240845518245873487811758179128915585807131432678362476080334686934881707104242396625054317038164549044880275388897300325425331694447031605204987243975352248496519341936563588847270624121613987912853959401215725665074441154874443894007991247314717144109941793692848267270762249335680399055026133776020286864664742124120622155097072472048506848985091694395544383654478543618513577518430179973517170563767368110433287551522896339379861711718090005616322307771773619862)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2476149696628070683185024571058,51428221658717685921863068055190813726960942577479831677474484,2476169039441184532649277724462,6277859094680280875704895971594737553778401685907461543852,51428123608921469006293694186735617822171380566072199304091573,302264220284781517201020854,391706724553847431879595959,421295371758705467574056719270563704976972212840007079373780719544,238184952586128548187150265,2228552017806835285576793921468,25962742176372263129407868882032574,388084079850313365321619392,31584627239762734585793,93547479530524013749957136226006889073456916043717,2476164203737996141722784831430,8600751901146032489903186796156872,2535607094700991528149591103433,231612340970130409393297305335449203199580706742782249483466930324486692444107,2228552017807249618943145875404,2476144861367676229619079419853,2003805897119490486601946643012169627080656,272040631477986096472168404,212694653870081251430629978591428777941,2476106174708268757174098663382,25680714304861597833176,29856974740725743896811370441906138,29856974740725743968868964479965148,302267762492004611255801821,615300976753017211059428764651775691266015,256318840042486368486103008,231612340781377869016019861568157765062868877053931245947008187313362442295268,28272653800597365491250588650649266478268875435507775383426588630196328422,295010370201167567222085607,421292960370761106777113121079804413872011642547973786313597818857,257528356446190115056556010,357850307612056555664676844,37783490022612004640751,22717170344465970757331703403485169,51428221679674157765746413808129384877895043820043506006530035,24015373314535170207209913720805365,307095053028228245338331126,231612230016371159010764757526201692295151650976995292482845029357271942862847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3672038305583123197783743879961958245287201368568248359411446447736200770119693333295434132558098219515998581153575879266100839027687610772193137548517581202406577042723908146966081467458608508922021543785976049613486476656427621972616939238820451853754446056475880385648614805778305097620438676442640234391596317187765977763535475754911811191968265625397081641001264791625537179309545625356933867669961929985923262199898288718784000084319011742879067554780591668618908939664319499827775383229140914277850151082602471867509143559302514979883055704838380741728985300244797170136134148160452470635920290900965105659168105039470245932460597072222675907647201278954761782932400897065378588840143324894399775818652892196107012369513049458016786958460548707354552559610001647649008271031840617474644377417701494999300392702739115329006993125463635433189911952915637292868651221407450294706501547364571898562812378007074743901354752246310492133531180364759624017032137955662711417683739038904605782987514121248195149609872195781968870257329484934624622396853947257720521657903069632801227038314241935487340877283101663006781780321919581759145121561496306441112411960812512492886741886135457302292717569737478328199204864722124429274495847414981221413858117432186300963821237004157063659121000196930774118259340240980646647537910804729279446474477160976712951712187619945728877199217442252459764477335222205971863728824720378200005282158716532360194116226674367010591363345710546929758766208772343695226249825172805417928937144230814499264990799700428412159387062558921419088390279880090964966701503791828150900527941483372104432908901094031425215434009201598795266768481263390978858397483514648238650394805913664208606434153948122004272035179022435521843445269827084322889712172651150938493193556453819338311324307901379549506244453487113931143445336184232234906055174024941782683812036043648583478767676229056624303824116522939457252914920536755545748979813914660233259580137218511791572655198496527543319184018993377785462812486918835844595849069278464789882774715594261461353192037039964223996661223722025658669167607867809576831174920837604294554362582624838441589361915492698350004400265138097807142655581770997231101710566238378727922043980430976639027217068547389518881534436434728480061193810478701089675373243000870661944051498247112805680541625182310625359492189659860366668585671929389152060220362249913022059322817259323707669676725390720948076559262158302254156646671306972131135762682931880901386999857311064762262184268137124338222392525130049958174387175504156067071921811994548159512031236687615952237497167725046516096233901632607131253883101266027765324337719835832433481213240490701125443486955871420849800553962274073579562100267097333755433005386271554502527447842007516372779335047084215158319084193767446051294684295192896695798145781073696387560847733733093620588599817677912416243799316161)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2436545286334863663240038782990,34978125583382422362127,307088411101201899805120528,28272842526813486525545668954834329029011110168792755990258057757670152210,281709381649664939238496276,149555675508627120747522684244203804695,6277862073949049270023267261587080264350900572292824078367,51427927404602946221944574808243022678672001130563189429147682,2525695103493445145635467237411,217629079942488143663765540,3169263123504034417097611057190,2535602259293131190783443769383,308312833285020260097529896,33060384707474399074346,30831481242412103922122629107849259,28272909951364731802407303595426406536674639377996715693321228128204265516,3644650234838800546445638768686,243021246520722781740603442,4090301392622498481252409874483,34481304688683962324103680413308980,2476177510334736138526879455285,10142324010852117916111627854059579,1372183347169914163839232727945220235106369,4549776740750834836536948293493531763521230916,299847400960540079474612294,20284826335851861729320266833139783,37634654943364911503432,299849023337181875510745161,362693684952237913229596747,37192960029470452226125,32174977212080062175310,6277820180004615179691118900478716735544107564089515874461,309522350157142350796527800,33945143977044304173328,51428270743478168508402613045642093079211119721299890599270783,51428270743460265113345308818089352222350171320564292321712559,6277865077700289394362157434672313697697060938058298202556,51428270716521866934062106229759033385723642702266143689578942,421300392532781578341934348311171860168212099018065750851698203131,70000234375194425419664546550867840881630165263517964876413944702034484540813643381114922525537507836,414717371291450902692730231150353734407015952876636233942287882751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1181183132500740354606745081539882262078097597471192890033259005041214177427493071551023712288498025654649779919210435037674947759281961389098580754479253133123110332173290329454338670790235296213338395972187587890974516232656158372421767960677466809208651160029327543806722647107585841044007373396553528494773694119637752294097717810003181409526896247931339087590389302511450228597455067430140876996913690285616657337069957873859090829083589286589273076081207925925717429109795005371362201436879358079082137366022652323389793694234234116209964632022983093740267616426346724902868069071193604634055623901033742273286360334781748055884590345080572293254234305726025602400003683635555610506673062157937266353046768580780715458632631520876331372239226632125532411768791252875338642837379852302806535774438570151721803300362670933277102246730141692673264743395366690092378056719857041832856858645749251461164294711610541791347669528271916467130143991939455235286584578342550607961505920753548772022247262826407906149839028205055092230386780682667292832897241794092549095072748873316376402284830384743099129165436410404422267691451024917839712540095396514436728038736369104576784624573099098364366729277174642273826145009222964914115518798404402867931881001497529179432181191219738308834973522668980836517049060794621777544072058368780768752341751014446621931964192237641922942760666772756718075004573941844225653471573921326259554561393001538627033425391815925612776325583057485785004762497239357866911589544035320476346930672743988318827859798072645958152942666200324983215737670381591325483031882042317364768497143520790806715978687580894038412746057991551406476431080595298937504874393308935998804812936839808620619174956338111145292890437464629659960519039110971907311233684871225850671191189643411502420050334457741544446924639064218506305951490404592459199049205907943017123753139808267967348964968363055428230107834182495019412530564338655838638556646593736578795959445962632541723308635970028708705957480744796659916429089868108161850453582778733705808945879441206642916807040987830572650569997078901532168811665293803564036927945165867324328134691693395081405319400255929280294049725727418768108105397626043200225766029756456745771024198773358840194728194041990610609572562513284284085116493423139742995142280572327631811153221684019343638374222492241118230519226655478185659247440609090208248496202348222861804882770958029736148406005283226164684964601400926377879428499597114398015108910508198162808120937805647562038678467301481024599677601384787246717225744230423761338084744526089881897371686730228583627028867559889362598951881214343424687006033546653660632242181792446806965460902459455711596319124805451417506884703626072297126625668998900106070380904031078619421950515887116638180942243858201245433944543202804858509392355109836591349010472657054189813913158493601900010110005665976012526814938904781358582622870901624368957564964522415181774670316198977496)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4017553956854798869,6277865060162269746390655611462571004299164872975617792568,307104351286022945397316154,4594082886394812988,3927605124642085437,6277799224630012572495164852249395354347816016877183736383,35421856179289668885056,51426652242590190097350102867985358818194565003595988364859971,37783417916627104864836,37783417958408547637829,51428270719530735213987610191449088740125591986420122485955143,6277823171700250866556970084369381963605500407702658914890,51426652242590189249834665061305118793241409997809562321590859,47815762257045511871052,421298585929104971707521168221555656146486974493555118777310288461,276876482798848542256011854,295004614078322860752018000,51428074545133533577418790508057442706157399493346230178585169,2535609513881102575493447621202,309522645611327484350405204,459410555597559907776633429,308312390563164690628418134,279289021235282238562310743,264782796915679820830972504,3525804362961725590651708676697,3525793483957514632296224037466,6277847120231990797949678234237491471122447877021188921947,2535609513437822187798076267100,2971186667866548685143282326109,1049896472307865294177635113566,421289344784687440475992323649606962303684086932090970822268590689,10304553583165017636569135665093219,29856964834787577992600490628913765,20608176124192823071773857920719462,20284846158609854566378692655389287,19960169089388443691848181800868459,85080734143368688331677951454622816876,169496691514600756586147933799960255085,83085512698250258351621328679371315822,3451292827079329006844299390731528554332904087620912049622072582642287,70456386216586847059251190246918003312,555392668548685893131951695983097139042929,305890702577699229794441847,23041728506159402204740819974920824,421300191665526045968060626351893873470840819381949040619292629743,276871612173769171545463536,2773168248785530329362929556209,2416744297419774144188359547634,29856974723800044516414816594991859,2416735833167915199338140572404,28272909926677542514798077826119372182434500235161659022045512092837911288,28272586346429248139358673664894572654365532045146180748517864249701964705,308312981777799533271423906,2525699945690716108436011981731,696982703574187846202461666431055875578790,691534862065506381993547226121776928299944,307103760846097398615808938,37488324114002409986991,461847149182795861154798513,696982703574088819461061451322748981091250,281713808976377404467911604,2416730997464690779602815687605,51427633159473885881631675893252674606689205362393064294751158,421290148229183653544532423175325369803713807927801357116606684087,2139382856949714265773850139576,696982698705854903083654755735878830332857,307104350925728376260303803,3451243450491827053595130424593720316883025955740914102203323691834300,430393531643407235837729726,19797890041790804217986280237177793,2476177510334213606610425715651,34536502762275232357316,2436488466673623688094765652933,1065605694123323202886403400936096342299163153603369929,6277799219878883398546917157655678351515925710189842308042,2525695110135119790055116446667,308311653576219420471172045,960849276335010646989219394831348487276977704111643605,37340209683300512242647,2535609513438380704520614157272,28272990818039290651369612007831758430523552069408858917600542001273412569,285340734711847580704873434,299849025319003227543575515,28272788598688209745013180249493544504696332331434416212175279317284985822,3763488851832612035582506212320,309522645611292308568742881,3763492480381246611295070231522,2436525943521749829174854392803,276871169560024181851692004,302263925118853128749947877,3451282951440391968691902635565299925555591328073302219530046320581606,421292157171467174133799244955421695214607160849487388322569296873,37634727007558166060010,307103760557867022464097260,3179155757435102593695609920494,421287135171298834719864204586052438175788830734385392952363883504,307100807313368986607197169,37486918810581583502324,270825949751560991858007030,23319422911065019685880,35420883269812655266810,163512407106055497606972960848680131579,308312981777786339131890684,291385954105731089848114175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9090824870483982757086757654947271725986527433001572383295809993699198472839155427567353775703990875659901191536201596854857759853572783009938978866241263340226610644315748012392463398922748379178684996468918107477231610267139202439939163616036554367058429430180569119398880168861100090876913045897772011803344035574152937110567278885345880686624384124073108823511831974665010137655937750716293124506583318014460169757570440515734076833001311906573471280905718867248052839650501309605207927148214658773651823156674507898695174351617390054504692261077317054045670050949816255264434416416071912860311011047193801032979527862741292171901958640835741835974360421503247111957152163272287316830969847606572297597882045815973138425004746607820997879720960396686919368834542502927641692463979592000629311543461988796388018433110264853348196813084876893252759812252871776377804565831706833243382904659780462551428394370394927442997330408984519273961463246066918601696502898733987763875095039197434779196141260031230905804547665734171338829017823317686388957139996864904048306429909430754809102561960933184908681368787015791708591850186695963199055846503119810195670878826059970954536618705283504021997679137743246518980951397009537932024112880938899227007902746272409572205595973600872596989025225783336649453019752139761834016859388463442246715258247122329328560042177977340704889332848015528909716721017368652357755064356009498659206713137441734892984109409295218443730426278944692641446429488291006167428610620136905161810187542457991505168964747527998840607966451592334328726343507800308730382421835736500225433567870455834748767805206093239789482167427322814710474975737665740079575890825223290299234761260272557265997586709778615578292044462807117571864131200953378437816975132533656284628512362080401238738874996063658965413034615926913950208432230538310027491809156072159480849146959318807626111992209033016329236576697052656393611201005997496507179400009762346780788673945906529391798126086893683371017313417524193911896171074878377156363911134961332101085127543196802417758011177197388916400314730086360478268474306509904487381810698752236056835131094344090730497810048301002061852949853962607834056632987495266733514127811175236628624395271382585155220236524455437687446424005954738648106201248880807755202655565567682791938926359274208210512280894325164048335332519523766001285677691260457885455399581851423963937906234132032388331329816040697379794015417883417422588866319429246662143589580770290949335269876688559718929588208950907433070289513445488117933167787143231747679955059175598158967940822529815688323517605201370657778518903108056869823269285791922976158451421243394672745683277658063780681011989539815723374812816439701031912536476113680408350775647816017102361157115710167741268955929780332551920841505509444080078051288549334528479314644555487084064239865733123765759076624905243656239736695494621144806310717357318623623534606098407339333251066247777250115637500965658723587824277390115446629615296233781386395921865184809291155100294405488249214492474156756643568156141874562796254358962870859828340831396171793908597826213905976174326772129148748548096924329085413474303837427244583925659989939393839149751183483998080371075732075972756)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522645665377289028508672,2535609513438380717723344641027,252572792570510914065176166085881142284,3451282953449089046937084312058843391441535624703225819208449405131791,2535609513438434796092506741780,2436547711122496689609221282843,1339504275514120314093336072836346551311402,309521760077504764539870252,309521760167611957567560750,421299188530856600859320554130338765771939149211531070041165306927,309522350535468914121022513,51428123599942002946532634632660152919457775116148511442115640,3451282950033879701513437234633712424613289331945000437373748751801431,276871169560024183193869400,22067737067318341706502417332706393,6277865080988668078356689000630604571308697732284146424958,7061745375082159235,51428221658716224063413813975782639777556733932086391649246344,461828554846766162560097419,1747775317402283200554601264791981019765904,253902021709162212166835345,299836036667092439093517458,29856974723800339592247008747101332,29856974723799454220597860818656406,24015403058946036005546125238115480,5513730381170127955274463035154680406074682088075128650669203638131867,3783299521305122741461758975133,270822702007711306288635039,1339503611224640976504080513083081382501539,1897311299071446528979638077223886566601540564116496785242564098442839587631013032,5298050807832922836917126914458510067350872454667251803186290271329449,5500250407836552635377129527611184549660317746854104763104708485094570,5338490727833648796609127437089066765618494880318861328218086823599275,5244130914498621557327792884284498058260764874839969324534224187727020,5298050807832922836917126914458537319608039163685050469496431408225453,5351970701167224116506460944632549328698146743512332948148497491827886,5298050807832922836917126914485769214855907505029503556735265154178223,1897311299071446528979638077235860649516214429796822515138670261197756276121148592,1897311299071446528979638077235865034556398761090948783092148884695327883361721521,1897311299071446528979638199877415036936164075462846000963993693926373082244783283,11882470945227482254987508914077480572116080249012356238259955255552466366252286410572670620015796,10714353034958234553677731418610373156804875975131400797784909970878184797852064690348023053753525,295009779797226828402891959,15542774161993289965401196535130301029254648137548741294008666754306181431128496479417,56377825827973983313082,24015492194255641885658020816919739,3367337155829698736953710189757,28558900526089675608296524681813183,297423351251339651318586563,33059159596418252840136,297429254335577019732663497,2466273990020326920764349258954,15542774161993289965401196535203887757999073447464299799690707262128615843006423178443,411052931922660649335397580,1822468994720084232015351913678,309522645683327902709423311,421299992220567070993406359815459672536977430842821426526471232722,421294366515115607128311846641636302013211907720361251677282409687,22433835009961551109344,421287737822117265059297499866869091033403369802237468349496728802,421298986461992851725354002549428605214337755000769326182984228068,51427657673417325735393404612827670380383460314830460641254629,31436566948994058132714,421300393930537251710199117092923218173346799715866536724562615532,696981374102545643634264981916586035649776,579274657343784501690655370805927760746330578144090486994442525941,252580904543996712395385896879654739193,696981372966780199252088483218218273381627,37635645818847963880706,29856974738307892383735692444310787,7789277281442849524710684846333191,3763492480381408787072150281480,696967412583883564673603673563082477542667,28272114542425456582237642533007553889206092161435804290220231828052024594,51428270743472322501853289433969327857481826004432262834068759,304671740017608549830270232,1604554069186609381551642025241,2466273986773393745404817808670,85080734143402544896157597950016789793,3525793483219698919139366247715,28272734687026617031190076440733239793644582499878102365421539058430942500,3451261559077628686128856100536807793776827459099678251863354792385832,307089591692866605198646569,28558900523671824005078462306884906,31436548934595548847404,30992789678531565876379096182627633,28272653800597365491253590575279969430128073482683765362905706038865861939,256314706512447442462743860,4107749086650342710,33650104057087244508471,252573928226992393678359785033706675513,51428123599955156550493373620805767006023531838362116670004540,252573441607734288093055238079165406533,15173064852528383440886769256275276,3451269787403884314288562013153701626699933674040107916654067953081677,252573928583635181723568270829062888782,28272802098412620572371115204151562796996961815867122775799493549011934544,127329684537147979977047161815327869247176911318407187750883541261455022935403406969183571,257528799204034895367740759,257528356446190115055902040,257528208872217734170647897,302259054529800367040470364,297423793973223808626892126,162183666145628870042725544627421125984,37783526016212301487458,766338757385180591502703527054842084931043279800016227,421298786796354517039134661076659797139453274473757223156385226084,37340155633507915406695,309522645665370691153436008,309522645737428272843038057,33208012896797813874026,34831578539479455079787,309522645052762382226627948,308310325320560923475385709,51428123608937181843925874348336037511881673213609229792746862,259946208121448173377920367,301049538270257989645081968,51427265279720114030004790643972374887193772413434875448565105,459410260233429169751367026,285340291827831633759870323,51428197156735905371396905029101730170882829002788278876675444,1257880076069948437562737532277,3169280050826692272139925953910,231605383187432437619584726214849331333961111464182975930008895035185490435447,10304702158946406058651975116922232,10142413171556249846133802480868729,28272909938199288905139242220452760127571902450570607570341629331753573754,84416120105873029470470410794578517371,85080896432375420562882314982115384700,85080895838114635157125884663571357053,244598073751871872330307360621008821630,6277847119135150946105148065921497272400436046288451968384,51427535001928096315063449993274856992491734595245756033965442,1372183347169002958964171846193538067635588,2466237717670549623838492695942,421299188604440332062460396222803973887819008745613134053424143754,309522645665370678268042637,3763488853160777663870545042830,37488107697127642144146,37488107906035926080915,3525783811222792113367361428884,231610794156568321623123542308294810674588529487129976149272688549664901733782,20122259995491243817070573943299481,36602447800010035338650,301058835699517911549025691,231611678348552993829870655815072724302322344540471459196214376641593646947741,2476177510334555939558418128286,270821816563995774673001887,28558900523671824005096063351299488,309522645665335493895429537,85080734004733911041550745019358289316,29856974740725743986942751649832357,10385831787687245000189298854501800,696982702600533162113296851814684260572586,1285060426521840917223159052494453521685936,6277811192866340855884000226220880945600035965893482552753,307100955878227854523047348,28272909931617270651334489397978661674907385960406502089589843935804431797,22068380863840977474162800867188154,51428123564024138707493810364257101769773677516569345736482245,252573441568004149662002061321442336199,231609579934513364560845342317833131455451425377385687977804624254409678691784,167502200929530090801243688399400017353,276875449258699078823484874,8632032662754470944419705973442572006786995300586167901645,1633520203990965764735055794062602781236688,231611126141422346652147749353779786789534572796988269996816857139881469451729,259947093583189105867464146,166173459780896683451999504693614681555,299847400960540079474613717,309521760131525973862292951,421299188604404401044617396659545153711549393675600365580662513112,30911660040108546434440618560200153,212686865177167964631703054570679606746,253228319048607898755269169909230116317,2069085621009077348776968584234575009324511,12668173662088072477554905008174333030428188130,15543233656668264685729225013486757735201115188510761899044312508610992708345687612903,26947653321493168601423932804656490667095611105169432736715438208989437439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9430164864404511762616150333481281505329344435514497525469412255855258631151043952666565378182367807188873870374712170024302446979159832409568508395522194160279305935077984234675566486256947876966157011439504805130539188771963160618805176492168074665087209670417893139168136952817849335689374589422462852937426565855772614543127061792493544270196643595274824522685981991362460573748189115642215673698926190750484819815112248867113177041032525069332777158150399616937782603172534867717424641858433342436899108271007446328527394795358725689286819995794258342831318199105647908873491885935154591754647688291241510554177540121831683119782553514119327011369157480401490774678182844108497907136056723579605931325947990391892197568962228698304772468462717479508623636886263920322124361578769122624117007893921403736750052969841677732131550227535851706189577221809232676816377936589591037912900833389280597752990487114589569636949046653204852474921285154444722503755469632580452344809207506189190021234543825343625208675815395163727091994047745692914712055091396815513058547024209606501647792673665584758896242952756289943763153501203499505507158374944041163457787776075533159277988613379644811580446114406752631784995971603536484494926161053387895168304788643457946440351475713599629660751947556205133932738753334505186417745013033288071149126117036276189026922460105303238863439360139287251928690471357180137109774165428128859379984451663252681106984210384343573700552900272266212029277828640067949404477694945203124548681780680633325896182665657541398085991646947809845054093520612669868729729002703534896975728106926465340834151524326633699893088554032790186617778230302230149218071381907548145825948960844682847297435652117821399488368914494178692974617049208517749149220152457113232316485295712950917510212529791030448783428084876758512145257685448642871230992795356432646004587069671413372451530395038547191233308153609867649490530148724876334961732023670106206910448491289134732163151679188934834189580509878674806852239484478265014031528322301609220697554316209320138953203157301523301599534299439809145558382539953730752159321064510853388030243197206716049390919735106727836549505547719230057589066774338546564226293341020434963094996872879716131808576749565378257198826084281103105581896340425619091955784684086792561912708222673672360005997443839620047985771789848074326580189068306615683151138619776364825258336248112606936265246154486549778803184432554850045704510842037942627001515101065514066960339989958310476626796124373174833000017589538406647539405916502826969752370729895662945758371406277125237815515564094207830891265498530748195527993399949572123543240992865790541812290446598411149823375557763922157080048882882074551928376000757099662293086980604551999281308344841271633762373563092634920762305758024083761358916433461532675961286207877020055739270258491637613549806700010254477789339581541021963411967307422738576216730698734110500858573422354889753521449862479622662526469162487433100033880338188633016258513033047613345788392334710622142498347741901464483193345176956881890628367896177568970057505689650800338677141516655415699692448468146444591826169926392242759089217230755071503998106342565942910903646479437093505366089425959973102016722516732266771829538149222821104349960584522070057399566256717958355803869122962691812311157423730752406675236178067240293432887324780229507360741781722828401443458063785618811036114051587877172958175855324568969038173888727966551093733276052399879363214489017298043202476237762816130192067487516444257900862758191786662019603856258649076123474682793562166541167984717420045912845054442115192540136446208040631530178451575295667997430)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [231612009551486273006991881229417826331540309849344023413578005126786516426351,3451274722511117636364698716020867700214022727957107691915867186962035,28272923439564181725697679114496581051459867445573638120223505381696904822,304677644146900954252746359,151546921076557315087465407751392009849,307098446130153936842038906,252573928226992393530623672071119347324,1043083780595864924018484771132215397194094909493153211814198160110194631991987360420170997376,299844891194440768168042113,37488107697127641095810,1742405908783489147590041849003479107804922,299847252377682207286140668,257528356446190116398079777,6253318212111586411106860441511531905814205267357126270760,1897361963853401409743092369563669823529884623150189246127207327033011057114128173,256321348637542010306764590,290164629966060217620012847,3451284597346806391622841816674246886609169943737341055777431217938226,295005499576081594338942773,29856974723800339592255804840255286,8544730459503998281323918272141920402613711647002066393238453660014357137582158697792161873862469,3783299521305122776650426031946,24339961177118580614634365438304075,22432411854889262751564,309522645683363088960823122,93544535489109310430446541228903979911047518527319,309522350517465499452088152,1742414550713038477701884977196708026818395,1897367389730012779019680787779145231347770600679092607515408142107908643509673820,421295371660550914574467995394467851948701541561769011469987258208,37634672962157171810146,2387028896198043255503705382756,222469359995293901565763429,231610794763241176169388306553809292191858507300433371462389974409296594509672,3209061988511699009951777846607584198952498015829465938115699225895706272430202731,252573441607618231214372233678394138476,31288920815652421902189,421300393857013385806912022665106745566051755504295020243482222446,289508496070556144279834790850637373738864846426717688682217842269361712045936,290168910637725959495098226,304675871025422751275327347,301058836564314606005329780,307102579173612755871211382,2535609513290716609567498674039,252573928345834637301749856926650244984,37488324114027913453434,4090301392622498481245430325116,304682957223349409549295486,51428123599942002946532634632660152919457775116148511442116480,84416119897888222538150001747999334275,421300193136721765199313995708128762810477262112471483135608921989,24340010744287881575528233358892935,29856974723799011120373950611496840,3763492480381246631096749006729,2069153403848387370243707879703593044189066,301049243176385011509763980,276877220794718876200476557,297423793991242609478180750,2525699947904433569438148829071,6277865059066054299078132229842719916659475217432078884753,28272990809811767545956613330579606197308458873046831528004798642715008923,37783526051396674101149,23319422840687685443487,31731822944967077961633,1043089252487465343684609547169586659821440232548548074623062922801811038946679590946551537571,51428270563869116773435679794069172126035366455159483215552420,51428270563869116773332214678934207932814396528104310448234409,276871612317917347922943915,28272990806518950625990463908454418088707575033116226848410613093858451379,1350402616338675437877422097699664854392759,309522645521136743473455032,3451282953449088996045039672331474034706522176110733368939539139043263,19797969280834093634738913020616642,175075022477889245679236732902817662955300637156189039058600218973154701560118453449039814,2223461435720159748613730931038014427818920468385000275558492071695301717340757964,6277865059066054293632285130795006935315520341089331355597,3525789855851890149130914537423,29856974723799454148540266781777873,11419370055888788310832240591279223797963169749,231612340943112863839093379943350026741867793028773151997426163664601446522850,51428099059071858264663733557280261721863892689586595342229476,11240904201946077245576854656297719891614703590,1350399957476322504020524118605972898750442,421300393317419295265180229923474373754453551381276991012882784240,28272990780186056306234114798349583310762286865359130338027088617805881335,1043089252366048520729962734253747081578111802964907840380535242859830990882524884809139789823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 111794027502406888110706875843601555180826712999536800247576168766201856603628038567774901514045894573728723374762763194661886549753563780086200296837131179702355947557777391060936544198496011573837456823559449143761362864480451307069594582479650365788478599433897383449910271202755518557004221837439922071135550324117321664026349903674860812417895795996514332017870675614610463518209763741922815685878308760095531988418552014542326480287010947454829628163926040632563280621414998940031143766535452786958352860565101270801477340634932572917130663863361934960624781392147660542973180399579283377536522832646831624925711285133634816001146008209654185841748227040283190580855416751143543436934157726747289588918044382216600308245947457157682861480917508317425619970992302091909402540083022073169460175315794641710743995791093413659688768667053973135761426764944655598920564627605275659520300544297518132802275043222106101787595331925397548915380599588536076073068288591322085199524643110804831707108771304430991296778707327867159183822138269678983479786967390455463215059922092462346777672693076654367915541222087288906998919715291791936741683953443769265048733135389123193463014134795725742778279156909069541755809483549941582412568293242727215509308981859629165203137105535222110626659355876158340153619706792931119068923191107370975138057471479282548085229383187546465490089480950281898391581826837091440201232012917396446346164429858376808716272991269329709434481756840524714237345361231309276337595142166555285161131895480329028668328698583118627875984165372057379061137087980843026606143509228712604758239256544510987505194148214872105339735757499974861074550573088700238729704776828083972984342348208442705183223327895091162368672842679481293453530847805419869205929629901400815725948044227442243825281346430771646833672941785676583596681718662513051240760860181922061834739415865163426207074741245696160113147523341749596961706514017337494011288081144560248577137563707033377269167422413166992510783993906261704579606495967335756962291317286890346795934988655464802777915026083848317724935566787349844453404963285489356265291555093885886347519165402912278152435069267770535699215152745972546595452907715061727288375007000647591593886320197887079102929089635767669913200678822594648716809306987918656348882055601407939849656811601382226146012692416330444886711677010821775582944579915193380685861578023861808048499337480937907481947774738171444488201823630613658948429619767950142661257243789284795877483429863940228497145599654615481581279965662242963548269507474330829281766862374026753086925615023083367155018841735248469545843176023563524603133990098786676210168931068819559138359597229186178019613269039901553445040164052582921804537702087070311674127466822226127300920595372895239558854503463193101266775045918773461654873881660204297499183100128666615723701770861475857833242962242118135402326044762156615363702842222268752782434299701727534371114183048206570548708721379211820498300239828596638450561609942949784586385743531209027595533951308645898263637756034600306358011321795962679839332111350637180783901546115924757620)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51428270563869116773435679794312590751840129349373447809966138,6277865059066054293632285131111919585372577691463507157218,28272909954654333889873014949456501637864488130136128511538652613809447143,51427927428554767098796190493739416183742108752084116129620200,421300393734377810421976835242439162626370392720747342839600292281,1361292981389320393919099802024787689316833,421300393734377818825745065258018270609330008283166346903515210230,32026880723170248696311,31140950614475461435896,20690147664607154918396022307561978,50222846486022135172630806638050790390196883228415694736204286,51227280879319042047647088150932892659323717698916228480770559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 653449284637432553016594843500237615918570636214022064928119385678117625460885556649640668525035881199366778942598825393227488725585796478293815458498589187327785643022667909938352282964599274958117887922766207094559057774310124550700302675418858184192644218005177972822290918886923323076655050667548268650541091230759523607226391591252252387637636061496081819173662904752021186396120763900083713992394584197468618191616813132934689300461135493460032418854631254826032241611047087386777752637143760586437365036717286555286171801429199275653270223322104100476645244191258352063135191722888712255591302417724218653695424426536040797868697802416951560507419215810487435136266810487236715840692913259092167014568293292878274759586913505040737877042544025915157220715239052962786441669786882423073242392146499750088996162721780491139242076936747485733068808660610773504101629683996895755638155970523555482263779463256041260820298329728436674266413404969428164896719708505641540099690946612335495706337998880466265882053687921022263986904921961827308712953147671574183459990094554645778027574592909145651514934071209848989236562845779258024192318957565166017856848311203668515266234709890149368778632644105906178994812123456837375870293673025480947212788081807191530814908104492012080414755524207473291263720643248885110489353725017538457562388492144620234087923082029804971703654317861015534979794659572949424584885012331984015418579242514975295279970662408005414677511106244909656505017644774894685221767425654932998816788867647770155229730091936327654946098700385689752409964070931702836932503690198402884341983941308721199185303947880197367939493692573459486483165000553648635429630248196111521689504933206933610463497601247864234371937521309169128687917066594345933483646608927935458753551283867251129764770683936336512550548987144930774170176952541066625225783062477748526127352153884067834984709700897660568101265848034376768143829378546894366097927779025943446251093275298726501508529493560664085967560274807646012154228061139343529489492798249543821772230543914768288454902619907102799983273246467850058752277522239879754024409574148441222409677079813407206422788809096150385367810834495052178749002254603874094675901778743663608860301913698515740575685658225178560995005326056376448291546101622924840772555839200371407971373315770249809636357145009931438830393420760510424126713376754918898413504904007336164607221844815996328462456945457622776568681495075902210852556205028206378298787919649141579112988479567655201005019707473630814882450135247840135422045478773891197011748554033825845185104056679358945011617439859327520440394018781757781998484659669234979755059773792898596047536936576979812569679018944696248437388692801025942333235926451236052927302967436779852403316275612929796256388063709519729607227148094894287373036)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428270719528541311276469145805532089948965423321098442678896,309522645521136743473455730,299846662568260596524950134,754365772291803696613350016127051015783546250268156542,252571494337839955330280902384207962751,3451278014324093682621002249610880127712608757998528565700155619058310,51428050040171389024354675686559024928372006020177868079669895,231609469115632842781620012103713447752327084725004911532341115107662468391561,28558900509164714061609924083753611,2971186667128732985183248458381,51427486021943030146151852369395403877507712220294767824511630,51428270566863003055930334881752179195586375027972584713921170,279289906697023172663288468,231610242637010117458531035327142265996863140473083872148723901956705265558175,309522645665370679878853280,37783526022810445783714,766338757340568209411282342016831947000374659388449443,37783417923224175551141,691536856232048340511687632346929394360998,287759176754980183470482087,3451269787203017058756188228710956365157288348724832542431218848670376,3451269785997445723636059352200127810297346415560731609410138444571305,10714353034958234553677731418623864649072209687103754803632551221447078139494654826261597101695666,1017791214406333026447228085247235521181757004785001142,305890997725597805096968887,27585225986601521151314490605478584,167502525477800362327216089487285265082,19960000754931576289883107172819646,421297379523948592735078493261089628440809126078366272966110389046,33502710378242754945847,2693854246192123169167184012091,276871021986040802896421698,257528208872237526721667914,2080058390325826637983610346104371633103706,766316834726783469052376388992129057689858088863245167,459410260233473144847770480,766316834726783469052376072068598668255976052115088319,766316834726783469052863394603583926290003404332966854,1897362868810234055389540429643486065547910788064844747336781629392962466758239231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 65889059576040311810339983332454696167509560418817924557644005105602413438453258324686441727909151003434955742498796441886718385545696717901972537739345449669287440185191564042271851768049109370052092795877184743420164431494360423796439115683482102648618377543884866463618379261259535642428337994284625936629519720950244357733907172654884726777884344563028857979204475324669640118083636203210457716019705651969251085738219297436689750527825021035721925676210963807260090975699083592069543131749927905662200040513548614268614721509674079795185693290687518403037415526902934589218979021040226805923628517622366439294811647368959737307357079067456562697388355685146141531476543771838664647165727111340415156795525197219159207333113206098208371824814356154954554257185919487331146409947692444195817365324711354644034613126397435326927445284140616915695367703811464243525725007509511112619652789786311848249791335479590252068548574735246993872314277493974142379245908607462328837744654657212073930605150027537936301685575569667905535329807556921629690825086561905773549421586446979096876394277674304106062712748136474497923905776165163606104335892818838590127527532766492723874772998786746841057073233817766713711656125002550816841296090921932671930293558143222583784515586935492049815675288814738496783223478666125649781761608001313200874185173539945265536582297231424594601412302762644952960128017000109068191139517498998331955727136500680985369677658376593504220116404026042544137297852985387108188372567331466687052663589450098880499833633850407586438977278392340475344435053542500042772826965051767545477156584261036453710497977300936330169166232827595013858984327785454075127644062041881566684054522579083078702779950845799208525660074457996495837245677191961143418052729641118100320677297388828721792128700971549498090384840324338088334765770673841987305141451911423110365259741878441175880426863553756789907523092703001051238010924482295403372342216086024273426551567193168313873103606438297353963806759985334071523109499585185270780213093667739925466794103684239999676091638670003673918283060902751915921459505603177716551007412265499695293325934754930042075461629653930428221592632309023889201723724790740963470916492204797240855577139498857813705283473068402434813203786388125351058560682443081113641081209975065204220308827106895413914291157135898793987317825051652025754320598099457310441339837859408975968464799188688937040012848701413829236608733214985335714834809955932620492139828236932758793649561121688087310271032377447162378383216407494204754920445489356244387239140740320911418398011377830381970262240883637906780927873767286395720095520862739448101847343424151588632052740473187029909531482460899818268846458717592922737804237492970540590845347398552422390424502311438322410437485099488707044594082922670956847419311819138327676300050549820288981408247588217254333214492904281844688245787413602515582410192779947522112106204765299104527214267454856383997)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93544535489109310187057625984345938951143239689253,80808813608,304677644146900954252747817,30107896884559181423658,290170534095339431124182059,275659882268902548737270828,34535439787401395217453,646734717753042338490860219050111092205917047688873511131138892850,653316735982327162659480095780340494225847991151407830584533328947,304677644146900954252747828,304684728561435151879808057,673062790670181635165339725971030323007163340829483477864893031482,151546921036939606610116493107076179003,34978161645170424456252,34977837320018503050301,11240904201946077245576854656297662713785918526,167502525477800362327216087286110659647,93544535489109310187057642911226001049206360286342,6277862065910701039943106864816231451649464862779756160252,2466273990020272877568820815101,19797454239743702809986264134231295,25962752094399687247816815367070976,28272141502372123732859463650344112013785444221921030323845560619696792833,78746241836200605311734619592501447235009643434723898764993794,79750578113862474233948345900214673861586020305838144287057155,78143640069603483958406383807873511259063817312055351451755780,80554047135991969371719326946385255162847121802729540704707846,671417286112860429123184756788474676472204336732589550020280100103,651671231425005956617325126597786470412411506344986591660096791816,640152699523757514322240342319885016877532355285551532616656528649,646734717753042338490860219050114418897463298748085852070050964746,646734717753042338490860219053438624860340269691351234649881748747,28272141502372123732859463650522539756103628138684809471809237265470858508,421287135171298828141233290848159635453301495424965329886602765581,28272141502372123732859463650522605099624376889488044372397889440338322702,28272141502372123732859463649005952955698828679304510528576416708068254991,28272141502372123732859465478024110748412669829463350084321898000093717776,1450496941556089142454529896737973702650888702272016142364387641697627995905799443469417194769,231605383187432437619584747182284310896018864611641265876752814359599603688723,159656301661703505421843102851865658895257259713169258886006034828337483824717480776738069,20771683422316460042462569393333527,421299789857449207486631657170120160399890512184499734481808041243,34535439787402737394972,212688812456887237235283544189514458397,51428270572849313762432267386885574724329523243695214791927143,28272802021065468948135198035635917389448662465544419638449426215321118061,152215023827184312238058231641702212974,1897365583129253058353485340910540093574866960151417708808428495081743070268401022,299845039777292048387548544,126291994953408136719734472779670136198,15543218856992963347628430595676922543315616526038990746005635367029152983527000548811,15543218856994841053998841218941901897940717539841475376488515218517556922296658994687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 97806531301340389119970056248905568147883712269720609784885380000548977506614210819289224951785853643695341177338192507276984242201419337103428164339755310660899843348665814708762450356891906192210267605127424909056628923061093960030342888264407631654855115547835353414252774840862727888109471777915148815168983352480848220091172382245464343284346727189133536639907397770583855200773281672886372576628038187837078081640976595052777409406482322250246109004855492030764589597726924361912342842316312376132630373142635676627002538946886023880055436089228573772824464058933038682243362381502260655619385759278175852538219778017877935858497395742379185917067716542822888498107044006887701724995041365398020444129517578179439530342037498194148462865155220443027769831239526394661018621287549942477514611018290489878338550019846479797849082143138911724420767655937435688129843760471325918760240900003609911078648335760850692818831112930142806665399559014829199960270196447103790107196871623758497457590552118992613988874290464624185265952395349625267189902185528331035604251818713331553494649630641649319351674608493295617649695864414071398958454732325048268371935425309587932200516438184091902088086677607551931984310435712703842508165688845024237227499158441636011022960213394362133666623442332069897598497659764690352057840375605574254125552455198605822731415694774768825795065885179516307187278009223675662038708503515168467473980880444098284792540954815792875713703776977579360033692590044552055025865808843080863096739791239498015654685044240960416115415320426847839653061769974784629072947927744221440339489722147791289172624061485581238433383424662211550464514568858579248950866897424228985995070181839332476762212198763156826846335506433057377762752222796213427221846180534833688047761118262080637910304492351402421606847438690617004332101883267340355560158886822968091823200819833812619492857674764261968289837485869664252114378316797682321773490829131916242284079929033023987279811626189733096206991029626363026418217272505362160648204351459775314831755569183492205279807519733903884787353866334598031786149313428852983611118867674558152096199694377176637582336394327805428893628129758342832300524564941753771230722753204695479596849289500903819428996391021599915412381729061316528021313966400976108860440135705751930038106144209519520704822676752403571338695879242919185831100233798290314512357949697442033123439614149488212067153278884115192976389029294278147677220603286412372309681886885912426122625762492998363225712795875923818325115901547895704991363434442750888211541308711273296487085713750947210632067276378462789890561528134930056563644302662609608620547448036623772840106806009151187208930905613809789964925358181040515536196110340780287689634835657138890206769275785814869959420823108800360879384326763757461500200406761360961480072248698977254178755038401735231944215461317628419804225317855297305542403594458811132439144294566602595575797713811409350849342089930364903973845259507951624553489908400)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421298987246639548845678127294236148221148833847551752836133856864,28272842526811076093974317592333062798021370593532625879307138573714499169,252573928623278292400632431446867748461,35340392586737810581034520367063430148463298266969192074523526866232321654,1897367392822453524004970754450689522151601392570359908835727688772614067871196806,3451287890363514601744934665297003020580891848604807087227018463323827,3451287890363514601744934665296999032653287797646139820747889168000878,28272950397861929036170925987662003653366111032648248498350805287932176242,257528799204083276832155510,55317572563618939038645711984644060131692388422327562999937097817990732346516972807432755487653340894874303375232,38483182629837662876024263443948298400946876844967758772091495446408869915638825434605298842551728369548768749567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17121350197558142208704300083620316971071870416586767918754151039966138726537784502894576798733039893124061024162372095178751013782626774830175883059796534315327293459249558163522698900475585202137373174586150226332769386259943091938596178186838827069809554238092156440660909116004795408133760495003902171159025048439389594600040587246812615221918000509372940657853078618223805614854105006202648487727820522917726038718827078383390865923179710626835056323632610508816942379019188058828671938331258281563434527743661256835767661920119270866015631327745248263292736543104180687459038529315232023632074284782304873088729191879727875533103112135991023040623917796580858540331314733314451999034030092105882856435760421922414783566292261191535532204977794168791416034439514342893070194084682792663104886120385061305356508263634098080665005573695314601105190677850171573375782663155580219225387673069168519730801246606737320949367743898715128538897002144779065456183683949450013834745770494520139015854615384568561916204263719156237968672886557981324840591305106514702405309203335330560066577829031620851930242526881224954436147704743681844923968897991259462082142312966480942744482733976521657244512077573686167753458935851508695402258995002361675120236978690844809275312809019935463724973758097631594915930361955730032695324158419172430644813123919769080546946180715530863646906249768171066506166891842837376612583281112710583207169394823067992477958026194085642546391002586571982997765161180820888587665210269549516038415001080230065310882021928454089106453953694123394659101403888030325449288169316902048520076774109341366526329812113087166548424986975131009996154542492082147086008683974005232336744713959128871938117601123583113326473006045011871132212159150754230941424268129253765242479562421934133105825414728140373400459874119001280855525299179633885320381254039061482774513611088713351371448829845070984275034945740839197446172037014544558277079506407519645593810195867859627875405806556427288006158014216480860327167160080192432073272660188518962075906076146407779795955567961540892147840256567278882558052120444163399846702380844628022382311140639022680919023703892120310515669627508128756675137194551641653321064994527192148990151591654038399187201698534304443879796515460307758391240004551765101458195103929592665401743925758814767597676733309431707239363551848105684167507720746049526856295224043784994725646157173791447266917091353168039649414865612567893854504618934298582795612406933820317639166702140856443283836055038256903945638615032033118915639380154503214834257302244426761704911333844569666758958259562906653954251451663247019166627945510293704291652126674552472438250444093393173480395825724184818631470576002615566697683047707652306002141434983803048678863629592616407991156222662640796351126854111054691676)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [35340392586749260088165639407617928644569304957896434660961129683347220599,6277676490278799311214165520805848565965342471798999918712,554586462543054800130181944826899463926883839213393038783616788601,6277862065910701039943104674256506642544694525422176315514,1257883702847407281449993218178,256320168604306056586864772,1257898209957242648199701637261,3451222058932581877916582677597844933794606376091975333732581450361039,301057655846588688633407697,1383048447557819633495620414372115571845330,65288135715531561754070687069144210438886193361793008769345747,295012731564574978445977812,51428246148714055314323282984227477905729385685127185874987221,40639208133845812092179427842514153217196564420209469242765369989457783003,5040556491922684325423984145753546039837108445,51428123552051517294473607808961729092848098863725320329930975,33059411797997385591017,6277847119133545281559159014279300152457631564433432946932,3451282953047575212238892954961930256339588866986714702815821061597430,3783299521305050683868794792183,24339891873029890508270741239015673,19797889998264751588655474400471290,36749175161640532420860,2436561008569273250905637693694,6277790239317188036767273694768617518961408959115934214399,6277790239317188036767273694629968234561446368327232301312,6277790239317188036767273694927073843989937634303022115073,6277790239317188036767273695095433689332749351689303009539,37487819466751489386757,6277823170238749229226067166165697130889217388046726375686,302267762221753456221333768,276876482852898336198142217,499300237109910068563388682,301058836402119036642306315,280504588657459513487665420,309522350535453520957974797,3486192698523052831414101715214,20122259991862400286769258042108175,30831778362528642248748757804820752,85080896313541645765783302704748046609,15542774161993289965401196736169223009007894956079901548683161464838050911530118981908,21371462704820464560453702746925984247473222309105107306958034542621423530287091722517,156867727846904408840717657774124083479,421287737822117265058717680491706808172801690097121240464835389721,29856974740725743986933940524132635,1897311299071446528979638248917273806547723624279974178491042438559486942928349468,109625290238385477457649492281969434623558860056864,421299188236485744291789294503994908191614360885878032806899001639,213351479175094277214083173126054521193,421287737822117265058717664151505920054984324125010375680151431602,3451282942601202762540141564018390319511995792546243174991838072187387,3451282942601202762540141564018386330692074614229030017196570553788925,6277667510081810211161457407100552059110999151723101989375]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 54038474893534053477319757692687055875033925938289841472291108005682186527028848589127847890179107932220322665599939904222274627414598998852397350142613521914931764118498245208714790899243293877319600032603215380109686540056280073881145223386076627370361292019845780814752236028211160171664760592833931656401510368173927139628092451961412792702751785492675070909404791240485060235669902932060045011878786329944643892066077706898945172815594937501762860577728704658793495843498101899232017636625764587152392381780209228556773092243534855180592925655877300794078100889640344311895009764001314070699670384394821103509962434255076571410308802560806199422154809961078759685983066426173444402662577182744385730750799636407228369383807447555474128398781436758389620581605821936509082756582025525844320549947351534893638580952838457405391787677336779360749084065277147342824781371842449124506488316788491133967657243007089738730002238085835572192487820546925720531818075977366340328153988771991823393200601511499514884756450457704888597909291452265382716842375610091023137033677702983509571494068699582858999695382274706448452090938188270494461990399440992532223598316463795853219023509609999577219790943222734664146585384414481641102453567556586991312109582407772446735766863812470970477711613052131299959514253562846539228003826180009130704999593738318147334558273590633885201817445559519366287299059560831542617800102818324756324796134150735509172235420490823189837084578831758194499590305041061059665825634682638796556408684302403906122445716750923889546369055638674300542508933834083268477707209341141542037720542052048356556323210295608261190183583676455730230363752843637627116502587885555482000590384519016036951890045558774748315723820453196908433556376972744216826872400577532713660412186051407595910931780297657391660123628636656117585156440891806576779373280895825495133276262332910207239164020528724697468718475532430365459852527561285633178836964677207305339680398141714761381589633832876803752784073556715989526315123806037974918431206951880079924033987591485534859564861464432832205375477591728326208810034656745360944388795921652492369259810326113736593270132857181615383722437465519875418251448287904743104240151067571949146147799797093196364400454540576324684051658112782919835939527161606823868566457827863232121116820397933724890861297374106623095454279980575956863123849876099054547929301483236567525041610513669295192415804661957702704823255852055133275153318400039212021870666019312014582786605164527931352531442239725294894096541797844867788343443454517931700209973040844985809465307182446699173902052303865409902088489567158124943498008000239981197963994498960449069814382015293810598649431892849126547635805536370029935053754038673297116030116711417088475625667261756605339970221809951509531011675756611463330426216549278786176444627298739778388946168757212180471296639703567655439587908297685954185037257042493543416642532616362381539790061960905825471806446077855874819898767354733714005925862857)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [231605383187432437619584747182284087953907075280211067625966043597059505695270,51426725808363923957362996112244375006711953538453918840695335,309521759861331986184186408,13203641920893782702312004390577990345501223469,3783299521305122719464814520879,3451289536270836390759286223262438210752531663107621051569364269967929,3451289536270713779141568662092349208418018882720245701643620274055738,10705337775642313530815055656321465424391219775,9879983099051629052742176064543520526956727796008838899642966287063913952352653893859570620705346,252573928385564775880719306025218255427,280504588423245939216591429,51427657640486404531012868995846738741358739020885273594473032,37192960009647294949962,2466275196732194972976966969938,421295169984137736623449623060554203608162025881358221717816650325,51428123617904954418597552757220828169647830718004962394024535,19489294636438416189189831891096861234716420992609317717503839383458111650538374212205,6277841117842580806901937170665723565900215737276227824239,766340584217614873035467580206284379155937206211455600,421299991999890700417128437279084223143742225850624208746039913077,24339961197672090489566136931363446,459426790461786418826848889,6277841114919443716877244005946582073023858056922059942522,1897311299071446528979638077256818584066051584382770539329057653890278483686894203,51427755732175102862551891538899266195590997400230148669614716,2416730997464690779610332047998,212686865177129276496447943445840833152,213351479175094277213506707967919958657,421299188530856596839076014210429209772606520242347276294297660036,421299991901787040558885520830738164233823214518030862127505255045,51426725808363923957346662559118828882216741584667678398491270,15543100273229708497855277387884334692363221344044499659998049977312099407649099917962,23041659202071155018391145358699147,305886127208567416810121868,1897362868810382410797856727009333539594400363091038168371422420126586476837120659,3451289533056690559076484785159186512797003605580275352088928760801942,3644650234838872560057064106650,421299188261089490795652106779810705098632448584390350278432303772,295013469470373315278416549,3451282950034223064332441246940908203966908518236397048937650202782374,67698542781920047167383630207655954342669497852467198022298279,421299188334685194986829225583854865711217332948651647255404522153,421299188261089483122634695429682812798889444617218642077889243819,26043881732821378181807250561346225,51426725808363923957346662557252847256711145834659986340227774,28272909954657347928665737272250884844658211381519653526167064445279185599,3909590726132738758,138255939232536870584416698647663913672,304684727138066730312477386,32174923050122514115280,231611678348552993829870688748916218360898664621861492984228192817621031103185,6277772283673937815021114047665736484146411949386948848338,3451243456517869245482770377136114091718769970794963676939042396482259,421297581494720652073472207887599652489919431213540187938252303061,309522645683349901532932822,17039838415970476186652152175295404537986067164,28558900526093807769041019041917662,3451282953449015436259808860484938950284389806087456248464825775991522,421299188261113437499979773624125472474616504881667412733148965603,28272734691963934294847304887229869151226874573658144203034497873102154470,421291956108049218642898435684548207977427284304226904333911763688,28272909954657347756912483638109921864456545226100148012552969239948864234,51426725808363923957401109731993018150066327611040940405205739,284125167235591924536388343,3451258266662247107533546012555475572705292583658631273647923778202365,421300393709738153726847777650580382253256445267399772022070225663,51427902773919505949106244765084619619121453738299779510610726,290170091553515680994831144,28272963879485588890289929619636578829707451361197830300549169867859602219,20771683422316459934362984196909869,28272909926677542588363851559979401413219649864840218108339637728064744239,51427902773919505949106244767761976971786682612106698846809021,24015403015424706445376279420251071,125703458542281061873077000147325643421247467006923,1897354725522378678621726977019955856509256876895221469168628714276208408936754159,3451268133060186871685761901490778348780943108977208557655076570573816,127329563068456503057161309732783481768585094164646316286103230832271911447021896032234495]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22605538932469444776451444690215887912457434333520017044366767549091744411483627824010212407537614588287881921196339082154161507373466618806974909873898028832308644854461118348276357558556645710697166447364384599945169848892770961357449067830477943344060451589990831647752039363956611306360418331768445634344384284415224676897355117320125976861528448246926724089555225611045250851579697347487127535821638808238449142854569351831246148162871976074621800162156867285549609336115965467216810005980626557128694382702306908199794896448359537338451730153048087460038853750880952238564381355531098154997205981768230051646138943546866625038149471561632508587533569352851310679350925419443805483783211836041088678117343876007451889279838370816579498444762387063416267680911753530656494419515393071952296051289630817483937246729226253797560235649249888230359645619553470644846719753095995491418916138625366148010597066235843258059197646114677699702096815711333437782802677924417315058016128876938296040595836885736324117396084807454580099134820154243623051788971623159391388388247102710062150797672537510383033015367057657892264594293793938409058491000173518750797453842347329949331739958891198836110879163874255184437938014076063809835737649008698512033610779468085811985180012454988453334609587671836727704993543526574081191631294752057482184688628863062259517298925180598383346261953313845265849322930610772577849911016665558370357031285188935811212302271328579922876482415722640446624220837763695615309762557638770371931331451212507442752856616398676070760210083125337433123659224541949065900454355050984141213070791512486594264406689973370228763077802129637425572683973173508458004809270500955274906218574618870757776411303443140077810077088487525521690617836886605281202460729360846103237905132720187238133936424741289896908226470514020756998320764658599193678342068334330463100902730222903687133445105864737657270563446109976341163091009241567741485457040241308680681392604798593069819857813427489073607482448953709306043160792073323021276347164313638874415055637641809171817040493724430733710940968374278776169652428999288821524959532476025968950114244095831204332835613117762384891738315569278728247419232300373579309646682859847300791690313233420052661492776779694220758755585283269930438540830127022500680993417481858375890933000141099025061372065281599326059034635967514066224543980717193513464718066518711773305636299076698920460159203744246032101855026593763896562235610538701327141041206947735694836555755915186713194609759770623642530249231019886608257671394683343570113725214915386513166522039951552088657218149663408806785692127095437557028573050913004117518066788638460840730418844364064193989086484151435197006404844634895684346037548254949443486344967036075667749591085497735251772634479767225553794235093393602933334316420174219096990345791652151090451661974266728130717722228355898286040114294684735554375779242458642877126765516833371493026935723228801424277785260973809497281291491865887913279813871254205400296658895363057443703871929340214166026613008819981011217736019823887017080064050119212221132386510838)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3451250038134927986581427064261939522126071368294281436527242626640901,85080896432356078487890469630212091055,6277820162831970941053008394175368605849696745901762981051,1897362868810449800789086656392902302519477180983340701982116699088650589285821628,231611678119307872685522108224684018074014131220705649159977269146180293405949,28272653759460354233564789843704839694038387963141251475401654005184507134,231611125993140993674645764574822548890684181805676921187087577982755387911424,285340734747882974793608449,231611347037751945366150076387327085152754201425451583023618582848042332761346,28272909946426811740856967294514213954376682094984667945247020319918435590,51428172618852704036380391832988995678136103685356980177644807,459410703171459715525684491,421300193136730745396302992310344628570418386512455863326208863571,217629966953473944232963413,16876945707096785960011804034149718,51428123599955156684308735841572721975434621741345712884329816,28272802091830602171446791554767586700303558666519200554465700632127778137,228514578974760449793076585,421291956108049218642898539134375679318990168608864072139304512874,51426725808363923957330326344453939127536985669570538884574571,28272963881132700679879574548428528996906014263561477781206941803970735469,27585255720133382792742142189809008,1219687656266128356013880578235401487002993,2971255582984306988123725278578,28558900489821015503961362915044724,92082364671494876976240320940938712678578795752823,3397321908036597558812127498654412491495758012076034039277909734796681,696973397761173752458366480077894745861514,23318432048769663937937,421287737822117265058539258175959807370282559723785190865437109730,28272909954654535713513528281810250103930526250930094149328885889949937123,1043086268001271031805820346056385777615567568196609551355471122522660238246028953291135561196,315253480423204057017632002494573296595825367758576825048516336412461033575859732296810594588324008727778670435806719]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 40793862514815231844558973343393586837745792298315994948047090267151398488697849891827986566322424449080323353576112378844768211376228282874414569377591176167973469860334310584029039042416687140859795155236128765131122448308220729603040129972403037879529343666134783717685378420573156065478366541240756589896362266937704373141477265166429980028546965966795437985036962203417190028207586004002984920520682005025437449672469301395332202734325430112257799012561133606693239913157290716426923496460035597719874799728880872439487970283860635707415991831368722732780012616049248653003683430222268066472643676218902719941738925212958440350163885412207360149918778690301322524081955886506168772947076910725284810940594733491479911257750731698821354702029609845888472132275704804459961436332160593428788341363936977328492237133459962315092424484682691232884905004566079093902851272010893012913797466385249155187027674903030375616288420401384249550876279385761907501517670781203565917724189402002400386829512368877081947560777816472623235074585514371569501239383012876385641449156971054885823702380205552852603285000182386526827059142410618312576832052599301289695602343917015425276256235366088607904909855210542584894930479266328538504207297274705910985794342423702619571986171489744480092862906452556883094821050712781788986404590120156207043899710505526027052851738523826191505128845286238484924286284638016932403708417226594377812311254541508231123215327454288180815450589449819829876986154021933201641768933938353850447028772786911726399798406771930240715070913767671337927373221093940045893736863798131999558696642856823007834118390746076513451002550076410644963385140590287671645282514191088829741212636295484385696891551212228652387189485407131559793089683406456735300244010147782188615183471372578933231450228903686335630262482826963642085831322181878517365410951404286997755638081343717970944520701004948757106314438069965608069299528107149500957565208222976525275972516139376491957847993605494595479924396538764491605323629158983179704375916575157591740892167369267190566787011709976632424041298580749685249319193709211863212646654399622585389841221531503023280876660438899959759391050299560422126684404668167364447835448593182828717977340637483462486452036412923548634378584952442713836567710128651346539116937102852379535536537825844018970289841409280927701906951654284844282775691719899829083367087260624432361472687458960761241382061856401259220375935911238393657825500689845569531598835347065967596268792118730474910052014697183756552931089726077899673634732258612886665705519176223868618441246012062461076876101110358515656477141697800564408891284666658789060926109074479736360380025032897155451363623697031349234501924936393304605800615806632039165146205908736936978988099813571778954115728484233538355815409477615961698435654106240833359236320222503367866988499892797432649347221704493)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20284826335856732030056890752544407,51428246193613941992141326898908631800602172852713575395798680,51427878379718357412546875013216383039383366234047502091202201,281713662087026933195386522,421300393685355912046387913910030700891333269989901699457452256923,421300393685343939424974899153324776305183658199404678058060197532,51428123552052613509926366181227139753643565835183340208959135,231612230542183924230776394241734842613173151099419412450561703080046774628000,275661652219459536560631457,1372183344897690038324729412594915185962658,6277865059066054299078130688023054845337596175865810431651,25679903520584933617316,28272572886201768335585883976043794448212611726543180540770753028639600293,28272734687026817898481528505901480428984009798616701144820893246492159654,51428270683597158048271525288466332332936983731160469226827431,51428270572849313762432263398957841917935363740750462590037672,51428221703602957404901841350984394271102060416615556311854761,421296777829506159138720414441987229440292275544555087676780228266,28272680767131876659130740687201028455371530997540577473199949204002090670,3451289536270713764175059985366487550960543308944256468129464124878512,421295974360472057022169628704235134272841402652561174880970518199,3451282953448108127062060631503958843430970850754870534299020570832571,231612120114222625308340608234492365169500438063828502862852383900377574977213,285340734711847585269067454,231610131925939756234713312455486363218287714041747548529814529289665165307645,2015940294826387762371143291757466738897036643497017505237722817419679527525199615,6277865060162269746390655855118881296604852099720844062465,231611126074025770993066967348509583497904579055495211008317386414339084168966,231611788776469857700599241116543128192445880252174060117778901454101530193673,15543226269498356045936514899106218587514000986768129975026164932139902579722452643607,213351479175073726508293563716667059994,26043881732821378235887833511898912,8544974933663041715487545267327873736585684073954005599185944899210219169338245801504475249028938,275662981718265478446722892,29856974740725743968921741038104397,22717140643576434645281518821977935,1043057917419921665200673617193304329802544784988521741703690220028157701493169561313374678898,46773092912963876006915557991840548636431552622470,499305107032317927720136659,51428123552052613509926366183255737250411453624014269682986966,231611678119307872886438415588083897751097292008595020618664057938710102978519,309522645665364082809090009,1897360154933196536572833549165496814033644869002400483906772579113084419205672923,6277676490278799311214165277060340097992441567402022318046,51428197013063352199767050899862574474488198249531759777460191,421299188236560575002720712628421845195543214946337571396115148768,6277847114749040369566450746446076141948872680199666184162,1897367392822466977650231412631290182160870770203111547358078286191321556341141489,421291755240793686269114096385126127880510836844337294526452248564,14273696600094356985304793659820453545999577082,188998373069400925668526164991524194767345599156341638511014460350546993003310255679909887]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3825933381002308280094637035211616261451010420125170854708548268824314169610712935698136737124348166843732193266481947340859460394467503629411833605348915149252581513081181521179910711381566946100325540400195212323518510224150932325702120413120389861846973655787245596221527114264697902297764356740869905649650586765869779678841682150827589451424812409691603718912592429531835663759794577395000587676392706172998458964924837517910008279734778382404596906991747093197420241315264311299115129216688666220978283105792000618782505304651486766816679528931279685567357768729109284614044983080504862674265315765832609612508229094811281019084795064088484774757663042968218836876128891128091863331674539176493445136037004337097936381528996153619602134750542056940083029194750860510999692748391323991794825190460800994630171443321861865060553532500332490027052330674463789726622988957258677553103421216845940628214924714003909748150212124424948719741937916823615152362951945733615314052885127795174522962410982442740902031828754168709504650198793691368295376528294182644738684378170918458182233167599858124590450403977980598262077757909611366732657155485286712028875843807538880116416872056584966637641847719792132797584608361228032437610020543921798263502505847348654804643481265886531358917717978065319277570251204057731859100348391957523575587685688929487310195878486471439515931809581995763356058642015630472680694798499315559746367429318385647391919107099430902856101011646605176835537898675390545197326173460583062435123335986452459192392072270889372600315205131771866377075086290919858565257800193918427786389700123266584807046915201280458052170297318536128427957378684098433414604172669997210347078898485621770132857405168213269770385189086070615649106926017590308623046769431902291687921036895821617917449476767353490801105067189866814781072970837554209473530669668898891827681316358180069800448008429670486225653793516240374514149994995307629493562608194257107734389491811112479285122420500986767006359979084629374686342814153087533544336559155057402042362841780046427250485583545627742624934972638930279363237116297953803710684461131685564353508926200455913599449665461620816746033988028172961279188281215059197089130938795955249936556369513133360363766855087779611524694503691387898768036109084497784092132882214812849073096436663153969208351105612960793528749465232275069609440937068893279864370419172756920687240070124162255308394907494528338483216048738923636983748769444829230258982510779627829500055063327995745022371279775791613126515468123302966926940778137314891385007727006634670197878096485030718463348784872488632114585769554942140210674700972105023603321590441402810491698522128484202511846969585312735611585220880126507527784837445366249442489812326410584527014286765442472244356289092435229945540362782452951792567212023663377332962077514165809477770905247238541799317647039322215139036187209499998897848137626222684470448303725447291216645312754581976982183191646649664084931325053554793771436168)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277847101230150224255598753091702000266103874979869143191,159656301661703505421843102851865658895255432300730470633907587019843257490451167470989480,212686865038479994162790933477553123497,6277862067006916492701479130286323040408691491028190802091,275662981718140127677132972,2416723743319369188481472016693,6277865080988801893718909767833161990255676770860185596337,28272990834490719780235667416372753182676067115121103575107272327033696767]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 36257635691025011126317188685404149773584362751525732957119396438760596712224705834725689848625548527027882300289246798889614187233298313118418839088578083895055917088216992355033965968064940066042586325034939685901584906853577504651790122230070481533312510080515824994402669639379896475735038328772510644866937756844733471087842930003897515421168698767358800367002017768418313751085565049824398610886178270321267170656000421579211422345887484714470467006696376313128622732080795285239920506756040051471899850207178176109069403935043002957569413829245780127624070917419838886582228390401261849914653829654604782769128085899486085302129932197592233814389006463033401804727335466926247584001484189987549346570933121774565247272660828752370902687952284383734613301845540936978935066387295713603413175262662047573948000822893780400154913231566654378969949659571025553250989609960803698374092028966611350722601353973310267222948784471605298425240327993693586082016315586215010078244263004312526307821659486158365171010625602155356519858553763850691537702668212123396761973513849426142041521030722913829309075992252354810695075767122448991536300398159394867309103799207070202799460242620663444906520380752732123523989656600059333875890564731610435465528147958228489237053597798925340876873578086390451583445987269692123277271331740556849588584525357710147603850112156104814424086185311935542421287982831308639445525439973032976147761865438951106983231744952956146105687450566793005735569973616054699547551702256832403845588881814198824770087762849182215172942582399402180115655357737009548880387101264460606253340661521644631647727413673825285354895147659971398218633509962793804550587359132073741752019107937039245281557951091042731918449099238784177766073365588268724120811237426193296019131973924642788742018241671864714308050749402054508525737795151143602619623826435602898647812499253963463304136729911803473801959200305560371953478265136182116126931266716877630055854487794295344273454776304683581807169138218719251096140097166489704016312583055645744452232405013278365223278167369968991056256539035947056920292292717589551823829223225919010997454294600056118483919200239374580665883569321948107919976931485424319991269406755019518215875897692689609457519241370918416448379183850219432924510765233400653543535731351562407022883016070013220498539589364625585388938861415423892530950414654317605029493143115686694957534698029442272288717931926393480734369737320967334610906487567564540554161676943063123239909504841421425816858000774916571698208405522167893341871525546060455507047550459608774048816112327784741687350992086739418920602522219478613842121802321412720975670718894391152534886948152290105924326113356004767632085262542253613968999209559460476984455773003349085586417004325504301568428471742176384189160178015827216577440431846536937172179664776)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272653807186615750982030572290373031083087318449822391001171580098097859,766317930942236244042669371731430201584557263852319428,6277676490278799311197547005901349688603396380530637189829,287144239879220356423263423633149571787,28272909926673324326957814402797643959712695245475083398344438671702143692,231612120100762399234705715861215132356120349079019066791565489350752913502931,51426725808363923957460997431808036585989126369708669899027160,28272640309110522333615652727835965936748494405712588038874957655334367965,3451279660431228238523986706119120553352071921407933634950570410160863,19489294636438416189189831891096861234716420992604665013791167106209203115617042608867,421299990798270513594276178164111223295914453837613403524452758524,8544979007736087402497473005295323541148292978286783535242962327309206932598255242726065866454015]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 294018024186196969522241013200417452341217186546250665997611278830103975217382638727819239514857454492706462095405115146920731635200082047989051718190736314683132834125208344136110436411076405133546841829283365111806689084881415435617882023384296241759167248120766133605997731705073447404427647602639746924992214016169207251647857641236454677514923879027060220528522004904813484516266739127846505459313400845361012001956339323199667979549806313042554342204214311353131398695106934050106649027702090284101729666857093200670474912839085915014481383456686371514447218806104794431594539887763958991885266781134074016249310002687483255551307973214202684466213427118157909784718320347543529510055639903371065620933173493690931659014886152269334030785381972146571031626770591697294877446498789659180555837340198502281964025808954259049654187770392342701364301159222355439794777167311774077405687289466778111043776016106525998885602277556404782482621120809456405472539550724381464312512960181621837934995422829244607167192897753838368570400499658573928611927930503357655914181504316788600913524655364175247614877760070031795558290410064250809326511845903321654623034731199901586543727013080828559843692025143846978328617416468971732766750818037053728107688295615511134120343441308787555115530657847899359119128840320578509007276091510391391236566447132214969711179179599401279942760602818300560879583465855047657250411907754842986761783424643771647540753571508209295753493973077741796533096308847166997969228077227326012428896318218442394105287706069238569054008539067479898741850774973341133045909221448321740783959137445338919425789020345397794667541164668189139418762035642291423712030163321578789528987405400924719084991747957101205960262456540611528873300853728989641096263914250492382264769383148018993710679016770434190561555376644075514983149500882224014538019623770529671462885733090428634958737687734709586822175638209570998686674236232127588963736008527996493663992627808514566329636564153912987198528906741623218127559670381623841110385092701617174432806955953953697696732628051168424343579874441235823054482865166497989532343705160451456069136747026774643916364142203796923123077640325093350268278521263192112510601232111623704493565787035826853477122212620857689042969671935484650890396772269306959865498231545894119812935998062415085349218289680805892760468629267660596493843044139098101071621829675157436423783663269636062704882434862404909674550140109490166962243392825080127939058816046452057351446104772860871399767123605904674108467846738403236924397770318449598143746592266639446731950536730655015292056570891970971701792568212542852033837974844860636371096881243060680279490160260588597236144085585441280618575455521619448914835277468339323441250212711819468034144163857531650074159694758880)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51427510455061044281558520981902364770048538996282685412783135,1611772695421317111137172450790784971355179,2379064286674611351219461900768659818690969359448811647191304578394678113893921836,51426725808363923957330309729104308780725393350004879771218990,6277676490278799311197547006218264756512092960163699274799,51426725808363923957330305074128728501200998712694337132278835,3451189148238784635358821558688346539923938132126808814760805784269876,258751221531130746273274279094995818973705178677513107169276827868838335296565,3451189148238784635358821558688348533765931809500618152456997695304760,290413120931959393459406970308674606549582252257929729255010369475822811526202,766317930942236244042669312243817100659594284732691518,35340392484715925376301308836461660123576193629895185465275179700249736255,390840488100802891719205510990973529512306787645140754295578603253766604895296,766317930942236244044697909797404797118217964770735405,6277676490278799311197547736682182590239385786098744472880,73925427811179054347065971608870457024791898866538753641330172,35340392484715925376301317606720500106558668704206063838010108747893880318,421287737822117265059520490983304752565920778614428752316807951871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 84599434640269516275716239635179028901481937119033100266230836230346113509642014028622448146127570273266361718797724400732370853134688576302886365268828872187539248152563125700258630899906007766782330657039107969298798824222545878423724095184078265733587949907275576323252734673136804673961218634766269797477831263682325510307434423155771122137992432292270629440125135349699725946057338850715584378519162843314082564308279170688334596841371962016732385826641355084676466084744491917784695640564208371959477164936639904806282063624930852142302653708536900186670646317322782871209215022046198906702095189406619114858574816748205776882228660687155065652802248161472809186019524442745898768924831045145014134507677846513621576489881635974468302637149090878703220769435565623730914693463337666779468291379342003584692728135606944946686473531306991167569027770881010007727229896279620949929023101942655328405557437190006337145258185469867496457355659781105013656583129931258300382091078328708845080627330824115486122360236809790991989962075588948172804458135191360230147757847984389213546203308139109120736718319363453618136192756949460079209015162493710404825968614166784451069138209567892323090018416571013656865144384614483018276889166416774536543418964139907613019135786134598890577247210732429883050741715949017015836563988682528085371278421767974708888654780405293011114011906718410237969344092102508632389715764870291520762893663067932691334100335544905522042197199333029792092914793968540015772289659149181210635431128979249413399627060688386115057867845395242236386094418357151356159661245443674300493253038982069748770298379504316918985913727552001547344381560466729486277877604154252948664813409063006510831671129430336887619130437104330559699496712114216195810794992996242249710444367616173792337732357984956202769416646030248578817174373399180095025709504801203466835659081927099932835217409728286254496473235739531235396605424439220518270237805645953561598437380697091152448501819156745406811207430967469037074132278199980233404050257643802013488208138459129403412848090180372623955310058639747747295084818718505386649301477239447765503420503978581169118379881194982046646031811329897874137702372278737754207881031583087323000570957730936442907423757824620295067739804200975880017716739558496015376366998615210699726096354214814169893048689782006370603626236736501676478291774846440572029150614168075617680223352748151257387555208678812616580868405772057360119112316895448326172121195925290535263099307786031351088403080403415432015548300848227894409129284229030536102289106992991902547076065312008008463505063918667502642680862665161814249244608827275846887838593626409742828252851643758408822013483246741588377110565067176016492148859481184619530564807185933906246095469757791810603343690189164501218429711506068039431437383022264127098378977160352224642911153521643234239902740547183022951065520048255921546665066218319565510485040818507268781)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93544669304472197759114906279762631496582789248601]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 90 s19 13824 (Replay.Compact.unpack 90 13824 18038363561137076393238129548415840643830469297329019879922433647479356794293162496866627357863636210273376091862779696041585093692211563503886932708344588141643425661153003011087036158225559197458717737225651146771942376407091921327100252085841646714734440582191364032342452507549582602004100424003642182707493964825275269848839637045405622225692621025984119419399058987932073693786209069774320203568978679132888164272335667699305490873046058525122550048975695535922431481500605)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449656493622825146024499451928471893180416 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13913
  rw [show get s20 13913 = 115792089237316195430841143854647028449656493622825146024499451928471893180416 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449656493622825146024499451928471893180416 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449656493622825146024499451928471893180416 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449656493622825146024499451928471893180416 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449656493622825146024499451928471893180416 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
