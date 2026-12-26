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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 90718904295555))) (.fork (.fork (leaf 81923079708803) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 96217938927759))) (.fork (.fork (leaf 7600842271574514024582) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 28038955950083))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 87421443301523)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 101715094462613))) (.fork (.fork (leaf 119307280507029) (leaf 101715631349911)) (.fork (leaf 101715094462601) (.fork (leaf 119309428007063) (leaf 6789122479188201341064)))))) (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 18143888187405) (leaf 51129505521677)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 34636696870935)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 88521357582479))) (.fork (.fork (leaf 122606352326807) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122606218043535)))))) (.fork (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470673)))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773784)))) (.fork (.fork (.fork (leaf 1335331) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 25841275035683))) (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (.fork (leaf 101716705222821) (leaf 128105521160357)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716705222793) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019)))))) (.fork (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915728511147) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (.fork (leaf 8707655931444491223180) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61026049810447) (leaf 91277957943850287122169870)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 7084346957107568115856)) (.fork (leaf 8855301943827497320616) (.fork (leaf 63225878454323) (leaf 63225475784739)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)))))) (.fork (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 103915996881045) (leaf 9002839869819446395028))) (.fork (.fork (leaf 1499191) (leaf 135802505339063)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 105016045559987) (.fork (leaf 103916399648939) (leaf 103916399648923)))))) (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 103916399665325) (.fork (leaf 139100906021045) (leaf 139100906021037)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216607263) (leaf 96114251522628260181950494)))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759)))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 70922862583857)) (.fork (leaf 70922862583841) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 1613893) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 44535120453641)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076869)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)))) (.fork (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510599237829) (leaf 119311307415701))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287332377)) (.fork (leaf 103972048106303450790821912) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 104576584825608357357961242)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556701)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451415)))))) (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (.fork (leaf 70925010313305) (leaf 106390194929471084095537184)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (.fork (leaf 123710025212065) (leaf 123709890961617)) (.fork (leaf 123709890961569) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 125909316706469)) (.fork (leaf 130307766132933) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 61029808136231) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 57731273498665)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 61030076604459)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084186217)) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107185)))) (.fork (.fork (.fork (leaf 132507192074417) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629)))))) (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 136905775456473))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 136904835801273)))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139105067049149)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 2089087))) (.fork (.fork (leaf 70927023825007) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841393)))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3457315)))))) (.fork (.fork (.fork (.fork (leaf 3162407) (leaf 3227943)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3244331) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3244351)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3342681) (leaf 3359067))))) (.fork (.fork (.fork (leaf 3490139) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3211631) (leaf 3244399)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11678081070) (.fork (leaf 1695755) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 123154966773776)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 95668115193886) (leaf 10603847710)))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 30] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 24] (by decide)),⟨(m.upC 28 1 [29, 24, 20] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 0 [30, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 16 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 0 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 43 5 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81369497767950,151742536912911,310099059052560,362875617185809,327692318838802,362878838411283,433247582588948,433251877556245,112155823804439,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,393666775060509,464035519238174,94568470122527,367281180872736,376077273894945,376077810765858,499223113076771,499224186818596,27651248165,19596021798,23354118183,27649085480,57720213546,62015180843,53959954476,62015639597,57718050862,62013018159,178140481753137,195732667797554,230917039886387,160547220000820,195734815412277,178140479787062,230917037920311,459649822396472,477242008440889,512426380529722,442056560644155,477244156055612,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,24430153794,398961164933269543421546564,55572860997,58794086470,63089053767,55033827400,58794152009,63089512522,63086891083,34536232497912903700557,204530908565582,239715280654415,169343313154128,239718501879889,459650896138322,486040249208915,521224621297748,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,521223545458778,21745864796,25503961182,29798928480,21206896738,56109797476,59867893862,64162861160,55570829418,32174977212080062009451,490440443531372,477245765029997,490439906529390,472846644777071,490439904563312,543216462696561,208932176760946,490441517404275,486042931925108,490440980271221,490440978436214,481642737930359,34536448719079703908472,244119770468473,244119231500410,525629111111803,543221297156220,512434432610429,525628574109822,508035312357503,543222907768960,525628572143745,244120844341378,244120305373315,525630184984708,521231601340549,521231599505542,525629647851655,525629646016648,516831405510793,31947657354,33021399179,31410196620,31409672333,31408623758,33021464719,31947067536,31945494673,33020809362,33020285075,33019236500,26576785557,22281818262,66311590039,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,66309427358,67384742047,67384217760,60941766817,60940718242,56645750947,302267762492004626020765860,274909317206181,274909316681894,274909315633319,257312835670184,257312834621609,257308539654314,556419732115627,547622564827308,547622564303021,547622563254446,556418657849519,556418657325232,538822176313521,538822175264946,538817880297651,279307900653748,279307900129461,560817778692278,547623101763767,547623101239480,547623100190905,560817241297082,560817240772795,560817239724220,543220758712509,543216463745214,279309511921855,274910928015552,274910927491265,279308972953794,560818852565187,556420268134596,556420267086021,560818315169990,560818314645703,560818313597128,552017925607625,552013630640330,25962752060549764190503218990452940,33946116849130403926223,35421892403824187412690,295012731564574974149791956,164844231220559118622442062485594804449,1851340786573205404646491160354512563736803,33588581533914097254983533853282534,311907879299243541086212328,23909610725211147210985,2416152811,10469216492,36780085486,38390698224,40538181874,44833149172,3490025718,7248122104,11543089402,37853958396,38390829310,41612054784,45907022082,129756600832259,116561923903748,116561923379461,402469848453382,411265941475591,398071264547080,398071264022793,411266478346506,402469311058187,402469310533900,411265404080397,411265403556110,391704363136410020340699407,391706724319651455163306256,31289353326164871090449,33650536567599693697298,33650680691583862575379,394124871286943072905269524,33945864629959086248213,200133935993110,472847183614231,481643276636440,468448598135065,481643813507354,472846644646171,481642737668380,226526510551325,235322603573534,222127925072159,508035851194656,516831944216865,503637265715490,508035312226595,516831405248804,25962752060549764190503219527389478,25962752079892577304348280902127912,110874169641,37635807919851809476909,93181881081063554290827707446968378520659747344688,305892768649057683332469042,2079965361398734984301899256116,104431063349,111947714870,86177911096,110876397881,3050432971794649084212494340410,139587144321126226558567657786004550357399794487611,20203726429766389912307142815322433,295012141304800008190693698,114094936387,4209126706414113260082641113412,461828554846805744978694470,3783299521305050677263940030791,473913975381508598435877192,2476177510334555939557612818761,494455678061052546466845003,2535607095586705494856107430220,24339961177119318538449310005236046,23041778044314926414897535674814800,295012731600610359648588114,2060145022143449308805405741395,2476152119350389026210031046997,2476177510334592010144664064342,113021456727,116241895768,116243075417,301056917940763964056211803,2060145021258005580073207730524,291385511383846930658562398,36750364204313750999392,20771653705709708026163038458679649,228513546299462681098326371,461828554846805749273661797,295010370147117758516138343,278084965896596592349352297,31288614639056880046443,3268312835528038054057002471789,291386101679666085457367407,3060342529211794655077981491568,297423793991242605182685554,308311653576219430940381556,28042366043830084112758,229723062631056051436032375,102284431738,3773395991840173693419877044603,696981374102783336584288512231770890441084,30551231273664879989119,15416443854579744614076152982016384,2525669716493522697844599492993,110337495426,478750269027835068952154499,102285480325,696981373615926277934134157719443315626374,295004909280271238586569096,301050571450086497807700361,308304126367774272855937418,2525627403204806843238224007563,2198811231504886504404969623948,113022505357,2535609513438380717716632736142,37783417958417406103952,309521760131528172886528401,170161387127468202615645079795671437722,470287788290532664729211292,105505984925,20771653705709708188292620749050272,67797605706495997883648211980384342436,309522645683378482124132773,17039446328262478590200378983655940997654909350,3773371812585659403319760785833,2416744297419774144189433156010,309522645683402684265075115,20771653687573164220604610439745965,27009186215327559356846,309521760167618551144026543,170161387157184808187556202357419348407,309522645521242297663721916,111948763581,301056475002715806500065728,309522645683343297752043969,309522645611327497235796419,309522645665370692764242372,20771653708129330841086737917317573,309522645683343295872209350,20771653702081897369456455469699533,37783526058004213338575,20771653682737313368193502722331094,111950074327,102284038616,309522645737421677652578779,3525801946881099906468214346204,20771653668229170118764887961440733,25475964356764217491936660864537055,82956292576,37634727005355653272033,114095002082,295012731672674566863458787,308303240906033340366393829,2357267556681259363553881133542,1881880445346907620353327534567,2535609513438380739706865816040,2525695103050705262467712061930,2466266734841771506305476989420,165507466301828424719526007485348647405,302259054529800367040696814,2535609513438380752900200042992,20771713129248264249400481673581043,297430878405763610013012468,3050428136091370625695795515893,3773381483992360453135567819254,309522645611285703714247159,309522645665335495506235898,2535609513438380695726400180731,2535609513438380695724521132540,37783526084398935413246,24339961177118580650671964993720831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21375842754765431541391948490837802381204349761251943415239651684097534287180646310689290812460968059953201008478471034984794329875557675725225089378207417741686802728807552530962301558343907866078289381881974541612942482643525307397152240246186573496521009258045103370386482298573426508176841950533812513566182322103315628347372583669643735486488188952574226724019552238592259459755647650279515868433255746471056593522512507628280177674150284444930233391561762447829504221717094438472197962394873093005867048410875662868437726308525401453783944444117899932360509473320268145534103208794171176892732619339026928525229715431093889296047194378268743649660727603650611595705513970154655620303949120490450594440663513269496648839440009913577873106778699921511782517630584725426672394410785998751193009647515523007113803552021200086925978472298108776413959809880451656136722333865704829666517750987064162391819155502303167554331224415980729652263016790162394584041008438317303419730269760304225526524895439736431044840412792867682455100088702532057760538584657069982122259363576182276345536993650406641174859487904285364773306596553027834847806571818806649371818799607977016337697109264705772905540947679764291342788069409598936297005633205683925074714492516029680687468227361235886346651613220670158997846083530724791631349074519905065930408455781720317171986484814344493008003871400943187726399490118514851745321243512941341788285629628783068286492161910971029063396366526913530208173716915472470760350601951266266318515062263482207440077935172784104963370168717775796760584759826077283210268067515077016361047165039045009614397826120989095443155329657322040933258369470949728645859666043995929978388358246533162100672313298339210967761130711936367723898120774426668754497593005204820571016929688408156970991797673634862928656934568646609829601312762403756666427646495750979975656704085462048407247724715344765339793346532253220015304847696056483206799481244434573852330411331182963274659175851483624451016071925080840498720653653363116274807606225467138793016124020343215670599613494082110075610880910635081674319877019644947929494402171489567298217184341227606641379788407945814993905494285022334069453272334770655802771187012041999662222917390948607328265931956035922150044247607247047207156926158698191734142084757818366084618659754552070648311360176393243525089847160381912572597187662924621961416440865703073934933627367573690926298184700076943670873348466562158976415977167787308175467797453476672509343591608942491058302168320950011836561305639310770374521263234244937674384346929721505573968731746542578042464128923377170582148536287199372885006277033890738327088496417975681664007208813729329078386812700061771902196782802220275503433903422938523606219442869900204259831667245061990666053902307537678427137455150851997569394348605537202131420807311861447192023959530357212337019026217788080447735560699723675890920630668525351195820003435306380731274507896083743249490411932933717947032531557746610881067649071919981972483028487259455780621979749629096179532337345995902550863733827544316340566693302833805650330361986461490589745905196638941899594690556050608873225486858930518110878398352753721307526959521094372248434583349566461935419187523719533387477709208772241105590980723382839572798178257273684020979767272432560537214180978160875035435466183917771058170663040459131179960196959582219254270271547337748273407893868063221577351646131677065676480925354541291089439881524839903334703802504223419699487178645111193152102758935745753048813263209665634313674260578098853251434702521723830299660147516383708787018160394798555979141343534294786783513275696591228602816372478565208946211148915931117917201413754377464314592491493191511226894564974340406222415041137505185643085015530762003826139458503784315867944080468651144057549216494459706959406082972036080096765815401072122999351490301859018021625044547351072658254738710823290998100038878878410050853222194602370783857548806403568167730104660690718287199646339773324366531607650480832518480005086857107957008870353297088467914339425732438864030807668095958575293653117884046620773242406498701251180349300164356930009099741949239978120203401268298386685318773844186207620085192789457507213629510146350484960235753475579838466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436495720376259463441191571968,36749283289814641971716,309522645611292299977789959,308303240906033336071000584,37634654943360616010250,1822452069906183584195434549771,114094805516,2535609513438380711117683921421,309522645683349892941976078,2535609513881156618677163889170,2525669716050800840075570254356,309521760131528172617110038,696981374102783336584288512231770889916952,37192671561568915329562,3763492480381408740881655829019,302266581756288516842918428,37192960000856571286047,37488324078818037895716,309522645611314291016176167,304685908918637764114682409,33650104160455031427627,3525793483219698919142050632236,25962752060549764298607202233389614,36602664210315653419568,29856974740725743986936139547644465,29856974740725743986936144111047218,30830530399284500837764638853993011,2357267558304590876233798455860,3179170265135377921183987667513,308312391481982579375968826,301058836456188620449813053,84416119848346442007584596206913098306,20203330220038257389592179005887052,4594126867935236688,24989077542822864908519858592584273,3773395991840173693417729036882,70456386216624323759461067773664432774,30551177281039104840328,309521760131547963826410129,111946928791,86177125016,372358007887384040822149792,43204940494870398008804077117526119074,353934872533978300488123161896154944901795,2535602259293131199580342620836,2050258427971232285393815507632,115170382523,2773248033166826051060619678421,51427436940173509233151416467045806600229528528609843669275457,297423351269384840449135434,461828554846790351815906124,3050356800613450082208637424481,51428221577890432568246895940723707558531541323040401673589654,30830520495764186554687255288386456,138854074883808606596056660555745711186356514755487,479948568225676996370371494,76740610108222740203634316989575537310376981457104264063914938,301058541254246842370397117,250275687080299874030621631,231607039579589137262756460177758000954292410028195135316362178276056038806494,3451213831409795271886371858248446397645157723420262024292020524061677,309515561052550556100367345,25962752021863695313045904451179515,30912264156056643555671388592280574,2069054380256953759354901001103762653615103]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3024394690984438137022157673685810876647933323883814637828697583825560017838591669608084739008252533783850654454825733997240421307409845951900072388184834966545669372144814343802532396845532065091279160414483336621867659950806046406666725258375952308122253331947584955177782117255118508497430222500061792362352458936666390956936858329459729925942954834154505356728562766302198546543857162974984945329648348127130147739216592288825663236605249321040677866987574420626955296049134582861885757355763893768116776783939809505183491447991234840991348660333246564292950076769193460945612850128438749132586974630081059641054133392322502677150403657303590152207438065460581237238852852628932039901040959170104157866763618237245728169616661542016574190738020660776167071438257273985297355294966037703852608759911568945709739826403217817777434920603869876743272169439580704550764273905963106452192164285148772357127729401950071052964217903388570375317458800620916445067512024749033528814205422387083006166292237645833349377966918000562453037657790613553862935610229810818604550807162783555382154413790017256558978968651527645764702298592298630296949943281589529288899214231452365202402566811447026047962807563907821892495543709555452299064441110150975789281919116536382928151252538743290235391764704047970929463229237648543756064264876565914091341559094097400083447803805203382002002670552340735071194743236775414155606539386236140441746810407892299725338527439799872058195617246107465732100971309747235928621121977212094598360362395623615567412210156047563099717807433419349549851141639407343672347911064189489032599804513230200466347721956426682369593700582594191661961848446788954160292347391649072173716638223250863394086104636283137307608034109230786090078789375352655763706717570766492263669301282487961807030492792112363714185409376227309653428581182181839717437190004864562923847004464992600685386416015097178174347180556574567422156598736303212917080801754347796186442747754674623111627664576692507258271232732024606373920817682833284411174424949320397022725719096489279069821291724287593509863334334521014134674455072814297775579877367842120152174113173891709986468039988621098756827910049430416490391708680136361888377752740802397989161215941316487421933327526179061435635672159288399938340784077524654393469730531680172839937736411505532503858675825968554062972003566353841900088648769418322576822296093557572931584833879728083744270298152469423203943330189173046776229429782507509696190145657092849030346441470083302759555187695349791240473116663596370026092269590930586883661141545540819023890394466349765797107068287730851746773421001940902810686910757228520919828208518378506708228839893355809321753521115299484057197796762384075145692417243385830191444835745359241358134603353508457484377996206710529443010899437522808110856255611691000662466544659613819185043624035731614040421261245934347194617549114476832058501109569080183350368222021800830527986879379397012589391883317004997735976476177313329241615728496514572370466815538009836654622338804084385777658662432750022537911888740616650)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [297423793991242607867565098,24989077512599129068293976579413035,70457359891139638563532955323616924725,696975387951878086046353748768250269406338,3060266366442401038075685770371,631607277945756658586032111525664624612484,115168023734,116242683065,1938453072505124126963317885607733932201147,4248764971648702732978275488959,22716853402797709424417319644861633,3783299521304960605267365434563,114097165508,115168154821,2535602259293131190784249074886,27585315141253940271372237661836488,28558900523671824005096054492927180,3763492480676610742045980366029,2436495720376259463445486867662,115169989839,4248750463800889492696113747152,3367345621852282965716307154129,25962752021863695313052498836362450,28883270503974387380156560709915860,4119990187291991602618944328917,2931643918988356115240303334614,766323411707191597816184633342233579991889757216871639,25962752060549764298616000473765082,102821303515,3763492480381408725488492254429,25962752096817538850997489246409951,111947453664,3179160593728676871368181159138,298640689452888005488022755,113021064420,86177518821,3763492480381408776077034001643,36749337333016075900142,257527470516024240295744751,4209121870120538982411681273072,2476177510334501825987165656305,309522350517430315079472370,113020540147,110873253108,461828554846790343225611509,2416716485041508486718147040502,1822468994867658184605565195511,696967412583903376551116235834102146798841,372366714822651027402134778,372367305118461386107786491,36749283289818937464062,231611346997318608388455587757340867362513993621016915711843261384291561411842,305893801864919384413312260,3451289533056641495266261233274855505950335908274260393556744506086663,34831632655246777521417,696981373615926283982748220930853237167371,111949288716,3624823851101936661010415195405,285340734711801393967174927,696981374102783355927101626065837685216529,189424401348636873194902144500269454615,32470161148251430589723,2228553225847625515833628431645,696973397761173752458366480077895551161632,299847252287594820502066467,37192743583977506772261,26043881735241000870702729293337900,85080896283817780883480220993607144749,114096772398,23909826915584906827057,297423793991242611088889138,302267467254038449236809012,295011108088938300936131893,33649779844097590302007,35420667275173707650361,36601258895891119215931,20284846164662158320711406885868862,23909718829193849738560,34684040540910610683205,33059484033738884519239,272041074722333990310548808,3773371812585659403318149387593,32321614270791040505163,24339961183164980600127593654916428,696970071039894946381681397786508253992269,37191554706249824998735,3763492480676610709047746139472,301058836672403184003355985,32026394321216353146195,165508845783011474051887919428822177108,37486702611429177890134,470287197922664710911759704,459410703171527897864082778,25962752021863695313052498836493659,304684728561435151883965788,5709671416650001142840272022768066078206072157,25962752094399687247816819125556575,3451282950234845045740623424959961602448641046081493762805115091064160,28558900523671824005096054224491873,3451291176552575303999028605513742091623018817728942932477225684866403,3451291179766843771252462288589196007899601666136162964388649985021284,3451291179766843759265956476204432838140713315005224212476312008168805,3451291179565853904090313420653018908835895964955259339123688215582054,3451268142502051407205723251084463105928826206653140469005601335055719,1043089252487450515059187687945793672823146676717552256822694127048213058172473963889459893608,421299188677877386597151152187153024504470806480543554978255377769,421300393881410580839857808658722280376422698132788892072881853802,421295371390864625918057422813976483907926567297739064332329588075,3451268139488429498184654081394046947416250796047700261618414370329964,3451241811214865812642120900886851441803051985603009051728701434008941,3451269786801282547683767776229478601102391245405667872580413462320494,3451282950837741117332105015982939059906431107292592941219320251192687,3451291176552575315979688411349181651007166644162723459443564013852016,28272909951363928014548271522740151778537078182084770967903800200388318577,3451241808402380914283559014032497039573506119217771715572578646922610,3451251683036883541190347865902869678524919525213715260586853359588723,28272909926677743455619383933808456523292243695763231254899842700507256180,231611678281139959911144413810938685504369167258335857080839165329738067514741,28272963859735917684490751100171406509017861011934483376593764755962598778,28272909920095524359079027391404137047800893382314899483582821452982687099,28272909900345251385292601667631060134516070436260515643229512117848544636,28272909944782110603455176081154792037699971852997680702310610382590219645,231611678119347365397548635597476784533563318054440577642235782674241727403390,28272909951363928235203683068386670556202277569054056175724176083195434367,3451282952444581016025965887604045963430551090817257420539715260421504,3451269786800914682903445975869544367840595462496575037190149640197507,3451282950234845108597982058740209296168135734580564396383963838322053,3763492480381408751883483223431,30108185147923100734856,32173968282603196323209,33945143970446965806474,34535439789602838222219,31583672463447323907468,25385530408289024742797,36750039967126250624398,406215605132538870822868367,340930363831959589640279440,360275538129070279925765521,442483380261475680100226450,319167042135229309839873427,355439244482743809409619348,28272909956299839011161560227247583606141535240194838485124449685721748886,272040779628476411782600087,253902021312832249476519320,379621450313938522672108953,308303240906033340366493082,279289906697023172663088539,297423793973223807016080797,3763491271455336935668464653726,3763492480381408787059264886175,3763491271455481050856539723168,2476177509596668168808595821985,680645825512462633388560897749691210175906,493257378863210619048629667,4090301392622498481251604567461,4209114615680069486109910996391,4248757717651027156438692468137,113023030698,475112864947218479671547308,475123491568991181428037038,106577565103,106578548144,106579531185,421296174957978442650025095486662789020971154541276167130942707122,421296174957978442650025095486662788941742992027011829537398756787,421296174957978442650025095486662788803093707627049238748696843700,421296174957978442650025095486663356938343577102331079853171709365,421296174957978442650025095486662788882321870141313576342240794038,421296174957978442650025095486662788902128910769879660740626781623,421296174957978442650025095486664005975450893955784646165212861880,421296174957978442650025095486662788822900748255615323147082831289,3451258265255759402189005582226742896968921121332613946639532166124986,3451258265255759402189005582226753530792887400659597195119211964175803,3451258267264775272432857840255511558047247237769522070884749509825980,3451258265255955597537196870497656541306187535592327815866462044591549,3451291178561125229747943646295634274313278289678889078364889760568766,3451258265255759402189005582226741566767369675441460862483003555190207,3451258266461306250303362702484530511876665931672717295534836393350592,3451268141497322732863353476727078471406149100583477953076574324430273,421298987491916662904259120664128287379173450396620906771587700162,3451287887552010587335859336357269159612248517166529245120764677363139,3451258265255759402189005582226741567416406782758314316049315596604868,30255578934535570724293,34682797512225863112134,51426725808363923957428331656732596299482318315324358301488585,309522645737428285192541643,28272923426401953587403190900964014139306204893754595002505405974499464655,2416677798529620899475105158609,276876482852898319552910802,295012731564541987458782675,19797969280834683930549271726265812,35420883269812655396310,272040779628483008852366807,3451189148238784635365399877304526072489941348988223278812855761016283,166173459780896683451945461498086233565,291385954105665107338073566,421295371390864625918057422813977376551826574885464646393632036322,35569448322215824233956,285340734711818994744169957,3451222058932581877916581830158631708723390253002001592756025164731879,3819512132756706793,15543204031988363816607770690926737000242313008413488358724125571729652224070303782381,2525695107773648276458404779502,2416739461273719756116578145775,34240472021809630516721,3451269787604751581785884327015216353765684042627720865292114553902579,421296174614663522535611494171281751146042642498064121019136644596,20447046011897116604632826269275638,308312981777792936201655799,1897349295007214056331920395821030550376186039202545840760758118069629855220635128,3486308759976618438091416278521,256314706512447436019897850,183777976401605026627982843,231611126141432219679123811802038032648705119598755214288707321854629369517567]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 306317355760459046234088304169177670790436626098373757906975063776697980371310332220580447205287714125760745742912456524661174829597285652411879770765651171580952558792130843171469060652541852327459654867937111279870175548118577513652959656679734938135966911243225467145365610922759518587376464770442956679659583262727345643719505832125081139926851963751113697341007213129245747016492508241634842621683367054823275807855618173723347124463055446278367153043211679815049044761706192010040554412738616068598857025027069836516310026531087816982394429460667077457838689077958852206234099864691669564005131336001325702423232976525996502213331015238764536015094814123003375244236650081987060725970601634979836154555886672999997929578941481604120170792209814618089083677769819375034594037317073453096259433990103862489666703860919309937493760639721748141364290247216763437041389498592761777200403319133638124734132784050198806490691387074517170408384216976405543580397816511796986499364327276401916365340149428093895969486098452150560150789519305618443981897932069906675712318791416564560300437247680318539517175564343722436546690653372717663825849097517789203320688025858316237522113194166247166900627922989005420437919285811206571099592036079103762693024160362381398813960515562232131122672430216165137776821894047861267165864046090872021012946910060185017759642501830180532589472429661825321918596886300190604000261827579833002309992101595509561602748554256324444915561753668836375846593930283056494136984890320697501472467763886901306794153111432553541045784208381016824642426622251334877244594812725603112341582896837935937298129100757130844937428155327484403283400694677373667990656467804990567643729629151901524605422198674147897395447896366834578036334416109134598469211094005407953159829639775115728196867861725325424180316354088026322755827546994239788046512564377058538903934751709693853999586537012702905123119828558991926054937274807191731550240543285932261647426752972524474630628548682765076766437760684657609193951073091495695237403431037963951091321761336891891298547715884836397932007313412602014673544576299712308971021816404482998203318568879044399009606145459557999686715896112923330563753262918962569931573544202662008599476914681806340611436630897851643363593709390158580666841847490951532637055195683062458076529151439485881379474206171367374754340659921834143812184685878727460482379063861993652408986921841849968692575103888467469814348323785170374510395705127516098754752744333734391153423498010195135618350295578550429023243075283553879381783338498622405922531176654888110783432341595851533506668947872887850895503221665276572163835452070871635424004119451629344498524188868019090496862652230368344365395959264494430878334935400015870575778572806894577517417758190189733417358982632362491639534809856554142587448304062660598563624182590229319767783318393474981297555672957675804887345685251387830180615532560643557080147462435461552250044770333717308292984989745405734180754852034742914232787982412840808212825591219210274677392443916900939276943460064873098765329101304080131620122056409292696433997842545319845911220321956366964491827410012016321471579100891352420930575348868761736332881451548835664362375646959531951007938290304411939760128315818944010317521229443099380506008104054283077272698453272106194028145328254340169508604328825949340699213409079847042762471903773431344979622414280493824385587606714314629016423115753514925615325114818396202858810056519313628833076390792944336926826670255841692580003693447232212077312168746948307093947632283178449850793739280047700669866205184797986239119548428279509277718632647657046085785503667737421923154777498472419826834869390410012)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451269787604751581785884327015216353197687442042645546041798780950017,167502525477800362327216208234809529860,231610021605867615746807689542926087763706716475483681182444736920697059579398,302267467019816075650635272,27156778182317086840330,1881891329073773311748234581516,80271873549,231610021363185309610830126446285539703851444232373949949484730780378727355918,421300393979502268076687710350362414690288577360602175092831458832,308312391481982578569745937,127330231016534486701560997063695075334348305695243939240824507565812323280096285437105683,2436525944407211570107343934996,34978161647371867461141,295012731564508993519982102,696981374102476294813105850433238800832027,3451282950235041279999834305528835870512197123767858092013002731460125,411048357058066173695497760,290175256011325970941253154,15543196621294210916583673811371959585196494623911261084143299247714313349785577231910,696981374102783355927101626065837685741095,277154422952952319775224271699651991083,91546621485,299834856075418936533095982,2069153403604909313644324564816465576990255,2971262836539134610507591456304,3763492480676610673863373526577,102285612597,83086161804701564202666733377900811834,277153449228916991009379161167478527549,31583672470044662273598,24339961177118137820708011818653248,2416730997464582686614689027649,24989077562165678022353925388539458,4159633292952730481638818846275,2436545287220307378776486647364,2535592584787124932813792482885,279289906678997778231400007,3451241811214939372428082463552052642460355200443822751206566246913608,392916535835196397548017225,163513705180270131314024230653755332170,297423793973217209137469003,3921925832277013384419533461069,30992789678531565876379088396981838,32173968282603196487247,5174273840196140618334971227265175119138002513,82955900498,61149356139072222536005628373580256852,277153449228916991009307096971806905944,34535493832798366832217,36306615475246240863835,82955769436,4120066356702321179143462590045,3060328026086924428792954492510,305890702469599640033039967,3060328028448395935792596391521,37783526057994817869411,2535605884888971500864774477412,2535591377779136125314677610085,3050424501049698372588841571943,2535588958451757370159563675240,3763492480381246525530747344489,304682955637978972663486059,2069121502376488532258625379062502541661806,3451256621960987091125613598345102862865974299348548471659846433674864,28272653800602990411974535816823104243332222051446205441114391711088285298,295011108088942715088803443,3451241811214865746791606913852915900911486665429898964186356159256180,295012731672674566862411382,32911838036754411624056,2228535091959916952035344520825,2337507670653596706381431477883,696981374102783328122250460749541778822787,295010370201160965587342980,265995560126495510560413319,1388516896887678726222996641882120607733388,1350403942564537833399225782042702287705741,2931643918988356115240302417550,28272882978252621215061017168600166252816903724072447709522187720571393680,1361255759516408360197053730528824851633810,3451189148238784635361015238588068154239950662962868713229928807437974,36455018197933184128664,28272802088538789489690562738489975662501903496498304411942843994092770969,51428074437366421970140669302093746167631805966669904742356635,1897355631142237424306230205098075508889950276705003680010515319698400426500986526,25962752096817538851017280992876192,2436495720228595419067758450337,277154422952952319775224271699652515491,2436525944407193544710496949924,32764840562511371802278,297428959638095568348845737,2357267556533577324573147829930,309522645611320887280113323,302263776968369420979115693,295010370201167567220512430,34978918342278345529008,23041728512206245164304390127392434,25962752060549764262578405214033588,231610242556067740248254324789350768541414186496853515227523189311761430779575,27156489905753658496698,4120019202840044132796371834555,3060342529211758617482721498812,1897358345350518378862136266934688036199784539818764924576113325350235535504742077,231611788709083154867799031257797400621823250803339657258190252239262330033857,168822178809387606603971444087015478979,1897351107351103057571928772479822724531872576249543348452842006791852928497784516,33208084954392925542088,3763492480381156550297638573769,1897345678823412162722442866388613376824396627818042075250923041369766144353670860,34535439789602837731021,2416720116099134423836301366990,79734544079,285340734711810198651147984,259947093583189105867265746,1897358344135689680674632050180592147312746478760341108700127473282354429161281235,2436561009897618968197820126933,276876482852898333780481750,24015403004543931401038843736168151,275668145689535280325760728,29856974740725743986936139279144665,304684728399065841694840540,3060389683074035663829812254429,1611747450475625213286473300916752916551393,28272909931617270136415987667040005249887434890591167982413925027119273700,301058541308287839143499494,28883300220580402643788181124978407,309522350427382521721100008,309522645377118313494845161,1361292982525234388692270779564035243087596,93547390322096707022329655728941594799471171704562,34536448719079704205043,691536856231969060364920366684918390986485,307098446706524521676904183,307090477604956506113709817,231611678348552996038503154481377030997543562949314816143484638649034333918972,36602375944750834128638,28272802103349535807179360199241973266139117838999429354104089335823243008,28272909951365735231336848658312948383714152694287781674507557576555534083,4143813095423579908,461828407020607583086941957,273244834714925284021344006,3763492480676610735434146158343,3050424501049698372593137063689,24988522910625383073479552463050506,309522645611314290210871051,3451241811214865803662654841125783912359612373394166178962651889964812,3050424501049698372587767830287,18243686561005654557808087485114705637470836500,1065681701128784267321395332142932783121537472054204187,388084079850297963568535324,85080734004727866412416634278225385246,696981372966780223431342817348940668376864,24989077562165678022353925388408609,3423140386208716581,309521759915285021760067367,15543196621294652668816122306934500664356805143912338664981691609104784599640682960682,231611678362008281179435501381612204857953321015755969754602803055078660806448,3451251684643919665163953558331766705075819747523669853673465945429809,3451282952444777241305710708411836086457331329602547534305932837033779,309521759573011450078992180,222466703393909317098968886,28272909933260364286670805223736983775659022115171233311099469262123603767,23204334450932379557535878146889529,24340010752750362402902629859858235,74445774203715787254945616538280204092,421299791377735670955334382114577786665180948705932126752781276990,2535609513438380730910772795199,1897368297227308282482291118214453887710592288918627568614500150516788735928866625,32617663014660034664258,35273309543754053523267,3763492480676610709049088317252,3763492480381408725489834432325,24339485793635942417321298967959366,696975391846130435672271264922239427549000,20771653705709708188323414859716426,2227012519653604516969650643044061765900107,28272963854800810794402770748959161156991890717575907004950218275103348556,28272909933260364801598287151664702110523186415995042744023175060289132365,309521760167585557207357262,2357317124706043034587751716687,33059303711606328694609,1897361059227111058558031888993363190516516388888795099019008363841520569450141524,301058836456188616423282517,231610794790196186925395219474159381024025822173303830296192658864732606732122,549939509884731427354822205739844720662365,577178715886279451109385750502753301632863,85080896432393560500852723380489983840,3763491271455481086042254514019,37634781048553328580452,170161873994446090742926733858180765544,3050435381382074904257051629417,36749337333015270102890,3451291176552575303999028605513742091460749637379415286043448481585003,29856974740725743914871948171450220,421296174786338942073045543350527921980136525975977385446379263853,3451189148238784635361015104778146463659495766211717016489080218621807,3763492480381156539303864473456,308303093296051953671116657,2535609513438380704522493204338,2387032521352242679496432883572,2416735833167915194939288622966,20528215254729396253992505972135799,2535609513438380717724418381688,70000234375194425419612668075723991671004067872888389273821899263182571664089236527431162095731644287,2535607094700991517154474825600,1897368297116812964099016293081735177943993237966513542553117238371079487719643012,309521760131583148199024519,1747775317402065271117677949745274446714767,85075865751010491825319086883372406673,2476167837747515529981718927250,213350505431241029109996422274021988243,4120019202840080170391631828884,3050406367162404153156858976149,1897362869031346128745509854896589830786127616709015887640371121247980350920890262,1897362869031346128745509854896589830741449903061764351141483888790618911829563287,3050387024349290319090063021976,2535609513438380717715827431321,20771713134087214659384079620970397,15543241090886109706253923729535061965266290307857272298740763861640505318735149438885,3050387024349290319090063153063,11151712112846314364934975364545932863846324138,2476177510334501924960393041835,37635789863667294771119,1897340249191954157198749011769569717255036034436079187503058556075113308710934449,573444107519336265899207583084371161070367364350979066817179867696306286126614233009675053245393118304197,127330170330368210014019231722949100146967388203373672699937063426917557596317638739269610,8544983081806279260999283121045332275085858384024771375684109447285878356259106968121119725099007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 72267670771288319059464244393524382755149314359927045924840863537914654745221230274049460418338824893903302551018223596405938431029659041484733684505344985387013126564523048569997724164180377984189374123799043912933597778498819687157607238068393553152403073348950473185641069408346758987193554665750461838335334937734062084823745739762664705179243386321586587756742830986594237805266372642582357513857892372868016465488379139415060766664011840122914689835449644619812273637855767148483730480757869844255642363214634219758657957204997621221159510005050718486370385650042973326040816902829537669727112670992145880422013239933871738993884858654368806939458681124457176325810760270336572842135856363772051713097764178318146281780944740881893230271329458971819256165741255516540602519570290066696599858827033402330309763277508106596867971428439147675549115582341652594163630021756715662569257817916499220539881106272828363160176312797941805202560074283286804425042679360024898818713043018843625079444113213637451131363156045052758152231841981079623392963102807764319333201136012056410637126597224373084512794136364922248467460811307626800680072308424614935219733490895468895810702717490878349899814392872946076645574945615680001810183574978934411707138665655598750669899248298131501876938301656766142501790911510780597415186783364333537963024513522881926937826204235138973400909516671513705466038199159270412120027666934216225102315531121715073286072887492627709964352282568645788763953894418587971638154884043740763810108604659634463149039172442054333414003886432550492955320768928865455542851321435494211616755587867094259835866098095907999350283383860279621468969339493063258361134876910112516861621236922010218896599148811533790515423161648316394042610184792061173714609295237810705372754958607683265041328335732874210298438945325329739566132204521115008176186727954520038257171031790784910585317102538583843737860444780258077215031670504262348658004281047020118043887241729317069509675110094826430322394687866174833398780912757478219084629647211608383178453487898030372308050574405454811667572564559605570383613599712432945322103268949635625555317843959743763250878694867036558212516996394690993909689358783351309325080469319710513667202211119585256762590286863685618057569807684662379502680548531418877966021981341034350604012917209923469996110027286805402374492845469403759462424269105133776034675498306998135838917302396587545156606843331525994992481804985401516047259156808352306071028489562098996289302598104383979443548933022859294849704980770867092142348759705218721439593324336367172149839211565032868411578159662243775427188630823645602987060659002078197771926987815999409654631044875722689719524213092775736668631181041409762172223360403188262564801792222300026050206700263335909671739147252422233845759739349288746102606360211014573931136685934718808741685628842474137099330328430733901630661415621835127859032812396316132885171278950096934285794025277772475272928983302496444173532188070776603451944987185840554315757601207650504840565966578175748110029572558533059410756524352601021089363007362226326906449404092610814101660232402156397552087953867825362453220243763419214220012650488336351899025199664388579255291048084763459245061870749065725911621330613499377014833726009890305778297785652123115333185892534317141780968246243882523408804076416367076362313224660149345414734592763336122366955937236289528685718231177068328425069306373164026835782731733362499123977726479287609882844385634312798601188767297088809164078157654616632258213944975105065699575243171427800887640062985336010522632446943145002561916782641403530175219656025058859118112408896381264574822220394251972903679314795058894)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [43204940494870398008804077116720977998,421299992196062092769480767891902026883387319796170230034772957400,36306507388855183972570,3451282953449383318997966564914241228238481087360798536201913236363485,25962742118343085810029934066702559,25962742157029449907461019797461216,421299992196062092769480767891902027150782368281812369412983789794,46407003683759555127834751856505189446546931751145,23041728506159402168703226862934251,1897362868810328467861632884269295430080290191307710632486486769482820415881386221,309521760131563365848553710,166173459731331928607828339608989145329,2436557382677474330519436204274,2436557382677474330521583982835,2476144864466783296991169681652,631625224633317973171051548812345892018421,13203380631230153812631440553786947424513825014,10681141232232407127149178219058419678929386244663539112247864782225407697952982442276677829433602,1897349296774303785313881924452643228040378706445199698686422294152970735683377473,2436525944407193544708613970243,32800549929483823598080369395832911653571163130624873705158453449552828777,421299992196062101538624407240207108103288996786196342355476257183,256314705953921914972576160,170161711646017026962641094294803847586,127330109592315314563381227723529553781191132722533669726876453296940797366192745086720488,4697651889053660536893991470643516878745497843186606146844282789051779658932307216042862704745781552759970300,127330109533025241745537795879308879607711261233582985045111585686117092048859185353071103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 20509108469263173871929440188678741678675362329443645717420125000892039687305662427965808161923913295898327957246250457419808569397052793706978315633962746436343279197098020546331479757621835080690544951919671511711298557543061177031636025625358932452416619768402638972659796149258683483306477401318875989287644277697750780387990870552398236274271185204364312297473015015109674154264924125468461865860281581085676408724164901227117999854697643338456870463475608161961669564437060292371128928536420851938904697378042190101611180165151341280139282424998129916287161773926952143724987974026365862144323153750529353207693857139460760894367435273855104809877642095731363583193029767926588154948930043604308774564579553964070417269829920034149661563465741876021702736771741131508154969227317099065545265003929903936686754470386537700674293016869534013475965515288144022796867492104466226272342807354772030283269741780892762218876609595056244455085885320306501319379283978122487447038140829059823515240747148259363953934535329044492175503099233368738801017772108928097293134780256628834232105320508685667433484397384579018570238325111283244894688063233847284963747893634871983135889702727900375410975511389017305513638354708173207795754419798517387866285695924636226490379099202471100685429369085126415378507261497520111973712976390292705859400539133984682148903380373587577436113472349998699416949362542781179697655046456880471936621115020140347519434111348685086668664252098231145247614580841991118139957972558429438709162321794374375787537231559834696108561041526277766369134058302986763650336596977139231735413675868457590932454183616476093859033866761027749711659438621135101360875010832886861156146545591105230798871021776295316481613579112368452792012374900995570555978776150595486093751668776281312302346751390013137412672032490881347830882879389340641802517885803947937669638250144697914081119314983988294266945520719566151288269327944866082393086240139923092894182131379497929998191864841958784317674671358341497672734780475914351132273767294196800461420845995985373632242663303393524483531253472973385991330661836958825966129068499561780469615204950287839482194804682823388056307430316797673493413391475420826405885220079834473902857161755543009015891823043731334293422262358355138614368738709507771033423731050811710352848532452762445364411366198326509896587800142907814417316220280673614467983338838968528398347260104773245147652887549834970181239743119200501247736684357202483626603627898892146305761361494913652267082252595582892974574457674510467040276555125947911083472613862286451537686128096886920006593790552158835690194715949262068881369754452517656794290385437290429036586646919962585861737267879159028329983053253153346330598565899993643619838127492981846336286238460720123876686704880017322981299205743096546461584)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [691496974361542933617600164196860528728593,2535592584787088910602568505883,24339961183164980600127596876306988,297423794045288006176938547,51428221703620860933774507799304446633776819484785353658637048,579285906007988436431581652728403278976458865303760303301979675394,2476149696628070683185024572164,28272909954657346947745857863931537270966230103730311999440024411474664200,3451282953046373615997313062553134105896998674095158398748643474447118,302264220284781517201021711,2535609513438380704521687898896,10225109599637741990550980380364518357369782053277582629663,28272653807184406039483783398029891670247552695788994234653276567625440032,238184952586128548187151137,2535609513438434760911355878178,2228552017806835285575988615971,2228552017806835285576793922340,25962128096456822802563102191655717,28272977366041141562129223735058254640650472252126427222578332092983057191,25962742176372263129407868882033449,2099763938661282206735015779115,388084079850313365321620269,31584627239762734586670,93547479530524013749957136226006889073456916044621,196734912025631659155565027779706821465,28272909951362521355251324563999741299971400602037926106997586007147060062,28272963879483981854144996253453962758317639808588032682981849762819087358,361483873580816955283151871]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 19833778955105708841562174340458863171623389211609397401544546422659525715749509128019869417325913000436706995634741048830285426774015633002320629763806379690547040965216189875770682646876435632847364634208906076718722723943054102775646449712440187737830014675229479907896907633728857170351528727385428558524531653874654353900290959000051444762313379840128630170855781877509318399545081281278509302941474666509241262798541298264943348262778532025487181380235441897774020860056974583439891048095272408026938824395557807497187819593282574500926600191230222945385851504899546717991803180953563065445356347830908002925533598741315772611713061972913890335110731515101463588004107389691838963946338006019555909128192167768830044563271808464199290051611700357693026615018107306280460666852107180301820590453267731821938190371808935517084706394615305086557500379317429960981500446778561400585802893445120084635624073868803079926818861628491957123120721791854450741641391194602377749130773984650954181874507936746542036092969877254813719730301756482669971136031685145551412636252348719246805148670360559242593307994333938430132191161675296146107229499688813105805652473358960851340844724344307238051930741734906359708516019492282446050561773402380732491986535625035341758904140185401708333564801074199252882845578060064655892597064789428842308739286265170228998904560596109656919694115585570649362339162894450863569005923127525037207191441719901218116985106161947198124778168674859699208543571302322115711062423267053641189330489730890981392893995108133108346253689405489753915705657320503027387106139581451952481451827153166483195455365220552296247576603412809208416304156576194028215581284184476042220383470122584348444014050114751145881037808207534240300064515471450640289409417492891583100761248625364597534997765377474339988301829208817893225135568708696511613696368466687172301819223588560303599555266018466501731327197358266928375249068667385898051761773720496270846362215587126084976828861296938559897159227725877568888033170729955858407997074697616931436116511590727007340922371586531427057002025502627786140577393371442059443431257792308904516844539443802062786043888978339729941676263660638330155601851856473926845277979904409677648232325395752906478148702207084063958478615518394507436632865497070003498654842129968685660109977031010145934200928724854777602639727280244453520683858278084046623523778892896872583568839460433989493356826983603357950721725791587554971936039354323733911956262389633829639533408369515543792968032714739679889338359958584037445663813596385448783300278179339013583478024390974485679466565265820713488770780413236830575595972232333008990721139801816790844183273190096660761659913111421823650462051470852714978869555720851380997309721694931271283777073871048065345367008358372019224414959562547247855870852101909910021410746301392181599971470285260589604)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535607094700991528149591104513,15543241090886109706239111375372177807623017471192335313446496610711177727317862423669,2228552017807249618943145876598,2476144861367676229619079421047,272040631477986096472169595,51428221703615014927225184187631631894445954352706729928465771,5885465398196426762350341832086733351912476245023326477684,31288416254140858670468,212694653870081251430629978591428779397,1742394604503705611719720784614390651329926,37488107906035924114825,3424323005576538585802299583253533802430105837651618545259485552614805,1143432118660335652317537321315960001289721885915782556,1897367392932894957045485251617985244941775001099269640577643627742987912840388067,2476106174708268757174098664932,1419778842063626645721594534609786346922175861568377443347016196420505266238059596125225899017292911657064112511774310557240028732917,231612230528615082602131503945708898350345196578995433040499031597923907313143,155199694062922386008565840405945632448614925321553046690091052525008323351029519545715388278884648160873360243167494091142624348617560727039]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 348216477331662256655257337362217785747636375947007541674818691427232457854913494873966149050613602034839605114974683465281165737601559029835854642288647628969852737178334661580950129636812033313957051703572972414135081454214530806291476311775854980627121386961368849746444486636975893327300260390546750597472709977533093185958946097191459891557957346921578255064597208692735487120820183253505463127717423345918067115311413375795812061623944257387143744253965211140653138879694546954644822243907800735443508216129374178720501411676661141282247571814284818588447287401812227412688623202131573587813708048454918136142247357165868834963818268723369083119145583377097970817551100917528381936944672444392389339495691811685479984603030657829315454850721353229356971480768953617433211655433520891928117128112977218838707033675473075661104165779036039042058954143457781530393666572289202009452790229654266816829347871350257494022515614873812741231711795784607689142726861148621725568466176722333370691386562360224768680472784826793550103526929601438652721417417928074405657287104193581973928027559917488142526298133808924512048471302897936944611720353977849771693341490904948274666621403930690790866267563582309697342182358840970084634476395487772123783113058440595334217956391871737244977437092257643343159839548136568799908935479345597740539566904544556622800934371109303749281456428961445188455129315911162161625508996231267362578375261222845718703156786139693430980506759634912662119816276546235098905903256600959540288695029045446298089194042444980944441913797428990594498198475764266651309002336658566993118514335323933427797066283888855490342350687133332128397507664339598226655314129481887608201494927187358588842415386375365230788304232786741488420961799516287550853624618805643989878521233012210453464096164700005010951043555596940114316763280438340628195750878933540740439963010795079107507852020594089600083938761773455774472509529928892533987214954409430931577573249125356083675135984823785416437169679662588100664841309391081588361467460932396921448039737522189820158370763115325606331776306998799105722269666442078786030180592684815841725221187521699379390010551201490883619228331310695985848258949708245377386774875842711028392408372867542580265135552195114138180489453436569353830596467732998941198191897531153175473998012213739627234532175919317038262116848320852903968182919814575402198207499366932912878805696685099004426645218798938306510688919343619278254265830191475147143557852024737617213198875045171272442263870973582324017155885326279638026930332315365142901652170763640112114903346104480587707926161898566029057555613061833231905695635474306597899223127104278495823122394314495954953441897907489359097915202727616049252483420674385909446648175016163443656116147329554534820740024239428016035397)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25680714304861597834804,4248872559994999338740375756510,3451291182378363166732354577084494875681947912357438819496408944385858,3451282950837373252551783215623004826644635324383500105829056429072196,302267762492004611255803717,4413800345921789770,256318840042486368486104907,1897362869031346115580067325538214877010597225772080664363975429420724272304660307,15543241078219141144405890711349891959882012900748954414113254554420527710126925061975,1897345678823412162722442841796847532856628218201227976368012092587745243221106521,295010370201167567222087514,28272491986615712195812022353704772022736696135431058367882059506982494044,257528356446190115056557917,357850307612056555664678751,3050512758685062296699623055201,28272977346295086604477712901402136696615745539590695449049880009896796003,3451289534463104617817116158190257955993803775709637844499194882989925,28272977339711461437148629742506718004294002357057229783521777763667058540,24015373314535170207209913720807300,15543233676573343185163702493843287258063744568221923674054525548246884852909856432009,28272977296920910147249675884814456632451002673938355950496496773508276117,573444107519356643221314112472695826995211668344334072175210386763777348919567538988158974396669784661955,231612230407326587789242589063484517299753206087067761628747402577210017488864,957902526825834637474000171756108282554901392014614499,34978125583382422364135,15543233644905701221330201970927055223192879097307594631535309756628921996104973590525,30830530399281401226197349595783167]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1667304679976630257625840916238274398912833790010684235407801186997092841007402099421324437780146612964987629794135015825058504645807034896137792458980944683147972956820094171609270333136235356781927285690148189925671478704438330474271525675107750870166514707346564111272351133065165398940326017192351925643167076034453262074849700500775429270777599051922700301772915175074144455212276341073538745310511941661313643231011916924944903807555698520233327563021211462635265858355516155917443840068866862527731592626575761897208116349085521020124532923902494880323845507313111264852016625030533405739558121512917068171034467122643028059037086747944583584453381928823822593402218924793978959411865972875421756040719907903142168884645781620050595149316448904880251815346885986557943180208314025115138209496896436302511435541021126586766596782767292854493803653743894935720576964665046342387651825514501862668869945035101665129877571277314283415131157778436941182296345510462699900907566862236663260907713573938666129166581744437203789539867348488398069496002169699459433116843767000558425908065024034078363173768128775293110580088736530130766105264723080418832881614517789497285476581671403567763139045872471978933216934064569097022499558003567907819464997716644361487348823394391979246558724563910585707745965955609277466316288141621607803640630128476343905863551696407631593920845502409612347940315457481078671546395975624880667855334565057976578951334816207016880422604244754105340526331203441944994412112239093799230466183964933801996694692059392574722414642797624252639903569115848625357571161194980967322942539028531397856189137198603273780269582805155250865614161275026743026724579872022713833452985748669503928582929544540016401789300329460718385560176110955870775313114657096935868784457687180428797409978004755963599799892310386541450992271921580736224875573642802266770546060660584550544743728602395160621303151687299309560228875769456387625743862122224615979056049692699325800764944681303377328632133283931945759352114788061441528237104195290321797864178773257967358315428886892809831801493894424660572367921265806364113548386458662661312953199248052456822779802152639692253474902586108572725117647299872473027907297247605560419467904178136333982580704792419974862036774724187780959466355056737586568492843445347445918201196435596042007711042949453024033943991402900446881328655900838027960466787799323151120331329437658373774681427096767803279777160407311375986376198746400202053367626133971230177136509487482811890737568465157821696405120670920939052905200320371564784652771948266913847949613581150994708669205673566807577685753666517203687410810195945647211758439029218443635271680754694458282414753138953258301490620124578387286826965865764414085468121151741267639815387618157482087735279877884093624343558675232092648214012252651035260914945766926801371158635601685157468601385727668592557417903150105365613)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309522350535486509255925827,307088411101201899805122664,1897358344025342620608676897244772863734416665352620316131745456854508279669104745,421300192131413670588279901210652898645758382187148163217724711314,2525695103493445145635467239827,2525695103493427120234322239892,748357171454871335370284186506342188977736350756905373,1897368297558578627153699401155236706603064192440880213814088233768848674356371892,277153205770623905612335743204943077815,3169263123504034417097611059660,70000534797267178726309316425295848006277407083784551289613029419844060458039000068787159686687138302,231612341010530830655047218613259839951230905899992879030456841978554344186367]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19906591518100618185930456413570112578236286049913913571036069205778174024071230038020173412843396729023303566325174791846740618660330415923547419220645382137246235599233413476165048570145153948680985869182503176016874504796849990426514556219378128647681008856502059176005877155890203997621658469003243083581777919442661369520581603069247272421129889247297092473765114095097597626516674892178338568278609444098223150736622277656649756380793888101185801721310484519973051398308333135622194142969542517360136072065317090500649319052927094158471461514568810933045616321528482786646985671851712574646574514952033779326813001088725562112663284355110082719422540750654028356027147525987610278291946019999646492722283384148450041067146193869458073190398361265432568542279616213973392315934052652570512717100870926970098235063624439447111625515155083247242532713803832052318893074352091026646480905158373861753754878346532072963853928937768171277208124673001050196687651594054323998009752139330697859148678341254071688896584121243151584872601757897711982107970532511535367069824720563369872208230917139011836785388732681917915021471433158348447907707039410722593481807710891180576619922271624571461353673188452218020101511594601487393000559613949927669625090690194290994404023548628087131826153713436888271884451819299484097090494051394163007350114436830227857386884840551494017237961993567629082568423196427692213667807432574056796148917403253964562881893408006781310755371772930010194220047656988218865899963054157929474113077141050182859683560011602158377186343078098439628863421816004865462809184756093186388717041112382126548583008003473685224442118624251151740752428292275451728745623308854754650958096340106779700949138723915284970868503233411917897166741355650570313136639841460820873654413693718712892104042630294282197725476740013198389113741578084665347923150505290740076543205055516942429081664396473095571292693454592363160219729397253751504682468492551148743710569632337694146376953936485716694142419648415203112014453932512945236769982363021857029188118701899876483580970013326323365548700738258307689433613192620951163867015516255367347100459795545882124721671789278977070438731381484298784430062531709078974876055152737295288782288452554116002403251574818978107109988506722094933880475571553437547109479940910948853106026373869451881382088036111219835418394256249911970675960648695932007048469678565596011012293427933611142456728577202754509878972853821049629510119091468510583446541877220736246028429417039734937799439324370145546653881874162191369024272232459173130216794448653078394154906629631640534650278879362715082618830692936428069436907718664975439023106448732516601609915391451503958607580760808678480016983427557294068351456664714194904194388535512012980799712952841284303512617888291797387742118538528262254610610608812335101)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451292827881988730649550271627795560230990506831872982386168002683400,33832327020619486815331351280919060,3451292826877652452987681349414069252517763880255496111271922480620128,2535602259293131190783443772001,308312833285020260097532514,33060384707474399076964,30831481242412103922122629107851877,2535609513438380711118757667430,24988770503469386293974805406065256,1897362868810382400924226609601161935267498546617058964971339346901876838165815913,70000534793193106955928617110135498742044534654410384251732899994178608029430513781316227734908609134,19797899940475415060339222150619763,1897349297326605272487402905075611675703731531121081688155116088897305391747998331,3451268142502051293464723611991509380915290215514580274855601253556861,299836036667092439093912190,243021246520722781740606080,4090301392622498481252409877121,10142324010852117916111627854062215,24339961177119318538453712347701896,1372183347169914163839232727945220235109006,3050424500459348492647939056272,299847400960540079474614930,20284826335851861729320266833142419,37634654943364911506068,299849023337181875510747797,362693684952237913229599383,27585225980556892053241351174398616,32616690140372225663642,37192960029470452228764,35422018535405181608606,32174977212080062177951,3050406367162404153155515982496,3791480618622739912361560229512117610961740463,421297380676394219663215911331501602632803253202007904776511988561,28272990824623317479587112209594710634228833715816384120999223723748664152,3060450122281034274837216502617,421300392532781578341845096319745500502743008682580680177359954840,3451282949029347264422336095716755801955613928506599851281438284260266,421300392532781578341845014651977439477511777472674896552989205472,39881383658228796870685496806610445282,1897345678823789633241374023337940411175856418660324136503631201247779999676539883,309522350157142350796530668,173312929593853120679811434564484999902123396546981549828485799100286642500280947719626020771853278913557819806058971444953392120,4697640685134695114558210838716190860723295217776829301514734241821336897990959271985104309062168287996879871]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1636484445034446475910665112109508717722295899683659955329115333811979715200332619795796368918512275795678272810607700605238941832128882719028197566348738344665840930025200112731928755079832598282095860691089021807168824760428576996366034848832014122042611448441189191689314946650406234638321202210389642614835551568065213323146387159861863296180963733134319422551356909409091570003865313644674240419673778742519931011779288467864413736324926234902294632715525726299987800517767344772093684288262498383986322967766569956791595555041570120006016589627853806917524895342561007573521007471052718113216607726333558078884292919621488239111866504783888953214178426067083527649731999878357512676062239347082041789190810433893603859614948675750309812206299896158622421558534371594854956016747798454416169202236604639693543307992640325992912232209380893516173965410592531083384242273121275169799268908307780379021487837966493188987550390022259090551614512023145699105803342159371083256044925400548594711806648192491693350538951692393887246018816736488907655208579233912417479695704101426387971723297571753167324287788379100801792223670896322475135746339513485731154484175512249533929038669058471874579964664605399623289098445676069987471253068054317126608801354317872777349965267941800181622050671764097723357132639341958837999767304435863606433337074625976162291974639408222360481909118283894839040508448819396614517189541200395606105434092746590135014267542409378948058524828692819660965439753550124149073149752035654693168224225000720004728079615772260949804630714403612025391562011469835997881897207867378811868221138925472525218882702410167457270575765647649921607228982948241833048952533142029509069631442584040484021680834409534950307470117128245073486754653432359370388959172607066775678513186063251950905877700783716647617305781284203876883772407327537991950161328065771392321305716901853593146710661126754839176633890473626134467005644329695941289064470900679190977504122620544007732360596472080351716212468633662373053037734150044158859828242754643659042377417671014106666659912403581278653994368366568603510324476216185618125062228488526688717942661549159534402509319500200496352306399722492588199660851669614989492647857254632168437179459910801587288230561752866628337860011737733239274777664513447807838830101104642802805457934402466188393510722904203708242367216901317345242716823798269267651291156779158048248187860880553402105913013573567863382946199665847267560990151080194081633535883712123708270716090781334299814192428052610350042062094972794680407381937074187935420966166283016861907618912908766476266751170001928455703121586497321891124797943153899098278389172690471088219771863706244584191233920466408019910723144054777241375330742489911637532845033122789886932491780667673511582613554596004050555458147725473862980821026307738306823746383127738072548324105247509500440731814248711336)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428270572849313762432250769101381725249116586426114472060118,33945143977044304176351,421300393930426491808524769837790082865289558899018465264079381899,3451292827079255306379670760514288983812622939643233171386919621141929,421300393930573157517049653382425112203748511289767802330560767449,1043086765810574891869455097310754846377969753346034265500261332430361608523838486365317539293,95279790643997620820605114461935323435505110292075671885600123451096785239643090961287812453712493759990122136864956714646668761725829064191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 621650737497584022946928149078989504078812346058744718174349858559664944254055180971236847769214723760418604236580688601750979835428567680076002086670495463665150556015430059238942157337850709228569987415642195022244640252687034158597485141901146703537511382287290605252845765702539346037858167787023360920524042567814132918918983254679027821902708622285152448265910214387616733621086702383958577948804017972578179673694504816984545982061279286274794179481658599861044241245885496747175946593671162275320914599345685097204976614079432090951084237613904869266640108833483263372970868485003811556777224985989661093695884565786235419338980865327863377149068592567256953419454719514203455728557136326831062779668762610561979932443924347981099602430516213521714206775149048753105347330946001323664873214144723436938783190262882677578293916200385441371996671104871555720098977000844598895153923573580457438533079152471406959348780202799128876577240919203050281347588733182657380874188385545946092902554579866958031090898031185266202216638435222755532578685958344083289435678238709438582082900568908970455034975914632743599935744085329575965636290535397876346264185306644285533112782353348792257241932323815263039776000801515676955443093725097311371056653111460726836123721773237818583869639552116166121085366910963236053549317228409759651722897514207629778906595004136742960560930956556575462878107059348950891231055417182643480077193984761491113594444343587421047429178874389374271041271112879521339936886468267194612009245552992338694329007018254198415991790563153843371938477464375330863738035812887426432284674811617669110177787914513078288553321430465018855700954188969148161442828393727809877561137134729438134813453539018245914471290454025919279491973490761186976820814805127687402534564250274910460424638049769377155610193895835395506462779322879503016144667399503589781826686093775288943941587521267468828855042084622955089868912158719950296344184237387181039416233578451875273171908758646370000582378490655126209722089067210153372523342007969174949405763387139713776453254531292124458375027347583605559106348485498911977865127810777185821505232313670455893623972828326178286878355922521299700969930170103554744216721101549216715049017075368943193582920824066151619259230098270030345769215165801348587846557405088580223095956822947306263265319193893230483828148577888428579163736078462231690137532360635942242176517428756101709175959041540440165602613848376801232642599661894886635824818628945486316839979213036378703010105268238550752041625197153477015949043929792857906555502253107171365608011466572202928423469408592482542036970718808889940610190305812146338890234833893761046946230685980887654276865435647040612522798390904602594601788393579062810885068933295690800423240485)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51428270716521866934062106896563798910424445220109753688958563,326708294928299440483630191592222973536096,163513705180270131314024230651876190050,4017553956854802277,6277865060162269746390655611462571004299182887374127278062,307104351286022945397319664,2505892904176652344478271350769,3451256622161927972294462932486977555041202548209661883361500108597234,51428172529053658800042360942227970901828205232573131955021811,4594082886394816500,3927605124642088949,421295974385000965142083611505498130453877359582683006492342134775,35421856179289668888568,37783417916627104868345,37783417958408547641338,3451292825472170253296601645475736546018460912207239269936698842064892,421297581445680785265869306406377549059600930945034414245104494591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 300639681491396107618084084988255673688136733014680546427845546290869009587648267822886622792064438869526137903147567961603546488954893894482590882377881545057571697610423167465189272995467335661096298937465599609923328189242769935999200371648147088371395256872329564328009315724022479122292184071170148598906246767070518167892224127806987041467956813933025980715007347045191574353767157291647935166116270465762610087364384848166689800570189100119745060529304276410558866690630879336705444040127791826051322953891213229567923403248332226174807073587654876937639256474082369141245391009298139138154364270539252795163572627449758406941818453836003527008963365182550753272237740550397798325844995266012636507675961762842898574943306418508715164072802246799546220908521270253593961603058875015690675843338136535596066318678483536087327019919826788796276834541320821094258800639918242677098439055387812528511036190260161210461282665695854314517034592718449057261798280358000556826819767487560698122690941779762258297274419935149862940186698431517047519470727141236916358578432139512109436178018704749974858471923850303638666022530509132576611878068671032063655561577176585033627923077680948089319268545862614143998954615875706328579769633027427297491890723842362575051705400215140483331202653016609091442899164800320510195114460383056384953669590347491164009726561507904030421404358847435125086133083829240695428793719847380735208385798998954563824284833435237154734689530671384732870408017234496558275641622683929146938940793624619193648737912323212604824610841858995460310271346667855919147806370728187655646552453304512671580411876225226380200996859541804457043718853559811330208920630233961722578292650450152581903930326448251413240957691872449494226259729461889819473650989203311220798848508923161411746856425640420442844589521595492283739695256758190116573978951074380381838489330960630808144501181733039617035112407381649301672431861482311994506253970851555577575017544602351421336795761316396266506645260836099826141100917638227032241139220445266488573031383900894643193593197604700140724427721873436795399482240619451950074210287529140454434667610958078091847345850744843663610521025321040746893549601195530573556879195085258023609901612332680933618946013915577729601187669023603748549931888797849055257774486170986264653412432201006780129705892883864772765282120757132488421006819625742467569678260891023897209109072721287608163945109865570596226908043196925349440778343584381887285569086729803123202236996500336390115197828704113348443564355384204904007955385354693163895891862257417790942769430396562981417954041756533802430801971315073226305747027571924522805230983574778575310928106330896421080521816340507493238424429136950774491345365488685804647808235646206280678260912104591807220398941760260087745439294571188)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451189148238784635361015104729142479752891165183308813501254895314944,28272869506508619188043886951516953165110323363292303743034356791507855361,442483380261466868974725122,295004614078322860752021507,3451279660431228175666628072338878176788087946771981199209550408755204,459410555597586292834478085,372357417537512892522473478,2535609513881102575493447624711,309522645611327484350408713,309522645611279105838262282,459410555597559907776636939,308312390563164690628421644,264782796915679820830976013,3525793483957514632296224040974,421299188604440320005071888242188094397456372490816348241877968911,2535609513437822187798076270608,2971186667866548685143282329617,28272249347095908756361240327339843825352651845667361533035399065059108884,4129922732009214690340228737045,2268167311384726566704895469590,2812711000024906160493820422168,3050387024349236258299932616729,10304702129925102784113584255576090,10304553583165017636569135665096731,10142234890053606314054211425576989,33832327020622881016240913838647326,20608176124192823071773857920722975,5274040587752291319977939710027808,20284846158609854566378692655392801,9087618921352024811390322480588834,19960169089388443691848181800871974,85080734143368688331677951454622820391,252582202588480234453816423091140700200,169496691514600756586147933799960258602,84416120006802767036113277992681089067,83085512698250258351621328679371319340,70456386216586847059251190246918006829,67131287827721168169719828957738575918,213351479175056795790732156204454553647,1248182324174529051580930222212465619796093981994133552,305890702577699229794445361,421300191665526045968060626351893873470840819529522993208969046184,276871612173769171545467049,2773168248785530329362929559722,85077488393296385530404268844738586796,696954784917923604346033700616312324008111,1677068371670753600593998911891938563762387,1897362867153653177416717696854845492241236070953175461188377130491264505173944535,372373503224470152516610264,2505892904176598281485359753434,2535607094701207700931704891612,308312981777799533271427497,2525699945690716108436011985322,2535609513881102575485661981099,696982703574187846202461666431055875582382,84415146312492507355898273542662564273,11330128960802594821532323974682899872839150003,307103760846097398615812533,37488324114002409990586,461847149182795861154802108,696982703574088819461061451322748981094845,272040189134397693611649470,281713808976377404467915200,2416730997464690779602815691201,3451250039541023319183036451065161869617891902838292787320736715811266,28272303266989042141333462973245510270737691451025846636979973079245433283,2139382856949714265773850143172,24989077512599129068293976579418565,307104350925728376260307399,3451243450491827053595130424593720316883025955741061676155913368250824,28272963879486592319222468203117968335762252493490306083820419100519082441,309521759915322405422934474,430393531643407235837733324,19797890041790804217986280237181391,2476177510334213606610425719249,1851340786573205404646491160354512563907027,1065605694123323202886403400936096342299163153603373527,1897358344135608800834630598261208146267485419867184372425535043738127873065527770,421295974066167062661931933969873302091507219649870695028570892763,2525695107773648283055474551260,2525695110135119790055116450269,308311653576219420471175647,37340209683300512246241,2535609513438380704520614160866,1897368295681047502979234705975328608384034763301299348701498510258498104378436067,285340734711847580704877028,299849025319003227543579109,1897354724970117651118479696146103770642717231236387115037575213621605729135667688,3050356800170584100455439968745,3763488851832612035582506215915,309522645611292308568746476,3763492480381246611295070235117,276871169560024181851695598,24339485790008722218605243905124847,231611678213731868733637160851590264912480652908029682260680155683766808783344,28272438079887017028446432507539433141616527999763043221010290504190831091,631635859755516942799583328910709858904564,37634727007558166063605,25962752096817538851017276697389558,32322569069099636369911,307103760557867022464100857,2476171464524974367268951894522,3179155757435102593695609924092,28272141502372123732913355794967935021115999444495335407873710330762668542,3179184777706134175465432164863]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12138089962934742115606450062010976301268488486353075387965944595882587927440692817669786236613381477968334464950611427050684653915793158031985408630735024129148666019658337527193441623563216261839612745853711449451787356716773111853594583409973747253681248513805733699114472228891723196806975025547573119935908684202078825176417208167164216250184175781863031214816799022207846448355084082409986910423946280936381224742774028252504139148908500396531807844915773038445884307543471450443456392844398794819819667794305992462644130311502040000728924102660632308775325196001598271686993952528567351750925036353274805551084166891499214584772466952908097744967405017201090054281004506899806385779014368732476212225925308381375791737281266289424882735590646609827990941306321740696423927876655888722222224402976533828904317669149220176278120561595212623661052516818462179898181770823950204461307399172494010714505502664053376909705676459603132804698214743317965641253814704083900427355083073105206086827559797638285198860325003949226916134895702758022380825408347405183602584396277932645918100225298977013046499475101039473324032691366834637949370475677570567592715184246507375342878144758672354132330620283582546041031009649244731183823191928207496065205613338980155819391517910008516430219902394523028283186551874317983523888820786082237303142302342782251037859362411119307776492327491188631752955646157226408983504645288342231264331045413591667985918541698795619139736728547314489549840921399146359053797377898772168566795244696197838608613324757994747815808385485291552520224822608293985282247875622481306062786063886829468548607852391267942968417422377964079965530556439675983509252439258304855217963867985443690230979610333975243016836225126147011730609384722349081748804148124715138210027527420105618904321503047955089167862861153138389510103210088267376095598730765501040334566486483370367563664083087741281085595430066243240966112609323353413969815894008192724502443086998878846640614967302201568860471969183518409000421791443666460241916351710025532125451029270574077178631237625865215734533398186436847806510202576947787695422732998156564595699822987528480903578841700144872530534084059819783606682083867302297847895421136669846492328044583037643053002099726531655960924471494414466346830313623454119538451503248455423845620768367446114152406031522024099220841307853676303218176666761982131337703911848198306941517303356317582300706267226826693269633756553870390644015957547888457359388083977190166229587173322109373274001014821484455457160410302644280136793506155325097597644383422089639157867534947038202993997891804209857578822250289353085066300926405628020683603679630486885607700138581907840284606407062058516435004921708984503684730251726530570843551718796176363881991661905440326637444729066123891261876823498619881544667332926026273303078624619390340531556529563148234223718000954664471048228333288800547714830732928292452419293228716653308702521928597653691564642943879534017083800066980049963514791123923385200274496244352250192516683453910563773579721510370609449558962380024523542451975851551452427627389078694500765501105907731153474173918300865849404474818957937566533225025505166781552453576922720687750512684394502603158575285296824324428288916850)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [307100807313368986607200768,37486918810581583505923,275666374063410497268656644,23319422911065019689478,35420883269812655270408,163512407106055497606972960848680135177,291385954105731089848117773,309521760077484977357629968,2535609513438380717723344644625,252572792570510914065176166085881145887,231611678348533247774790416634687425543230037153626279593792705952023330073121,309522350535486504961485346,225993748123297664182642430146966759971,2535609513438434796092506745384,3050424501049698372592063326770,2436547711122496689609221286451,273244834859060263306504756,231612340970130409392316403428492205822463112799565579027963011638367037073979,696967412583903376551116217819703637322300,696982703574088823093889658419789171927617,1339504275514120314093336072836346551315011,28272909946427615430570427295752995295728720713242251197088058001301875268,309522350535468914121026118,3451282952443771849400191709290232535717882883134300200706995657812593,231611678119342428883876671979351256377104011918271299717750879004611627100787,51428270743460265113345309484894117747050973838407902321093237,1747775317402283200554601264791981019769476,309521759915375181712632454,253902021709162212166838919,299836036667092439093521032,2535609513881102575481635449483,309522645737417289002297997,9024387428850178427128082408408835087739501991895963282070,1812555803146926324958976584363,3783299521305122741461758978733,3451289536070140663967586450570461406419347876741698003181619972582062,270822702007711306288638639,3451289535869101855744910163796691243470816614410447507308719046044336,2416730997464582686614684871345,1339503611224640976504080513083081382505139,28272963864675645943629798365948960958357728813427126811014743056683281076,3451289535869101867720454580086109755231810133687670570369430303189686,1897311299071446528979638077223886566601540564116577914880978705124535376636160696,5298050807832922836917126914458510067432002093081858484882079276477113,5500250407836552635377129527611184549660317746854104781119106994580154,5338490727833648796609127437089066765618494880318861346232485333084859,5244130914498621557327792884284498058260764874839969342548622697212604,5513730381170127955274463035154667112821099248462183064730908158470845,5338490727833648796609127437089068760353033424914967236332403475524287,3031252380862857525874755804129555482213885586001327204912662022175237325531065024,1897311299071446528979638077235860649516214429796903644777084867879452065126296257,207399332357043023068759798672352859393713773195770030358955454240653705025564763773610692,231605383187432437619584726227273834932655744298789212250192240339887718312645,1897311299071446528979638077235865034556398761090948783092149032269280473038138054,11882470945227482254987508914077480572116080249012356238259955255552466367461212230187299794725575,295009779797226828402895561,15542774161993289965401196535130301029254648137548741294008667963232001045757671189195,302266581756288501005003468,56377825827973983316685,231610021201420692692421670419050235345108395837553152014889934244126692747982,2208736510122649265711853349584,28558900526089675608296524681816786,297429254335577019732667093,1257883702847407272653900196566,2466273990020326920764349262551,643803781651498107510304058072,31732093114755835898585,2416724952245188803124070230747,309522645683327902709426908,653316735982327162659480095780340494235751511465690872784531696350,28272963881131093570174853393806201060686897653168276926025977832124885729,309522645737393088470428386,22433835009961551112937,31436620943808122170092,421287737822117265059297499866869091033403369949811420939173145329,421298986461992851725354002549428605214337755148343278772660644598,3451251684643919728021312192112014398795314436022740487252314692692727,31436566948994058136316,252580904543996712395385896879654742793,295009779797257618750876426,696981372966780199252088483218218273385228,37635645818847963884302,3763492480381408787072150285073,696967412583883564673603673563082477546260,304671740017608549830273826,10385831793732464303987615941831463,1897351107019751806726821248829203215544634160631901896263438464245521438760413992,30830530399284500387288126004833068,231610242596568548939920099506691950315869510336964931827395756588102836988717,696981371100481597020858298937996871641902,252571818856393613757007678943158774576,307089591692866605198650161,28558900523671824005078462306888498,696981372966463282975253967034955984939827,20203132144793169505549833758059316,3451268133060186871685762749131458675112280508251364873121545998740277,31436548934595548850999,256314706512447442462747454,4107749086650346304,24015472387221949565587707439229761,252573928226992393678359785033706679106,3451282952444581016025965887609491812557740728960625587388791206619973,1257898209219372878658545167178,252573441607734288093055238079165410127,231610794790196185519324373876494962651944967772956994303401314552247961430865,252573928583635181723568270829062892370,1897355630921287169874855401329513197749394186122546236581830338207362202137963348,3050483742104280368357862976341,8544950482766366736154381324720197455162900519576232322526802428931292155129556206988587143441240,257528799204034895367744348,257528356446190115055905632,257528208872217734170651489,20122586818915908034979266218961762,302259054529800367040473957,297423793973223808626895719,162183666145628870042725544627421129577,37783526016212301491051,51428123453277756101735957907918799673697823900092295241706348,28272909954654937472508595780601492375215768178705738148883842844236622702,28272882986481550979764971744095108690110960163543950443740527865363344239,153191099588376279073823133625354214534922710126236391096451753481499922124783330208721779,37340155633507915410292,309522645665370691153439605,309522645737428272843041654,33208012896797813877623,34831578539479455083384,309522645052762382226631545,372356974671531139325012858,308307963849053923833490299,308310325320560923475389308,305891440447448977056443261,421300393930573157517049653382426167156442949662271986965838474110,372358007833314454061362047,3451282953047354520907290861538934658177034564340156314977186717019008,3451225351548708133355277405705497209669986311162996353752116705012609,459410260233429169751370626,285340291827831633759873923,51428197156735905371396905029101730170882829020802677386161028,1257880076069948437562737535877,231611125993116308695633617951807635042417653792370985592634724153628396792710,10385851615280202633383372511423367,10304702149267915897954249730960264,370025925398298037826508276871283628118269437261402406087230282454794542197641,10304583290099183026836451752192906,10304702158946406058651975116925835,10142413171556249846133802480872332,1897362867926864484032300958050856559170275777148443100829478623917253104786910093,84416120105873029470470410794578520974,85080896432375420562882314982115388303,71786750255154611560057517348058442640,3451189148238784635358821603289828296029656143806720217797411140217745,84415389889574636852173257515528235922,421299188530832643557857164014165767020314010625020306102204410772,3451243452299705919160228612254708477236700859381142879849153720920982,10385435594884369820824174739762072,309522645611285702908029849,28272909951365736040503474432446655263556161376981893654092181725135154077,37488107697127642147743,307089591692840209402735520,15543137288699236190338719193915364765198422077385481504012868717725973372287518157730,36602447800010035342243,301058835699517911549029284,15543196623104787459721628978758090378682485269345929828541225590203398718048896461734,2476177510334555939558418131879,270821816563995774673005480,28558900523671824005096063351303081,309522645665335493895433130,290164629966060217620409259,1350391974319635105628897405015224504069036,85080734004733911041550745019358292911,8194737283656926349393194939886512,696982702600533162113296851814684260576178,231612340970099135967568057089244745921742546656892158768510668411971163827123,1285060426521840917223159052494453521689529,421296777559745039771378423722448633911426839781907314712526105530,307100955878227854523050941,1897362867485152716192200318333826141829669522438024116889900056646493132068662206,2535573241235889101223127460810,252573441568004149662002061321442339788,167502200929530090801243688399400020941,276875449258699078823488462,8632032662754470944419705973442572006786995300586167905233,15543159565111557028039838619288904577804861358291535453590724478047867751678696401874,259947093583189105867467731,309521760131525973862296533,28272909951363324824270460172899635440575640950383998370016883387302587350,30911660040108546434440618560203735,212686865177167964631703054570679610328,2069085621009077348776968584234575009328090,1043088753585573269719967151496628096832320801304694625522487291987960073967505678170070100959,15543218849757393333536300818996048327014432137111859044635225444693518210075141778416,231611125979636331946873586308153426919118021490329857219747263184244491332593,1897363773988124890701130852819371683236410192267467141935469526811392492191001588,304677644146900954252749813,151546921076557315087465407751392013303,307098446130153936842042360,252573928226992393530623672071119350778,70000167572614732855522874548731236218780361103092818985602828043509053351752399696077531586577214462,37488107697127641099263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 62300578679222669255798850893654694789223462531730537773967242894378990798032949444800318064357425210523021601088976363023939495837467523958684135060136900658682210519950555110270542484456326238210957990243812473656648297928715426029197141014158314794322416231973098987366441639406791982940331417949285922142826215099369331968120020096963969233961584271508669455828314316321103420647858080502837841283613820313495559097754603694996559067954058874285163630624958797680652409315174798756794099833163422432847311330815921661570144484532192855303989205051350941660023094879677839091963042517718988115450776208546405935347552129902304151786797193542766667128977586157940291202405842377459832397480416102229148930736725912046961412896377452601931792380363368611110512334453541196685861997568174835888975164315975046558462390285725534632011087754881771745132464478232623459552367317197204758827806394791169513771661998935947031092286196636789786803187425399757739341541944442229675071718407097130635281032856794878791948071192444509338394209714250959213138354969612749414469019579728264168570584050271181403828945092375389249256219743572403789934639388101011004791525058287321173907170446628787149434321946905814820893014331522616717918427021589239130883519932260346718198558215237073779727219866496514267709655630392960161242684184146301508201532645311060294888232808758549070432178594662395446074456187864034115448174235619745687467426560788281364746159939759524639435241634376612586238358856543417453827637728820426363511172334299538778679681397339546064548396746271121243663428350148970725848199956272215756464331640105069562181577236281400536073317831838681789778090569784273431319073460652665452825404094891267165956716480392883848992574860208823518051663727820002007290528197435465239283370398672028349493463170282900269780053494786686648972774700455252544615406828632271349532619656651037784059732440828279990414481937991014199793668690751495080776790018497416670473698909010252822503428678351610582094092810362120042648820772283955852657493699711812962517872897051136817657819220831456713112588261729750264214007635336894923227399620912413687770749182168452316495128352439887233772979869297068890041517837327934935506437606174874131283564531907663952605759338630013012209022741166636747513276399631278852332678130239593529049313348580324795262017496764246917254089237614885388713174829416034654786432228168978392476662385992218909896390990434132592060256252997536862761579394478205190749235194338221255536959328973342392766853365117158571323471145030842127311998644096078932822677736827923695257881001558570965872890736954981488308088752932000505512006198060012537971823911668891674169938776739389135245747440507200569247974259106917513694501155793618866740903618993814795861020211523043916565876988058817281945942877336701856526466187027794656365747620715402861308262929474576008242038266862649172762461139446156734795875224619847598961110802828885727852117395433223185624701005997639766521134917825461543008553048668167689135133912190328924765799979214211160678795793297873726009363797946529620478913988493467348554034804785308214127404973634377374078579499617800692441238120709578138792110933856304489837900094472012987045622275960158789521502984074016423098230720457806245247079459649844399258752814998207356155533225509215366270409315177982804220550961980012576854311295941085161511723131435937980858247591473304441479751222252304604859403071557477279810291774219480538969234829746899098526615499538244050595482541511287603941771636613155617759363132279518644244441041223438568118144445033695959002159069789857981267654598640688506121965340275238319019206699301941840888871090122114536945240532357001719874120103937302652747729374132904055530828593198633722204408697231240050246158144427979302517272539694590)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [299847252377682207286144000,166168672528053819742415013560416152583,2535609513438434789498658204680,257528356446190116398083087,6253318212111586411106860441511531905814205267357126274070,127329805991010831143857460768887816565151835411132296536877581252374817898057474579016731,256321348637542010306767900,231611788668641590969748039748901955732243866329873781310446342105010405288991,307089591692866605199043616,2416730996874286876269943761953,295005499576081594338946082,309522350535486475164625958,3783299521305122776650426035240,309522645683363088960826410,1897367389730012782310689902421562065582680788933857211678617340952467430139931694,309522350517465499452091439,1742414550713038477701884977196708026821682,302266581756288502347181107,127330170115426424526363177672928234476601660315492699923687992396224495318854555132668980,28272653800597968142069024836847379974260736928746309380101837042756791352,3451189148238784635361015104729144473432506656991442298954208873294905,37634672962157171813435,2387028896198043255503705386045,222469359995293901565766718,309522645340992756230630467,37783526007417282210885,2535573241531181121590555880518,3209061988511699009951777846607584198952498015829465938116908151715320901604912201,252573441607618231214372233678394141770,3451292825471924943262218817419126686025815520043820657943016935173198,28272990834496746754295590285213018902019735191331830329901089621810261071,289508496070556144279834790850637373738864846426717688682365416221951388462161,3451289535869273543137799672454517830683956653527070147950571093404755,290168910637725959495101525,200059199197423565285722829818145582171,276876482852898320895093852,17039446328262478748656704012184616183400803422,24340010715273661994849125444529248,2535609513290716609567498677345,305893801810869588326657122,252573928345834637301749856926650248291,28272990826260987453818781093969026167024083002256566653783577788345658471,304682957223349409549298793,84416119897888222538150001747999337580,28272977364386596997419123613747963489808436315505513637250029145425882222,2069153403848387370243707879703593044192368,301049243176385011509767282,167502525319324692124102191981284437109,28272788578939744650092319258175994443264300510238470784770082303267220599,1350403942564537838235371818387785034738808,276877220794718876200479865,297423793991242609478184058,2525699947904433569438148832379,51428270572849313762437713235282379739294517066368205955443837,23319422840687685446795,31731822944967077964941,3451292824065682550953985801264816831664060570983554637126330513009809,3451292815628546689776394493833481674957482673238538102714767770561685,276871612317917347922947223,1897368294907930570982911558547803775653461912595014293513253181692435029195402399,1350402616338675437877422097699664854396067,309522645521136743473458340,19797969280834093634738913020619950,2223461435720159748613730931038014427818920468385000275558492071695301717340761268,3525789855851890149130914540727,3451281305533781302511690716480538930210446463669980937729693528796362,11240904201946077245576854656297719891614706892,1350399957476322504020524118605972898753744,421300392532781578341845134444000695853495249368500574853387955488,51428270572849313762432267388183648938963230168842237383716296,1897362869031143863317289168462819456558035447741366438938925070189723750878850509,3451269787604751581785884327015216354414721149944574318858426595061198,28272990826268420449516825427306119276171174826853260411866752348540808655,1043089252244594671449837827598492958204354808110415510180340618246885103766882792165505674716,573444380825552474451573581527937457166441543625258468531390018335990425576948806802041473739545436401147,3451292826074919160432350397370350457053502729421856615292836958612991]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 106049704319068168161916730557341303763204898918723594318067853266151102488802041690198665443077773893166508285293027912376570083663002256228194743078060949959657849618425906650224273674923625465810703067479374265043977082292834456231427443088406300068849143080484725285420021555076097118867490506539801442953951870685152847578414385520246062574396244050696625662404623650716904055500776310911647610889031603381359287427525680256196623311591844574845948307923125139266331855556959619320153383249848913143114478516891294048750043667817359664760116772641196761984417161443335727607801316678487706585102208390512338370261894547900724789235049881300679958101353156695589645711515461123725891616427748699055619784163517177531774725498242279305049820180100763312088899175215507008764672345624115036411461719823964413295830176029292956583776656360729209857375019122547479217562306722000140105139862907996826433217497473528975897667286597688865688465372896937379781638232920720837822391429689113269591660196148593497789391859082487763620911386621473814544006531250343902068398269047761755357706710468116683903679914920206432682201131003163461005742961161798630563037691946532785494598004168863822806455564660315822099271518998754336689939837859594858805130584351994925721679302484348679631464808286312418546356395009662588299273140507246891073933150794838633078762864749052693464410791127247759504532255379668513988392110721883649647221078517814043742634248098574304574105874031650436290614351952005524277800084723479727260970741984760390455935076215574097457860730927579489506923030568267422255510757888102577584368394211107590613010279266249538566382780357916189280058380620621072425823140846140682857394475718370834566049813260609297912287624708601908129627884001610754584314836426773265852110593459652048449984995816022958016745356134831989542466989444745647411176988022759432135751843848485333725188526622528295586951184996186390007776420954757805660995542139065867992759454306906887649274020696264767303041336429085664199359173582067517210060251229759220262871759187939805767062049094430187415601510924211634792336197752271296844996351123407677406635211792261542730839537579154529326746903248733281124943839751821974712319005785131499462028524233467133305745853587749186292316085773659626130995726654543430531176796535047726362784875681675145304918710601857168452287848006774821031885556864319574493754781297098694298080115747276642539255400047829494446005760114136557931020713302811064661348974791414308048876788298604946622631775488149829247307962358958397403423622854958138784832787939305028052650296606235306262554843320949599754536111162042681390641395007061446052668607802991807414509587191835008808640383584363942921540757264057875893455168887656496556274867379098537829171564986520415235865471665750556421816310079444152420009552257898875202425367631439592544617795099563425759378432883842407951163208310673628345792969015332800221368600232189414962353488940138871869611319896729527537711350269646114475014167723998263959310673944907291757534814318898540375487749801764634627708974157422813315857032184259616402784725532515369470)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [256315592190391944733568675,33945342142024709746373,3179097727815043363390638796486,1361292981389320393919099802024787689320137,32026880723170248699615,31140950614475461439200,20690147664607154918396022307565282,10385435594884369820824174471327481,51428270719528541311276469145805532089948965441335496952164192,309522645521136743473459041,299846662568260596524953455,754365772291803696613350016127051015783546250268159863,252571494337839955330280902384207966072,696962762638974773158428107024908833271673,231611346889465654870345569286199047440266788549741958261091449105535135035264,231605383187432437619584741195973604492099645826209110511850904454418037387139,1897344770995304691278844497844655696297721478553656785982719142163869110436278149,388073010326521318596194183,1350399957476322497967778236943422379175820,24340010751541436493220407258001294,3451240165308475834806201773111309880270255884080325117170139247062927,421300392532784572228127629099088135441938995614179173990291910547,2535592584787088871020418609044,279289906697023172663291798,15543100274134113339148584889548394817632301917235925904870071412183789935038796050337,37783526022810445787043,309518217960358054099693477,2505867516734332337680407637926,51428123453277390637101864985570968294647895862753883675602855,37783417923224175554473,10304702155317857622291826936688555,28272909946426007683284712551252311865317391727728134923124204411496083375,631607277945756658586032111525663819476913,287759176754980183470485426,231610794776716212185749053979161455108435152436138422092131028311696156307379,231610794695811689414873901542923467093022770195531682895746234339946490933172,25962752096817538851017276697522101,3451292827882920487938396732059139898402481410073552206041971679997880,421287737822117265058449859184545104302312105874864148614442332093,207399332357043023068759798673960410505037530385585210470573770856467302604833699555127230,28272990839433259984789744798016095969963698916035071460340209261801811906,3451292827079255306380036225142936057276861569720213030849805309358020,308310915688428879440490437,33832327020622881016240913838124998,167502525477800362327216089487285268424,11330085328228370215993663021981919360278376396,3451268133060186871685763016794846238377687883012303305657497311686648,6277856101525061687850352542556202412751011448602788114431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 655684954382940374688720140396908469484831417218609689116828267719092353103269692186592745432966705198474780028671260245221233939335254116141381744322753802489331143888427992163627829368627519864013203045716879167801056523093547149509957173030851602932093074576209602682641442270604292758142834951168986520746088177176044367695358094532914674711270618680945264978425893096939770380759210119608449889537430464914057978139341609102298273811111458654983363832997820187304648338750546481745010069080494096925175922716669338856812766401064084987332067866161343657545899602646475839521229574420858684694105248156140524628448242154616254479937589049389215587333560674964766953958735195067622480914948729086738114176929729191167672306930288948120807170427005202769162372126679109467751774656912162469701241339680070689809421242273414834107375430215417465252904884370943802928532813818350343331859011780820269199860733625554573273858278216943776752788599851846261739381461960914950929352817538308685487970998675492229979865173845062135453554458729690612324594416158110624404194226916218633472096906693917313022124919085307026581753277295502939397899045832192475214822004104720051029436086724089842186461623382134573972219545704413978782845556975015832032608533042307122053285940015344778651868794474237097403881217778697987355970764982939825600129853154084056557243795136281968722658883106580528161347533490717400975365318008370300513088388562777103017941631693296251500370070192449417646293058999322317153570887247159847648360127800774108426517593929585857183099744426639469018162410910111720944787355004348579100068028525230714808849699698573229319466644231770525736473978819851877610948086704365928564279670122172724682165590714526685243392115495479488608037282959627097945237391674301686127413743461404425014929340550877910788137568420850540832419234812774742449942029785785248159960984797872436018781498859100973347305761164965681019217767538003600886076653936455914464061031941816724669879815861955147703472939764509491023890657550830658013572828191337468485572879787389258451154223321705330002456062150804145382916990464155665429297111911522048653798698113470041131589087021622105220531200366135598196799386025167252156029249606694770595505551497622957516084726942136018558964995440472301195258359625742403022530225753674233995614077752470483804202172411448022737372723624086370540645690165656494878024500950603029118951537620574272944234881649131105679741058784958496861818555663066756337188212131046576507254279533364443536800230193750000093427533701133926518555465252016679834652141250443922842989350505460119896398156894393589251685929264181150367320975861682252189378178223157483174375900053153018876450657825780979948578222732476184990635941045803143022438636296951445612758731224684882786678277428643310717680073560539621284171080192870669942962174668589488681507041552990230395837551280590479300867314721989231798896140466335235657133493532651769961432754559210317107768095430997500594110596)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421297379523948592735078493261089628440809126078384287364619874368,33502710378242754949185,276871021986040802896425028,257528208872237526721671237,459410260233473144847773777,766317930942236244042669312243815624793958799087218844,24989077562166415892116873770610847,304677644146900954252751027,30107896884559181426868,290170534095339431124185269,33650104151658129174710,275659882268902548737274039,34535439787401395220664,232139881090491989481664697,231605383187432437619584726223618965649602119643136952500119470840397384790202,5284570834499347517019793406915024845490710463147904388414484832497851,5244130914498621557327792884284495399480254746514093529692829417124028,646734717753042338490860219050111092215820568003156553330331889853,673062790670181635165339725971028700295544341853293831143909634238,304677644146900954252751039,370025925398298037826508276871283628199937205322427637318440188253813150101696,231605383187432437619584726225080645692897269262317339450327742661065925865665,45169180346471928445618686141514114760530937165698535899320102838720049346,2099763938070932333387689930947,25317301313115603401948217611371198656459200829561771284052179472736047976753511149764,28272141502372123732859463650522539757432856144373245658996086524944494789,11151712112846314364934975364545932863573766342,231605383187432437619584726225081180976122895640984958873553348665683651506375,1383072382910473000675332516434184458514632,304684728561435151879811273,35422018535405177450698,1350341464953819894849797266999148725088467,79750578122842671223081066379436095487762635676964217869218004,151546921036939606610116493107076182229,34978161645170424459478,34977837320018503053527,11240904201946077245576854656297662713785921752,51426725808363923957330305076238416052528333236677752516423897,167502525477800362327216087286110662874,766317930942236244042669312260742357300118671040885234,343791780180468587300855475580253130937891118519973697012353777012589894480381,289508496003156277611958191368354340933308478497235878496647451419330216899071]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 128395165312223434388171001540775652563472136761165647616417765993082479500236700959101638922599612610677036188385509952094786706439513510784271677200081804109674075754444557956565378398494873224554807576515948070091367907753272307415467858290798091367279907811450410335483341947870384544630310924820749615005367859077454340690717374622907826560639429387844042603758408409023050920573064723605754037401315177460101123909037176712315521414609260423944883289986970479084632679966020380687511322671498958701280323921380075845923015497738196444934142997474874166371594159530371609573632649539127700191199599263522776608832301639770858338060990851837549587494778720693300063373966521009644247505338817683755469413288988630054005647493111156507699102598413123479567990594055060985958969895296601084376933108180984224076491425776171981188869652188944845615101977451152474448070349302796311665176226595306848491465259627589926478081125119388736689727571586122052690229968689691112465121601022375658942134159496272788887841959798077445288459425881742314417242625083886599383352272351739232280874208714457651674102482245035992163630372522889244386296916145115675338910314143115190692773407314641959464531234548437120191306666724205586402967924124393519018693727899382579150153134734538206937331631125862668210477111085268110867070818017177500275438274388564870182887858840808067416200054236838400048943300590296977982947876789433776460388154626945156423122954117314403465897432306274213962931501554010332363392182846876384072071693663152758944620266792424003860496858465931609319894267211971459556146124514078981923224353682799244797625290468988348410251111565650943815872944075361062952499551107113872844526428803878455671671817993178278570713791510877061669300699984932234064107373541331933075012324998029601423184590210704002446965689950105964145139225923968610252293027404025637335557978096629948695834773168955748647234838452128423865646696222352377938482034825329761464420530900714310168270596553533374712402157443755413102265564872165029579847773103794141548443623378320633289986458897172937600244967246892742905195222123977147625692189127772765795596623582152040624291227776488538923545697038922113866636452204503537559734597295234555998239923951115191907664719823842803885677754515369091606778947483963127681096696025949440916922999779031514050624748915138974612995361468924267743302502356797926733594177621313507762376426697965967665231115731223323212933667928801017593647273435595498983562246761561069059935863977808736765650506064704050899026408223915185314349160151523382024883548488969619449578219710562691537767813003455099377745315773225754422689211857641762416705037051497368697395739401372888538447203842067661048729171253914115588652342919240204670376371246082129942331766431551321510039003616280040139271915883527948447726875331525217250836486429917859601175147720356046685025752678982376033269275088683205649000588187058007000870035055214633145428750892772515930996448592226262740710124962488)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421300191665526045968060691686111000173277136231958744221799592563,2466273990020272877568820818548,24339485793635942417332294083850872,28272141502372123732859463650344112013785444231824550638128602818889790073,645089213195721132448705249867556743834307987495332876135720465018,640152699523757514322240342319884692319359779898432136545674637947,671417286112860429123184756788474676472204336732607564418789585532,651671231425005956617325126597786470412411506345004606058606277245,651671231425005956617325126597786713910282398583637762425190527615,28272141502372123732859463650522539756103628148588329786092279464663855744,3451189148238784635358821246401677215428698796005531976842093596684929,28272141502372123732859463650522605099624376889488044372415903838847808130,1450496941556089142454529896737973702650888702272016142364387641697629204831619058098591904387,2282725268429164276627050841232452013118903489800775185834432550443984438510269061,231605383187432437619584747182284310896018864611641265876900388312189280105095,3090490882948682055901882032662040151730739033006346649152929751871315714450961033,28272963864676248741633647853536111757589578809347856406800383089090409099,3451287879114874726158268876354236924425214926737540363577933937160847,34535439787402737398416,212688812456887237235283544189514461841,51428270572849313762432267386885574724329523261709613301412571,1897355626061918480265956932850996310063840282408560292933868386546370112371208929,152215023827184312238058231641702216418,126291994953408136719734472779670139642,421298987246639548845678127294236148221148833847569767234643342292,92085665541178270365921982667565519034531421008853,30830530399284500837718460707812310,1897358344025180859284173772362460688411139090654327217016592788205252510040896471,15543137322174362809323078079355198767590678699572599364896411334958741293106914571224,1871991435537057204225668920288,3451189148238784635364303751076527895463666770929361918782552429999073,252573928623278292400632431446867751907,35340392586737810581034520367063430148463298266969192074541541264741807084,1897367392822453464766204040068844223614730973693008151128081586470267963413804018,1897367392822453524004970754450689522151601392570359908835727688790628466380682236,231612009659340869819285672612786554569791292492963266027659841019859335820285,127330170322956605713323978721230617639746569310151661765595455582780915482052697544111103]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4200285454030687900776147410334522587779115159893521648979511690333683442601559717527521030844020076124750600312576860924015680641872821841937744860313123626009319377563312708015272540578935205265382934274301926779177216284513303821503272352934914405267903149779327205949137420306563532237480384109851516897715745733651652153160323375111668903172843310253020124358606821200883914127237525569032384026052218851941594019471928503537646270392246137029397363870519370741267651315225079762731189556802769244734486303630725889845677736490833015577544808783182636705059287782862698466611990764580431640802500620992960434759391077220369568901010305849723178533810850297764429526124491992643885343692883086617902777792538085011619341324464866145845826165466780484585049496370034533763323953375768579558946279566137843999632396614589397014390207144352425554200909161915982021294985409837090603729398653875451599545939881909360276054256382391828123154902447149967607560615721352437774612522917852759198160176545111584895666464243528968545457978685532024640757152719273830843989555000095772558789347424784872867617699440663215443277741856130091533048828376990489784254333211874687294688387402417898584615527436873152072577313438454764924758676376655861736481516988658865967364768080447357683676870885692606894686768813800304605610861068525992000993870244454345843528917236644341349564764973391498526303098390840141667018117038001520539125895245808691815868852721295042839286364952062233823039003819583615564913780257006411756820895013236919644983470253643815852803309454690942606569344844980632552421360052752628522374297626710504046411801556368364802998971286936293851376418492170386271356362449022297920493312257791113821017293288045836755505044753322957404752978746216363598326262016278033605602275292222832108298626357020311462035206899528905470768185413662757534918137890857776022230376336255503875705644550172254321241482472759979857608111637535019351444818401694131918690530704085098307538906342820377563750804854769258068918011524134416653576166524618189269982655924450445621848539737265853212981561337244917365890070373907606916309864450577299816333725463932527820945723324282174969472337324865501702528382835060654208231865392153539044975076051649820562403170309523033148873449679301903862519132282542149058663772255400102211766002575306326660025487754081619788897103761048126778830613427892923947628876940580618436731554867198757542235543573163228857291581687230368473765342336466263166087508478155773815516516176932943188909458814540394285440691667046489297425962183586228090916783858292078065570121265724487576970015110639033065469829106077659878281746771603228778032954457619581241413530482522308180262787011290536474358249845844745692202689641701103443194487695656976924785304085992336442336957908064496061636989285187019376668476167543247735518469182984011078097173243872155013828349401440606566838659649534138763407462385296491876)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277676490278799311214165520805848565965360486197509404141,2416744296976998177245586830831,421298986461992851725354002547431842008969329922380127367903229424,421298986461992851725353899077661731870584441724603863835498952177,421300191665526045968060691686108809613552327274744345055386678770,162184314865784846490311425783475123702,9456343615970743198017094544425111876889654776,3451243450491827053595130156984777935164724080406386930892344155616763,696970071039894946382862043457019874260476,421294367005523160402385283331799848324581006970312143556068685310,1897311299071446528979638248917273074681704346747834356495513661743467219982104063]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 98883741035262724858577072222551514015765492265874481569330749153609713392970415747303153803494185213974692500588116743422962895636670177072499530967026815013202166849191000584632801609981979269557749498842580357180318867054862481095934380992224797473950497258498784142000746409212806747763318171494991534953824477959087714271645583045610448134302810207455538896531936526297144948125285604368651724440949261511010899118837192301488320622750762163413830464518039336539339915685706939015683895197858348611584543866082741648998476940847642963448664147645165198488149039262638673513690479694039623262731205213406871208994328226359588287366118832481739875888950663199738228963613603740254239182863679353061000678960715568339033565158546819875352716643923079720003034675323080223221417132640010416352040573368647064261807634947403197616939826738569471624825474825298411281067061036099827385967459433439247523740908869375024801084775022253382200010476172292668389081742809676564053546759148981361874051401149684922337242212024631417373825756947142182350188321819251068019633982576790267072718332220125011262477031346030257122099602251422461503833027320664387590149525845415985329854065078063316484608858376485769909343533421426144174917363579018993053177218765465434572815806867130001477861427370650210816412006400106395583946612353273025486893974476122289683978476176278434861710638148547300699956553923878629473773606326669890901736109320183641987517282215411640382680612136887535478908226102547507228137256016310504627731395734309187232793820697777545090350523417059789485650267107045039618203080681689582303264118759617034632496398036823294702538824202738783226127620839921215729268448603360357137021889649567010982329036887219797719507020389411844422943934861151244967348603524546419141152917262149710713874681817551411027850897070454605350455159992169043463600453032517738908378881764532192959201294234260286594531454731314389427001569866295741230248208446668043877832848401449938240945410749228014984856492602495205334891719503924242186166810628843036397307737157651677023603035647437503740925135220632493155040921654861642944331909094126653000478589634944148093594153327675256366457907885553022690210601525014957254362598397828031307480875552269472170706010463496627186622154667896594989677083425621455509896794087033598269056491521759283462468879596770810115367986619072620705386282682761076791831321530901472494088488840988004405681030641903738147726097248669511711237153102151591209195686536781302210715343565366932868467466840383153717512416669117695382894022007045413250024233579162304006027533589402677128018423307898566234578134274151145379312847152878979817068439210888961428240170280744391089480657179063861552716301789218640891908839745874643996653749292719733468309131689157518667337605)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [25962603507745049944881226211931658,25962603507745049890820437423699467,1257883702847407281449993221656,51427216215917198030897700225941054085398904716606861061568075,3451222058932581877916582677597844933794606376091975351746979959846550,421294366515115607128311786741305900288645674393224592033921808025,25962752060549764136453425318508187,20122567071118990886444800901527196,3050356800613450082207563691678,534840407855200327624322314636214260000464684497883025291363661471,295012731564574978445981346,51428246235504232672138331790461474256454081086647537706645155,9991561500733936640761636538510826897536595621,51428246052920659908210517035305598027602096510983993513916070,3451282949229895760882211158206308351035478449927379948803816443262632,33059411797997385594549,421299188530733868334984339508980154845377694685635396172252100288,24339891873029890508270741239019206,19797889998264751588655474400474823,36749175161640532424393,24339961177118580614623372737951434,421295371390864625918057422813976484036672331383418612921838515915,421295371390864625918057422813976483898023046983456022133136602828,421295371390864625918057422813977052033272916458737863237611468493,421298987393824974205927581641585234851719218138241561896512566992,3451251682433963015520726407692095357634067930765998685534646033987281,37487819466751489390296,276876482852898336198145753,280504588657459513487668955,28272977366043351298099509077520898708395860855655031697742517670211663580,2971192714266678324347779593949,3486192698523052831414101718750,30831778362528642248748757804824287,24421288964529243737228144368989920,85080896313541645765783302704748050145,28272896474673568226098419785924522102212327099048911038736963305751885538,85080734004695224972493117330371524324,1677063053378625584836737272306649453737701,209388625302682169637381327664940535105904615206362501330711124357400421933323426105964266,156867727846904408840717657774124087020,141255341914541399662093959668825834758969652413593365579263297283616178470604199960917744,421287737822117265058717680491706808172801690097139254863344875367,28272909926673324302431898342110703184996446063955326079338718988923221870,3451282942601202762540141564018390319511995792546243193006236581672951,232141651653569310000330745,231612340188194860228244226341709436146122561615798566283602423102274613983231]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 296615311148635342053098226557944999779351892994673599605533511994779999264567357538110620190003155222310744924488921220499510984402883472654883655960637365075530862014840531183829480276785267992184741428247182270532712569680766684186583826812781572981512906518709534378864657237562507687425723277165285961308526911351476633898548649649521724320112168818895761611634485117553980566533571280244187428342319837507581609769647734332075142129375571307610430395649510241662420961040430642123357141766017119035048235163871550662351607866381907020310519029616046870592084055972403635563120780628033692207837517219156320283352552760102034771848140847616497618000754490992608537423307723686486963753814952882892984488647778805027279942366719658623984709524485135384357606935973337431709101395492226300653863214742178324638253661053112661230491849750787906885330244198387254509297159117767545813176270616126422229542595102988874846259467629603795126045481697118463021902282311796381945686957477114934566167915897753894771943078737287950187564694097863773525941080509131639357174906134571137089632310155629549394609941421968157913175040308188900246522123771994931622219558681083643671173631617343947882055926455257652728063671499773471855442370294504295720292158227034163042360327019524038156035358955658779147598598909728019489795217384875135437114580568814113524960033201878014258783525377797991651726474470545215342737044349972782152185333121822189202696847885966050291769521726341605722539443793172374847795166285355931982522385154718141112918287286855191190051537869995967113098225622813624313802072472334419569675459382648081516570921360937471491046125929549058531229021669427662213791125056087839633406295124954818762370072918808089808993691978834684899033009628307941093836057118200208455510540838040380288609457259061908242504916921547052082961630760375723080575656420670678552090547654110400843349133268733124404113399912626423713349843737521979395849445658875411787809208257367379832363324949638110155920807053001074776187042744646094176219289378952524494763684880795553498374480220311959815606868284458864313808473510533794265785795540147946105249082352493912317856163874632154202989828867781153134830396927620025416251652992346931179028085636466403451655943771103979290091740401699174142049930855886080976203304624506632665013178008887651165924999973688883937595473138522650151636624953855044352576514794209744776864082816927209608792791403239465223893119864100130288485009774446824600759278876431480056462567373272565828978971694082883443191635824175035600330576476630653442372813001946090981416256001594655569902963365963678420080206777288277518452779446399711020514080347470334608482244583180602898518771939562954770574318574698477745249581986757171275539022940606251525226213683039411226218600638747433150423306465482276924584647560330572455281765047114079269987156504973674551187435347395067484779837867537642026166512446562586152836062868345511044497730409031001744280534555656535358027606529055601942675268904810097272819643361114910132190885592665380086185610737656453581164470890972988599029368626)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51426725808363923957362996112244375006711953556468317350180897,309521759861331986184189998,696981371100481597020858298937996603209775,73927781817140661808843170131221896592254237865013519802447920,33832178438796863478068328027961393,290413120931959393459406970305750755715897916588432762170463578654503519172671,15543129918717546635662741658995655990799838942523762453438605439488988939760754931778,252573928385564775880719306025218259011,51427657640486404531012868995846738741358739038899672103958598,37192960009647294953544,51428123617904954418597552757220828169647830736019360903510223,421299991999890700417128437279084223143742225850642223144549398772,51428099097973377427285794330503674623208016478513051797993969,6277841114919443716877244005946582073023876071320569428466,301056327482821820817914355,51427755732175102862551891538899266195590997418244547179100660,5621570167838730514453131095530004782209109167201591321002323185809910,3451282950234845111591137411993898472649470438869483398441098353228279,2416730997464690779610332051960,15543226269498135136131878360545471594319570012131685272326117219900318223011580656123,212686865177129276496447943445840837117,3451251684643919731022140562777053703168948883315626661017649750653438,3451289533659439436262774825372762637730148108125274382167328817068543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 8188265037913461136695508287620575031524888088809676252114841383963363387473985622057542539900753020804005789703558020872520303190552867349030457119345271109462788827202625503672019179783619430791713976004449405311776609933462447455468734849194473003420904209596144165363213293062238554224550793955881856975261413892866715842965796350576416577236439325208482075555849566836185487783200737082909630305503154918096345368678068663186140368320530879659249157931809947005450106753180849921893987688926072255331477568570601145551452531945043722560184020687628535276800468479761705072714733456512281514472860234701710515462810531564569828244368135051417611817040959901088563071880997708356503834487555830804740993959722974782752447087221208510799411686226382812741498799363516994139737032735009339945185483024518393785848949879564963432630312696201031959676258108758624020901928205230990324609097345531657662164719455531274786925490906876246704893759448761086188927625894980715756139428667521047460547381791144589171229367430963578011754569702065498294088790091067559214461428809390991709846422730089558922937322958720783705115352557570040286461132363742355996515035321769595471618784584912526927559640193927859755611240532218242535712430800768256836350262440080394783663599384811978252990297078837178258089147990181076216646811589820098234061207253518808723615272240744994723127578574401154042720715373317569134983430771396455844379494226400070281370923196011375763988892980073713148365341244515842256111768590007346327741913671585584138090310225803784208277338768575887961323210386282637813477293361426520575087614534787545295864828179289098191962349095352451267108297118186558752648523481997476961370403159455686676446870306059391514255253728591951706634176540948305294571695971529219004633027379293456939350206842482404599308828504175556340643482955543841163412275511518928983309401064521309984146032046319257101213494521999092954127093675522070404496346795458416551004183646811563298668275769807211001731554448965639927512541187503897141130897895661037518855382182129896197201395931090399570142349943594470006764344909261533598579301232038068240503010765390304117928067368535396575955559962464997069195059212301971972734631411688661053832072880312808280724315710251487156539436960170670347435138408313220789476727852166470006987370925120997844921694872548588505567583291678955180716779105680453425009289225832147960493879993609168829654130289019703912671548121957827836844768872378287537957325817124669261849315362335483479551459498364821013477587962518711096972048590393112063114445345374602321597525140059068976369419017263476018902416991218024770822190149175139441881508537170183887263744112790610952657553163351029823311111724621587275322001266662921457713383285261753950122302283434159164182416247028504432571281443143224862582837836542499917775733404183139891792883947109877348529855711350359400)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421299188530856596839076014210429209772606520242365290692807145986,421299991901787040558885520830738164233823214518048876526014741048,309522645683363088961092192,51426725808363923957346662559118828882216889158620268074908257,46051902814934880374400049934358682833515924047895373559354013919118015220,51428221532992006053988783303862494540860984092720087821990713,2971186667128732985179490138938,3451289533056690559076484785159186512797003605580275370103327270288188,3644650234838872560057064110912,421299188261089490795652106779810705098632448584408364676941790018,421299188334685194986829225583854865711217332948669661653914008388,421299188261089483122634695429682812798889444617236656476398730054,421287737822117265058583859669015324251605105995225483355070839682,51426725808363923957346662557252847198681968641409236081753020,304684727138066730312481731,231611678348552993829870688748916218360898664621861492984228210832019540589510,421294166408043714268924552526950655034684906638049289640726150087,3451289534462810363714435407853691947392115551041139653762554126056403,6277733361326726584066890441014925274603715651980814629861,309522645683349901532937190,28558900526093807769041019041922025,28272909944781306594985636004279758710346238791794099100963056111808592881,3451282953449015436259808860484938950284389806087456266479224285477876,421299188261113437499979773624125472474616504881685427131658451957,28272990841075550347263360724979732797343798062523780351449543215170894839,421295371660634732424476585951173632665426723662799000769269775352,421291956108049218642898435684548207977427284304244918732421250042,6277820162831970941053008394264509960084819057126407060478,3451282952243787419054776538651003098444987228402422549410447748938751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 57876881856314895824085778188175742519200435880321383630647447966198608613791871961952233354458774578663148083483590724945890962172966945951908544581850551603125575179584828336179334106845130432809933634990119013999198403339454288596848246842433900317846642362447306133596491957606921287738189915560590433339366053711696735939408713074636067409940453519062475315371729606183345644897347896606029839033595665871263638641684872866039633426269897711224643772721746296784451208619776645705287570004257473122197080259340862506051045399074742673347400520964027546981738458951944144214668760821650103671993444986495879691516946512862126890800102652543319196308460738044386671476885728170162138581530230143721461743667518152757905729915153667779112754868848715032973069054681477751750031286688634883635536333603775517761390179726924364901593860416939434343941204620010691911318070016540459088806002367138688585051558809866134869372185667688163514942819044346372292523912720155766869579237788776314763696845199465771917411640382405481325983468859662911687481454307517116628662516045596565799439397782396742632057520524407569182313625940510250597581081340354409063196027157508384343798605161100808044948240994472882371122144571776459701574914485639139373975286496384875554644192879500225560026886067670135822014349458194038580399489046178174830662975190099859510039265654633102016401159598907956192900310175554329449898413264498415224783751100320493010163421067264282226879445870117543949517173312254176990364639629980136324441117331283949416125805252293737401930258696057985719503308214115812457699843695158208241146234924199082338400300052277057510682256589212720666227055982520740448839708502982899538999149307261976305189116933392666046479616816898676878741621911936183106567554877498671829720163271111244274617580889470459121215021264452571777478846927498538020801651655546953326214037968260603861422433982250535910984150065926512192802198621050567423634318294723375133733145490938549490198645216001998593330886607261509717107670716286970359975044894082114566303776434142219647815313735978612319641311572235398057817465277643456772508489861005251745216489991598542039331582161196096348237013421790074187893761679035375511047275782246747560873826313473091890273388321167167513844066130320617190708342592282183991971772696500054893801810568396637979943557209661997813531019777133303976122377048258684023702786767355464966468910982509061339554480600892042345281256475127961913864786617791088945360150308091568343246630454941798634377528992526084347036087704398937609022112005731698755352710635215240442349607307907951167565277382007396381843386818943131665577217052451818826178582375305240056601571567423701018960174359596031457528969434848181137158876362744152279576267545567632056299663861757766627372210758747256749997589313772132941362398982161543311936450302701163161853901066836970257130583591741376736094534687806365307211738559313363867860481080132811865099733276125894687784624410)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277820162831970941053008394175368605849714760300272467196,20771683422316459934362984196914430,231611125993140993674645764574822548890684181805676921187087595997153897397504,686226827128751283502579479436809284760410810458187163168926514455,28272141502372123732859466574373406063678590690509937981073002520283888921,33751197367694818747144025395969407,51428246052920659908210517035305607931122410794026192706911674,3451189148238784635358821603317066172478838412019124089129449789636029,3050356800613450082211859152318,421300193136730745396302992310344628570418386512473877724718349759,51428123599955156684308735841572721975434621759360111393816001,51426725808363923957330326344779002390529914282367330496036290,51426725808363923957330326344453939128745911489185168059284931,28272963881132700679879574548428528996906014263561477781224956202480221636,1219687656266128356013880578235401487007175,2971255582984306988123725282760,28558900489821015503961362915048906,92082364671494876976240320940938712678578795757005,3397321908036597558812127498654412491495758012076034039277909734800863,696973397761173752458366480077894745865696,304677644146848150045769185,421287737822117265058539258175959807370282559871359143455113526774,28272909954654535713513528281810250103930526250930094149346900288459423223,8544962707468840925100834675206467519053347207005069190043680617137195936938082665128414759796223]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 45862083735679766618793961602716275825852946222994429076789301541401144791251005456953110612846144951547060670167980706480468805359080628709804679383708304190537482440703907546934253463122199142764826288419856197057379522054056504504030010177146559347649978205737143468400283700511985186901031356991707420007361425735493901100934203876353399344754411264151810748864472798971166711236137868283384894336881965729866914465499264869050935466673217817467694551508020667445484410333433673312532307630161911291078079583031279689599443429014082335260139065022572765910980910583618240123673154316412000415681589391236230943799028177604640136562033795221225756970078950699648757485547455092319887124870539553024691712417437177892862417369013732166615727157937996469259728541566906853568835600554866856232827825696224774911391907921268952853345836229793051115052216679192505674131448494548242682605495502217263948934722470904383581566534419169925473634368893840559828528860003336066691974331779293462055625086785982300003563256450062005746120307767795420131970860837555770511002325483170244183296007622682276291237243650158663781341338751028298153685212721656489693539488223254413401392281308549796889586294618791384344172820404196503034578479601267834481617861279056668753232385713241167103961928966855075954902693480787212660234011831233520433745201148590197961124889059968027331095510791633590010155705510759331343402578687908969814268856449085492978530014614249379583335059409089528412066329692919614376356161529617011847655162176677875541810966174389318470614219728213451479472422122343430060016892915712513866175023629890836922967406484178000870893988109610412233833425843129006804488381711043380350900464763465108074624361874292725614805833169344536708203753264767237140026343167494345750110749723799283635622966751539589585881852817253353915671097362101415418428446220567992823638702803398330089357941538105864872134488198502502295249733330177751655055599023192537919894566230679283275003203757061753584071141562621749448278461878310132011660443710872018151179168971508553285543829238528248746623048903658030680965054855041412419946771882273010298651879255022500554836429355899028033607768418642813851010633458017809147796989306917985301215138031181140283049549779905948829490789199911350051126780363942545658325212067840294543144568271538324409879867362494443651063493652470007511509256771745138569401559357632361113348412262939390690798951569959875398590234767212704381482297374552917038372283504268704884335496955982290775493542462588981730057269580603983491437575729024883812394363064943694295427053076457626376018826172108345071854208695365917678556076638948602952218750693387054245518528247953071854036802060325484881573515848286405983631401632083686844289550429981542731271197458124574954153917413130463843462359656351942114225129375812885222005720673830171438944018685)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20284826335856732030056890752548394,3451266495993059614882197117921667574591032106033927101093008825564715,421300393685355912046387913910030700891333269989919713855961742893,421300393685343939424974899153324776305183658199422692456569683502,1372183344897690038324729412594915185966641,307103758846479370974969394,51428270572849313762437713233740560074223195187326639686991411,25679903520584933621301,421300394028506206423941656785352039603363107814781335119363751478,51428270683597158048271525288466332332936983749174867736313399,51428270572849313762432263398957841917935363758764861099523641,3451289531248640030059355633008899930684759685398196692266830164573756,231612120114222625308340608234492365169500438063828502862852401914776084463175,1350403942564537833399225727999505953963597,305894244352561382026788508,6277865060162269746390655855118881296604870114119353548446,1897352007559129814134649005385519557546113808807271441961015373311960254457495240,696981373372111472629845386413493019754199,3451266495189517032966740417485485327763147589932011904723747595009755,51428123552052613509926366183255737250411453642028668192472924,3486193909219849949115162050398,51428197013063352199767050899862574474488345823484349453877090,51428123453277390637101864985327222843001355071230312314748903,51428123453277390637101864985327539765322818685497719888199666,28272977359456511151198315182245372796695884139110154096661929791494995967]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6678984361868692931876386056120627477566538609925369799719025983675105959796960411254319806208064762839649521506738892371618702489940170916994591507779529668381404951606158532654516453317828494002103158689866683297737169481681170159074654557625997337993799653167569829986613172855773602029114719638253868874742431737756610022197876949592775019727174240007279783889190004774308646882524679493783328685572272649071041045809104274964654863051579875220367083781826843271218687105190764242481622853569200308724882322082759953054694166149766653542172121608745698914578630962981360736163101947675256310195172303939774522585571405462436674143155824866511370684408917821162092093885186937731741417817641263641227512399914058765138331693526015068141229892864004849192899678185173445946427556226342556751333256891103523622981203058445571679747319790571168768163246828324713093547056616074429000707267498883656090264720678229271062902755274297369934185122423867312507848358476308216688250775311278569541057978953188565680836264118417101462880033991375498201250264766417163315912894697619794289969723140717895382220932218376841359482110222027107712150348696446060390389223890529083949964034180064382805266372564633778596497898578858533901463446243433893132553237215397472542405380362734214842329635861526928428386245765576568370169857883441412392397654274106242219464525231260892185590549703003707258937366670497455854786804370665995003557802460006492472279929770740080221179615906274123122828205056639587491295949301704240083729452516485921507498681868973377716440717099081383588864003658298117560111777790070461241495025351956174203710470716066260284535677629436892487521996073617088843819941828641419919300194379454977659743932773044471969940568159643967805737357898518546779169237832734224507095556188559748812045680640488157440409991184019955518631312454986551990564343349829515903456995405032342054998376795272998684303148495730845051908040548259520705023301104909386668653584441700059880958186185774465374124036614357121168385574036162083996328202017151262508596976494250069401338813438873139996371913855990283517171668955621569879989087938891541501941821398975745022162743617987707097488178099193804049801759587862754180838428476809628036952839663730944757534294752954817842147836125980449359563629212247969982629113813421506539800055580952237001321620056645425132752301740608512440307212151379927806215722290086972987200259995613282521914681180499831082100306488932795866232835453469742810634632556854431484732448843748121900875349580363879638588525066829571292832624240328128587629722287203602336216099528155391818313947965884567425481298158127327461236792696732349137961327835882704941467191176362847238349363854838322354187213661653024531693561389168625109490156622076788146901693785347982600598506484094028074227754195501689549438544399307173835390011963363811537961753600094313609679012911760773869421366409354038655084705803537150604029344966847441762515482381)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421298986461992851725353969882321380804245262664380965321838444571,28272141502372123732859466574373406063678590690509937981073002520015454236,6277862067006916492701479130286323040408709505426700288033,6277865082450303531049812686036846822971977804914627625420,766340949726839568651203077560226175388125628407398905,28272653807186615750982030572290373031083087318449822391019185978607583738,207399332809148717558000602065007905111950387944864036732948746515479452225001581095862780,35450820528286459601633476460725905616740788195196320488182682669756105214,6277865060162269746390655611373372828779525147913274311167]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3472635549864380408888601855299110523904789426320624860070813318262675600121319435517418860303886007511516900255841182641395337905141229310767216461188011809934427680851379556756506573397243982966067598129311180022706612323618710688981887778892860759734011921497118718497535566363154702756935344917339115582759463593552722919261503820277072382297848986232222793396624593534421514387570209465959022889938439085788027420039969958107609347388299237767783005037190497167516204721895536920767699325986904767552287425992997584579853256517299505097410797500542403692585854552163816896075354096491381426582409801499923334780340181282962144435837229523501664913163040525154577323960445744176829304333039143420366965259692770854312842293875443334404443817863329913218789206695525216996416648190589916569216408633801298429662506057528642671472046946294893726050788628058799021288524759510736405378298049638167179177934604150820139480628929205399805536789181122600978115588681652458620167228410062241286509773106333616088488748609325834845560674550667179975445949640385918685871387744804271960384205785514299722257423705062990350598721312694247164826545396774768146817721627214145411266608002107719444343662654950744575174261920107155208101867964247603278964151472555793014879676180668518347637296195628636618224800824341381888574059333302704934691528410478970897634857183846682197657040189982268083684814646177465720361090674844808630290496678670381230947643485746862214686543238972921159737291377061447832215498483968388747699491148932190355927714833152546705418266322206266809810468751366848725594727972404089231142519252511571146377396059404399496892167441648792148490758425522555611401380073604124840892185133633401914755422230785201611811100335087703068550377029871633562416154114686296178032431980421761666197856296705192726397773883785105046305996065550900516545125856121543830985249471303742148916053157422105881761287124983673048409505835463471460439098950933018677448932123726753717362235608479699087382259375572223688187642711893114945880465402771674994579289817737875742496741840501167597065108157576081641391601752586336246820371941142832693681911646692637784605208066788649983611528270005498410111962644177875624549334557230887230604821274474215899699515245467636223508552094160056497546801045637266853680625317930603215780612447028844140415764272959915670123620134748591088334785370513740698003043060662400893635420720895161273475213050202964497617164866941536827950548192330810564351146535174182450154438848771817647835435729260329866356797191642141589889577435894781879835646370649514474967607883818425639667777591823516190900042449823154144054235544495513403958121055043527374228546222854343029322676954992792858808511119423948157406076145853859457395621281712616689573410267821044437820825876010529894944912922270178093990070923422354043487130943785722287036847420334955027056623517)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93544669304472197759114906279762649510981298733908]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 341 s25 16896 (Replay.Compact.unpack 341 16896 133667683049293115006919226725748812844787682171105367191749897341911619562491689276422113877388966010860091131947556945689370819423047519917221315563776900371093340855939573507059076112426279058794029562807050560550620582493183383731542672253900724446866497091715888563835028389941723015951831401387063755395459728415526750990257240632453278518652135292459796767478739868158376991804691380736366694721692839159984890349425935543033202418491141931322239321263582814870840557074135161596199489209463103606967323113691170520180481118457124994558118162534556250642457945435816551467437903713193835799641104809770282398555103234890194606384432859709279616371066117710417398930437268244491589788924345812158179869953464876807067501810742894141169700386192674080346969612442081389868090773311075043629906720699018863851377121839856564085257810611626848483159710933126577412817934308598770772282352062193333840166872247724083247940194592557888491336670965272558327331257112632920198891064502825875654304693998125483695541187292686308486083689422885130651805889191894571539162804508659041500038036716435850460392666001817338327191713427981652866982447652416178540527363352848565091419646098434813134842166698197616359211288999674334656089965797678559196021730099881447595051543495972198191588753446538106942086609923198398929363221730908436429642990512041467614526310277840703530404789444448209684336509035745118183370949784340138422713602314324427433842769569300930223226488871000489416900320593772414788176395437118870021432595737880125608245553700055561219584967794726715999927386436752318572358916652993194664260570191879175958752101296087282012740747937966027020488956928043716596072868065294959693749515149797377275472720275784039270619293485795702354880838833078092809630540380760011518975652429483138460048205508355458138542795530139176569900377687525369)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449656493622825146024499456432071520550912 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17236
  rw [show get s26 17236 = 115792089237316195430841143854647028449656493622825146024499456432071520550912 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449656493622825146024499456432071520550912 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449656493622825146024499456432071520550912 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449656493622825146024499456432071520550912 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449656493622825146024499456432071520550912 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
