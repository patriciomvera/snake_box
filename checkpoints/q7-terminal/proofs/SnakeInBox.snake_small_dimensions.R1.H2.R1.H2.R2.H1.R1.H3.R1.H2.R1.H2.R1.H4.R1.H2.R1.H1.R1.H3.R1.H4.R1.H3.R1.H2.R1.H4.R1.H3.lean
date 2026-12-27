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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 112709673787525) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 46731190542357))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822230220957683957892))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 87421443301523))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119307280507029) (leaf 101715631349911))))) (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (leaf 50029725442067))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 51129237069837)) (.fork (leaf 51129237020685) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122608365592727))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 53328528793629) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (leaf 53328528777233))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357437477) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113757855876) (leaf 1368103))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841275035683) (leaf 56627600613411)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 101716705222823) (leaf 128105521160359)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 33538393350181)))) (.fork (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)) (.fork (leaf 103915460059301) (leaf 103915460059277))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 103915460010125)) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (.fork (leaf 97318524510375) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))))) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 134702859493557))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (leaf 101717107859607))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280857)) (.fork (leaf 9150449853405299277976) (leaf 1531963)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 105016045559963) (leaf 103916399583387))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738221912093) (leaf 68723839311917))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 69823350956091)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 48933703852103))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 7181279307))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 44535523139655))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 101553310987325458780586000)))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1728595)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076821))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555816989))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (leaf 53332690034719))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212065))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))))) (.fork (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 7718330451) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))))) (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68727732019293))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3457297)) (.fork (leaf 3408153) (leaf 3424537))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3162395)) (.fork (leaf 3244315) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3359007)) (.fork (leaf 3490079) (leaf 3227943)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3359035) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3162443))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3178841) (leaf 3359067)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3539307) (leaf 3211631))) (.fork (.fork (leaf 3309935) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3539321) (leaf 3187075)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (leaf 1105931))))) (.fork (.fork (.fork (.fork (leaf 1138823) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 9664323600) (leaf 125353990062096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 95668115193886) (leaf 98966650126366))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 0 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,310099059052557,327691245096974,362875617185807,433244361363472,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,59379802542104,332092513292313,340888606314522,464033908625435,340889143185436,464034445496349,393666775060510,464035519238175,94567933251616,94568470122529,367281180872738,376077273894947,376077810765860,499223113076773,499224186818598,27651248167,19596021800,23354118185,27649085482,57720213548,62015180845,53959954478,62015639599,57718050864,62013018161,178140481753139,230917039886388,195734815412277,178140479787062,230921334984759,230917037920312,459649822396473,477242008440890,512426380529723,442056560644156,477244156055613,512428528144446,459649820430399,512430675628096,477242006474817,512426378563650,28725121091,398961164933269543421546565,58794086470,63089053767,55033827400,63089512521,63086891082,34536232497912903700556,204530908565581,239715280654414,178141553659983,239718501879888,459650896138321,486039175204946,521223547293779,521227842523220,486039173369941,521223545458774,21745864792,25503961178,29798928476,56109797470,59867893856,55570829412,32174977212080062009445,208931102888038,490440443531367,477245765029992,490439906529385,472846644777066,490439904563307,543216462696556,208932176760941,490441517404270,486042931925103,490440980271216,490440978436209,481642737930354,34536448719079703908467,244119770468468,230925091967093,244119231500406,525629111111799,543221297156216,512434432610425,525628574109818,508035312357499,543222907768956,525628572143741,244120844341374,244120305373311,525630184984704,521231599505537,525629647851650,525629646016643,516831405510788,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,33020809357,33020285070,26577834127,66311590032,67385331857,65774129298,65773605011,65772556436,67385397397,66311000214,66310475927,66309427352,67384742041,67384217754,60941766811,60940718236,56645750941,302267762492004626020765854,274910391472287,266113224183968,266113223659681,274909317206178,274909316681891,257312835670180,556419732115621,547622564827302,547622564303015,547622563254440,556418657849513,556418657325226,538822176313515,538822175264940,538817880297645,279308438048942,266113761120431,266113760596144,279307900653745,279307900129458,560817778692275,547623101763764,547623101239477,547623100190902,560817241297079,560817240772792,560817239724217,543220758712506,543216463745211,279309511921852,274910928015549,274910927491262,279308974526655,279308974002368,279308972953793,560818852565186,556420268658883,556420268134596,556420267086021,560818315169990,560818314645703,560818313597128,552017925607625,552013630640330,30507002302834934255472677865918669,25962752060549764190503218990452943,3723878398533908715133967536337,35421856170492501987539,35421892403824187412694,295012731564574974149791960,30506011840789485172599468301488345,311907879299243541086212315,23909610725211147210972,2416152798,4026765536,6174249185,10469216482,36780085476,38390698214,40538181864,44833149162,3490025708,7248122094,11543089392,37853958386,38390829300,41612054774,45907022072,402469848453369,411265941475578,398071264547067,398071264022780,411266478346493,402469311058174,402469310533887,411265404080384,411265403556097,391706724319651455163306242,31289353326164871090435,33650536567599693697284,394124871286943072905269509,33945864629959086248198,200133935993095,472847183614216,481643276636425,468448598135050,481643813507339,472846644646156,481642737668365,226526510551310,235322603573519,222127925072144,508035851194641,516831944216850,503637265715475,508035312226581,516831405248790,25962752060549764190503219527389464,110874169626,86178107675,2476177510334501902959153615132,37635807919851809476896,93181881081063554290827707446968378520659747344675,305892768649057683332469029,257527913381994995692802343,2079965361398734984301899256105,3179184782133857213496648732972,110876397870,114094936367,461828554846805744978694449,473913975381508598435877170,2476177510334555939557612818739,2535607095586705494856107430196,3723878398829110705291095970101,295012731600610359648588087,2060145022143449308805405741368,2476152119350389026210031046970,116243075387,2060145021258005580073207730492,291385511383846930658562366,36750364204313750999360,20771653705709708026163038458679617,228513546299462681098326339,461828554846805749273661765,295010370147117758516138311,278084965896596592349352265,3268312835528038054057002471755,291386101679666085457367373,102823137615,2416750342639168027681126224209,102286266706,113023684947,297423793991242605182685525,308311653576219430940381527,28042366043830084112729,229723062631056051436032346,102284431709,3773395991840173693419877044574,696981374102783336584288512231770890441055,15416443854579744614076152982016352,110337495393,478750269027835068952154466,102285480292,696981373615926277934134157719443315626342,295004909280271238586569064,308304126367774272855937385,2525627403204806843238224007530,2198811231504886504404969623915,162185370026511246986551563982979010924,113022505325,2535609513438380717716632736110,37783417958417406103920,309521760131528172886528369,3783299521305122794240196153714,170161387127468202615645079795671437688,470287788290532664729211258,105505984891,20771653705709708188292620749050238,67797605706495997883648211980384342402,309522645683378482124132739,2416744297419774144189433155972,309522645683402684265075077,27009186215327559356806,302266581756288517379789191,3723877189608053071708579172745,461828407236833154376339853,3763492480381354750471275680144,309522645521242297663721877,10304702164991478401066422056653206,111948763543,301056475002715806500065690,309522645683343297752043931,309522645611327497235796381,309522645665370692764242334,3783299521305032704646872273311,10304702166201142054406405964435875,20771653702081897369456455469699499,37783526058004213338541,111950074286,3793203041324257920268678074800,309522645737421677652578737,3525797111177821447951515521458,37634727005355653271987,114095002036,295012731672674566863458741,3723878399419406515654096589238,2357267556681259363553881133495,1881880445346907620353327534520,101211345338,302259054529800367040696765,2535609513438380752900200042943,297430878405763610013012416,2535609513438380695726400180674,2535609513438380695724521132483,24339961183164980636176186984206789,2436495720376259463441191571910,36749283289814641971658,309522645611292299977789900,37634654943360616010191,114094805456,101209903569,2535609513438380711117683921362,309522645683349892941976019,309521760131528172617109973,696981374102783336584288512231770889916887,37192671561568915329497,302266581756288516842918362,37192960000856571285981,37488324078818037895650,309522645611314291016176099,37192671561571062813157,33650104160455031427559,36602664210315653419497,1782828317094343950865952018925,30830530399284500837764638853992942,308312391481982579375968751,4594126867935236595,3773395991840173693417729036788,70456386216624323759461067773664432632,30551177281039104840186,23041728506159402222755218484400635,309521760131547963826409980,111946928637,86177124862,2535602259293131199580342620671]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 284428335156197012109395194459100215399503077295918043201238184493540424230609623192496990692367948192413807373188562631763725791134467880818126679070541269764607514983075409005786193183430249897527260700862185610453392110152417882845470049230870313883991736327881036231342705899340448902560411348031743395190658810167595664351921911068585136599331287536668236588999730513977045268611443798795788132611645807992037816897260350217373485703805362293843972621164158930958825359639625348234443442147585132621830391542704387720265604776839591377949016221031174358733806106543679090097112118773709065559229187411814573350143839129137423682240137200631453989098651434456686626140474011427506175637253794287854107527210447037058432637692163772163880912750360112096627847083752977907744236331604838191925564508650231899805956288438770218592543853735983314493197667900450367965273764826141318854183112233985056903862550448847101628150645225523076203969383849661023436834384663699664664032379870092566345676501588766849264564506231400592837698452204007371836689221873386754876000867950061162817858817378601898688207750646677452801533891567538519073320523945653050198563195741858825249370462618279523620819746647286479488924546608739966969964753058833366771352733995091679090711467129089571636362379174299861047302516701273298278139584718941010500162220060147651400256978860685147853743292634717724583559717128900991529993649853660153998938934902489464160969135627914656376445808309445289401882358128111324186282321692668505844184358285746432734249393111663866788544591045665780595447784735948870880176990092282988419790455098880243860047742390284637189691567800508562807449287402133700750602596328415746506108228776953100420991083326143817578072308805424561737065231304478879675035989666659682540667233131349020056934471329493521156405568184899858608802119102316658637270145334156543352102408289622114420526616886262421719978025810210842651935879308003657015023589445624876219830786183541472277422894512271715680203847319929868587566467452187327006446459049168436051014080139736825451118698153201921749312011276194408148346691653914356558337117126027824909344927905080221534646897138789606014732676034387679493741512494444987711505127213791570282770276735254931517805981637870590751336558985109505434032134529344404012996537425421612082175041438251290090413303264026409991671463525839910578598776958684310713349529137131605147434545583853440183521935081240928987383130701032327428489565357540874359101778599009999105231408628203043302570221978556584013372369831154737437436224814708933907147862628078027012709193954170638737838776688352259479171539263224673718109087332081482912343681909597306324833140374773091472518201980765731534253112204961205218040581478901779967652092765773077718936904024844011347229352680785633676508347338216332844640083480995577898267355516775266174936265435451157696731540353944831560398566777191957282885076191667278159515083648670705445585584231539823697992240355814574774904123128079136252307731780671723040431840234512383238523446273515122030853922778402927007299974970378204716785410980533977804893413988879850295932018525068230629610399941283145114495586401491265032371141980954671439165346345887969628800807692951651688392003086475159583437137514864538990332488450353285880567910386998319363622173392402652811572420548056532012497041538432371055364748672451448457904776342482529803080577265913033882533904173106991931193946025550180976958092051544107180786182418826642071689361178595989449095610144948953322306178968997303300301160656404934096616207831078402021355485200720133161641362958635385125578649115322094185405412193475919614786059235766711801611250190899053791097040488554570788145635184019125820766268258058261698116087710383408255137790521606049989556642575317414281783410923230671290983620648381387765629110760607071236754500202722084952955903482538395419101556397793246011728547450036729868534658993809936510916612152256452335785268293262818812195454707600036173120005642670454057469804783510961037183229555627740002670530100715279949834003629563773742874268047999376081193653316987200091015988167079224407654290195960326105668300501919869907637694310613404835725438691971535222587469732776508417442747039559502794755207495036573322743711414030647520515355936296046720770725314265190760450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115170382336,94768239105,2436495720376259463445487063554,297423351269384840449135108,461828554846790351815905798,342131024789609270453867017,30992789678531565930422283925426698,3783298311641415349487571767819,30992789678531565930457468298039821,297423793991242607867564563,101210690068,479958604479581744309408278,70457359891139638563532955323616924186,115168023067,3733781910583005487027845075484,696982703574227489305465605738508566008349,3733752895034952956850416652831,114097164832,696981374102783355927101626065835537732136,2535602259293131190784249074217,696978715322273227601225813210044405649962,1257898213499594034883698889263,303466651661380148934578736,3723877189608053071699988222513,27585315141253940271372237661835827,3723878398533908723922275439157,3723878398533908688737902826040,28558900523671824005096054492926522,3763492480676610742045980365371,2436495720376259463445486867004,25962752021863695313052498836361790,102821302847,696982703330828645146361929322973008728643,3763492480381408725488492253764,2292419178002394448254877134422637060821578,295009779797226819544519245,30506011840789780536712618435154510,25962752096817538850997489246409296,111947453009,162184964378319173067663356096038965844,113021063765,3763492480381408776077034000983,36749337333016075899506,257527470516024240295744140,3179141250915274771736566305422,2476177510334501825987165655695,114094019216,309522350517430315079471761,113020539538,86176993939,110873252500,30506011840789780320504639868670614,2416716485041508486718147039895,3723878399419406482655862362778,30506011840787714231125196656087707,23041728506159402222755220095013532,3451278015931227928228014525119135557260299455184226055175802694046368,305893801864919384413311650,51428221658716224063413813975782055440843971561845539069661861,34831632655246777520807,111949288104,285340734711801393967174332,696981374102783355927101626065837685215934,83086648750900355681845256572353123008,489630011036498777707057867,84415795448678549124482310457865507533,3723878399124258614864468775632,32470161148251430589138,2228553225847625515833628431060,99063206613,696973397761173752458366480077895551161047,2047375332365407684828060050179816663683803,454574999821002989960434399,29856974723800339718409370964759264,37192743583977506771684,3783299521304906568672933286629,85080896283817780883480220993607144166,10304662526724178028491843487175400,696978714916565614411619260651752140182258,3733767409819642805337719968505,696978714916565619247766071659951260046082,84416120135592052156078966266611766020,85080896283817780883372101615322370824,23909826915584906826507,297423793991242611088888588,302267467254038449236808462,295011108088938300936131343,29856974733472189105270564448539408,33649779844097590301458,35420667275173707649812,20284846164662158320711406885868311,23909718829193849738009,33059484033738884518686,4540129834176254752,32321614270791040504610,24339961183164980600127593654915876,696970071039894946381681397786508253991717,25962752079892577412450068075025190,37191554706249824998184,3763492480676610709047746138921,32026394321216353145643,37486702611429177889581,470287197922664710911759151,459410703171527897864082225,295012731564574974148907829,25962752021863695313052498836493110,10304702164986902995967419068748600,680637185043761743939122031412482794525497,30506011840789780536690616122512186,304684728561435151883965243,3773396000105323967916474635070,85080734133502650030519274997690798913,25962752094399687247816819125556035,51428123567027524661428130206628395215783693019368023286256452,28558900523671824005096054224491333,51428246148714055180518811793043739057724001868851646013805383,51428246196610387731380196731892721615544890344070763623912264,51427902914614251363346383506532014568269068666845333700907849,15543241090885557458686645149376894127571298226469133438320345607833033480784271283018,6277847121326288364841575911604483489715744788964155757387,6277865080258407886976634798483707907401490321063243846476,6277790239317188036767273694639872963801549025155599995725,51427510547859457323566446981341805765872021896043078121067342,51427927416582145507375472199569478472801869420929083723649871,51428246148714055359060887657609861501977254599656441471996752,421299188604413390376393056311081334783514707970519068668253344593,51427657649470620337279899071959032850720837524335675514458962,3451282952444850801097518277626360900410042053275285801378432148214611,421299188604413393664281113020215643568983591142814450533966713684,51428123599955156550493372956029044372490536539698275623539541,51427927416576663761187329691761781039426202388394315462120280,51428123567027525731874791432729656762598944352414982871094106,3644650234838908650420291539804,85080409446555291025279223808734008157,10385831803405642649075439992345447,30108185147923100734312,32173968282603196322665,33945143970446965805930,34535439789602838221675,31583672463447323906924,29517817253581004346221,406215605132538870822867822,340930363831959589640278895,442485446296811935570006896,360275538129070279925764977,442483380261475680100225906,355439244482743809409618803,423138205676134613663028084,272040779628476411782599541,253902021312832249476518774,406213243949297436000260983,151133585431458815287268216,308303240906033340366492537,279289906697023172663087994,421297581372121007708922299538298865423738800721273383381560628102,297423793973223807016080264,1257898213499540007081870234505,1257898213499503969488221246346,3763491271455481050856539722635,3783298311641415378067088446348,2476177509596668168808595821453,30911660032861337989466484223644558,35049271596843900279592537636475791,252583825181264243213455123227094586256,4278468280955347790035913347985,4090301392622498481251604566931,115168220052,104430670741,105504936854,475123491568991181428036504,106578547609,106579530650,6277802213400281094816470782622813620654454139286025311131,6277802213400281094816470782543585458140189801692481360796,6277802213400281094816470782404936173740227210903779447709,6277802213400281094816470782702041783168718476879569261470,6277802213400281094816470782484164336254491548497323398047,6277802213400281094816470782503971376883057632895709385632,6277802213400281094816470782781269945682982814473113211809,6277802213400281094816470782286026228204344792025005265826,6277802213400281094816470782424743214368793295302165435299,51427755732175102728736528652787552310278815279274308230091684,51427755732178026401044438109470282295381339097226514634019749,51428246178643781389994135958594670082348160247312970282865574,6277802213400281094816470782870401628511530194265850155943,51427902899642627430889863688860538884609125858006942618653608,51428197138786473681550668491489781465413655881576662021608361,51427755732175102728736528651002700265157468263943752293028778,30255578934535570723755,34682797512225863111596,766316834726783481018511732945763189234415264917787567,309522645737428285192541105,37783417951811477476275,32470161148247404024757,421299389398127102664160576533504744971088358494286813255607161785,1198451700629332496592531133373,2505885652097600298778958631870,2416677798529620899475105158080,276876482852898319552910273,295012731564541987458782146,35420883269812655395780,51426652242590189785139665434879455616989445575259991235793864,166173459780896683451945461498086233034,291385954105665107338073035,6277790239317188036767273694966689134172889417728968790991,285340734711818994744169424,51427216206937001041797664136017160261022066852605828707292114,308303093296032159240262614,388084079742198385351594967,2476148492572930182314990343130,3819512132756706268,2416735833167861145145346495453,231611788749521431574341218037205505766098486107704863909557112431606758282209,2525695107773648276458404778978,2416739461273719756116578145251,3733781919733761615448401384420,51427927428554767098796190493739336956788520307361151760372710,6277802208284356330910658505642748021465128368771815085031,26043881732822558899625518589285352,20447046011897116604632826269275114,308312981777792936201655275,183777976401605026627982316,3451274724922064239965733927813783937089941049053514708773226521990128,51427927428554767098796190493739178500463491778685964672472050,249913038346299138246847887147439756277,167502525477800362327216208234809529336,460619628919076135833965561,302267467019816075650634747,2416735833167915194939288753148,27156778182317086839806,229723062631075843718976511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 437423874992056506764106550522972043422703360390280508394969051193159574271828938535016118401748480728894455945235182883193696442290796703792546750808337212022046445812564861751370728735379925379759350892297652666286884462677821748803196417220922078279312387431596201459530895429107115340148510898759025237219804148394499675864074514480374552576499644461428909081308101894582552411790098326928287601496944722654664765045576442439105427801651200067800546539476527521496350211530449281737846501844300267808869781127294925303498621262931720170725997900964975424888782574879239143844471613762452172730882136791068472850254928652779934676043231484599215914935602327587859126748892809899828328550404374666713834604158103062827764420401941177426882109555237377260497363177701946507368871012661628895883417895428638640789383086787134612080923306792191122058592581578334848485783215420097689590185589041666626092226569246345455952093072622914750682135832635858569314580462829524093009705172364758441159582040168753059254359514281757106143834802716790226641533208845584249396242284392887167819746551419463248725667277082154424894630621952787578589016201929539151616067979131841944693918028554568815321056729081187387480905443369084725965322138508487537127260690349057400585728397325965468749789602450487031877537613121626992184179269458870414760989717094010913062065430444968956299899974409263213997709179022512790673361093325720773459206378995914043664004972408613125006658872335376477505552403523174524512006653980615670622247890608747542505377676313251687502324749989172385100492885824318853789464424977726126117022022041618335295210530028525323124304715194828049391982474886601815956846736989571611697826277633320635183820277612134151739505331741035227354229987819109687133410875735873061934466690517752320764715852104420334134524022167417332788956508710282155320538602121979516449990982128742305473075451336860427543048896163652402897187843779619398613296817566050838716507242617949929126666125134130617336436902595275451020247145205246957145025453128276842425037816401081779856189023345651106166606635940767078206604353096615892289312035613736419846029451371811719614840758141820144085538611891547642356917165474642082132461349230142089293318536375859916527559303238890476053900007557239547025879065317684792549741312784390985275734021435248009030700929558034713805431665335386371257755847727530743489795677719206726072331864585827030947749105850437478097286406767110302501810408051893128001395522524864218035381822252380920711788125968515578727571227148285952780439543169083866716851088748613911763370184528374936897983231347980964407401613519933149284395881461789466566227772107354811610897853213279854103608460151522326652936059296098110641840105762883572738622409757300394953425772413842777458231916834436207789933883244968721851140271282242145710802081729991209292185653846134525888143452981177844687826050451721059710205714072798451451324831827212753953984034360721631893799566915278825230048208492910063701607670407842062864686608374099506761051547314896532312312275906523111060005824627160726226622781725655323072029399616435241376576403823878324017462614044295435790036905024918708349447674063648970198693010850432799938922119907695169391514375308601809019345090699242995427084560433600512875839579917831666513509499923109570911664476002414879722818461489712554877454685882424877487895648982027813584681650443485674426665194183725458830616535689703706908694256799457166209945875425649537129730680939839621523605192705979086097067251844272307431347200406568402370105237488731250607944608630442864361908710043066647158400368944575658918276668334049216613742725295144582568251696816772537947246902048540034531916457179564032566398339768457223566712185559344758377930331879397921418686691510193972891990058444246090606)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1881891329073773311748234580992,80271873025,3451258262443250010837995054239671789884248580913002959796014223889410,6277865081720087930269125961662621505549671485412031239172,308312391481982578569745413,1897368297227240900718584612961038973459222491104352999912815276880887275928327175,2436525944407211570107343934472,34978161647371867460617,295012731564508993519981578,2436488466673677744489534297101,51428123567030448913555414826811049264550123099641186784023567,411048357058066173695497234,290175256011325970941252628,1388519560130853821529954436256943968490517,696981374102783355927101626065837685740566,59819965666105223913242548208993965082,3723869935315049452601081599010,28883389355890008650011861386040356,24339961177118137820708011818652715,2416730997464582686614689027116,2436545287220307378776486646832,279289906678997778231399474,51427510547860553449794445158530458529496559108307820070474803,163513705180270131314024230653755331639,17769470778161000238398614088029241,3921925832277013384419533460539,32173968282603196486716,34535493832798366831677,36306615475246240863295,27585225980556892053241344731944000,305890702469599640033039425,37783526057994817868866,2535591377779136125314677609539,19148892559436573398894741836928068,2268127411667122595333709861957,83086567542033778560863185592665510986,291384773153545293903959119,5709671415985143864994263313957217326492718160,51427731245174811514398703117417719650238908692765276568982610,421295371660634732424833397874350122417815057166736046401784812628,5397395639021407137048467986849182812005930070,295011108088942715088802903,85080896432399607344587011642351162457,37045314008291889779803,295012731672674566862410845,32911838036754411623520,2228535091959916952035344520289,28272842528456379710465239522374655577599074506433853760109462285760500836,265995560126495510560412773,2297893588806168727225953850470,1388516896887678726222996641882120607732843,1350403942564537833399225782042702287705208,421298786673733907066214731851313600647205252124718343992191653001,1361255759516408360197053730528824851633291,51426652242590189249905453098220644489261828062419421246690447,1350403944430539332438731522341208832808082,36455018197933184128148,766338027080376830021856422578894246759131949057348758,25962752096817538851017280992875674,2436495720228595419067758449819,151550166063966664552422298146500514976,3451278014324069081877153857534090787498257296302174260800329570227365,297428959638095568348845227,696982703574217583366856150860193460917420,2357267556533577324573147829442,309522645611320887280112835,691536856150918650112532729344155108447429,295010370201167567220511942,34978918342278345528520,309522645467170511610942669,276876482834883922386097360,696981374102832883206426034821534257517777,3451261558474046041559789885884783610637434651790373532243289531389140,696978715322273238481558189741706977776854,27156489905753658496217,28272842546560144109459761782373604762713542274666030334725209949891106010,3451284597949432654198258942464044834268296522944126960254544667120862,309522645467177111901934815,28272734691964135431825053281647600643974295495444412515009601016943252704,295009779833293012843762913,33208084954392925541603,28272653800597365491253590575324570919195906733183129852366810330772182246,34535439789602837730535,19959772940112653781115855713047784,2416720116099134423836301366505,285340734711810198651147498,259947093583189105867265260,2436561009897618968197820126446,276876482852898333780481263,309518217906306064357266673,461828554846816746537981171,275668145689535280325760244,304684728399065841694840054,9367738265731277411833979673708073549715410738048250156280,28883300220580402643788181124977913,309522350427382521721099514,1361292982525234388692270779564035243087101,307098446706524521676903680,229723062631075845329589505,6277667510081810309173414040191276039479744241823380313346,421297581543766495692422376618184454310096587720460259877352019204,3892234614885201898028365321478,4143813095423579399,273244834714925284021343496,23041728512206245164304391738004745,51427510547859457189761975790158066916657712260152909085185290,10170294131405127547544232321971071191595914507,3773395991840137655824617051404,3423140386208716048,309521759915285021760066834,3763488853161210035830299432212,2416735832577565334785567102232,25962742176372263129399068762051866,51427657673417324664946743386726408834777134801398130231121179,51428123599958080668816186382756329696433669896599177941390621,309521759573011450078991646,261155133526676654541411616,222466703393909317098968354,23204334450932379557535878146888996,74445774203715787254945616538280203557,6277856102254028169201596518133877613878251339569750250791,32617663014660034663720,276870726549892051369923882,2535592586410672580881959851307,3763492480676610709049088316717,10304702164983951444838244588393774,3723877189608053051911195858224,2357317124706043034587751716145,290175846811524091260212531,295009779797257610433041717,85080895838114635599865756829499790647,33059303711606328694073,2386991415807583766335438624059,28272882986472109188831141920146028477576934558220259222263953269459948862,80427462424200768616662332784906343744,270830820106540948193809730,3763491271455481086042254513477,696981374102832885625458337764288428250438,37634781048553328579911,696941492232277942986023552320022304396617,81345353035,51428246148714055180518811793043709347163059019725048434824524,51426652242590189249883669045211723395478744020412016819606862,217632326569434120623265103,3763492480381156539303864472912,308303093296051953671116113,2535609513438380704522493203794,2387032521352242679496432883028,74445774203701278374186715142471095638,2416735833167915194939288622423,20528215254729396253992505972135256,2535609513438380717724418381145,297423351251352848142472538,8544950485253225759230062020962398035816832804238481684898013930993272619341847772293639388960097,2535607094700991517154474825058,2535609513438380717715827430759,51427731248167967224475207165722112990680416018187393728157032,20771713134087214659384079620969836,11151712112846314364934975364545932863846323575,37635789863667294770556,262368634679266714182948221,231612120100759110636292426881083594130509366528886203330128151073603252557183,51428221703620860933774507799304149529376316795119608534046118,309521760131563356989199784,2327600518691283885289903330729,36306507388855183971755,25962742118343085810029934066701741,25962742157029449907461019797460398,2476167837747515523384649160111,23041778062448813709110373809427888,3451282953047575182306609652850053471155077407772396673943181697390003,23041728506159402168703226862933429,15543233680192066964558744388909053063388666359760697290852720904842364535127724168632,1938474340153056681988588876679491552417210,2535592586410672633673283016123,549962108707949380422198944963818795701698,3819512132757788099,2535592584787088910602568504774,421299188530874559791440076265397653057209108708700946936340846026,3451282952444752754310900125214001438977853936102420137446088691848653,24339961183164980600127596876305870,297423794045288006176937423,35449094882705415381181040878166794965252021854877937256168899831973680614,28272909946427615234327187887883424374061494654805421804920290975956243962,74444881530065317530612921103976371711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 34631085673808024718393603024228598713233600409643712895676783898713635233074719699577290109826342610694553871270761797647406204456384801929558749394404830527026231288458522816145054692310659524624155821817382382233264264607509471919573215388747111446945681648626231938776929979607330192229081240681395185908297933208240724858833007883022338049172114962381312855253885715249190501084965148866449355868843610416650695228887101810438877276798510265891376412698369176920825304099811838153338836035385330511319325149621083066059446679314192258539705566191872933364395160419205163732471367944259847158104149636670052612797534225816523054560670568894150775642987304996172601792901887244649534860981617392847534602273247919172838500430569701023454951099913347095319367161948931884433260813690964512261780950126370673014711457844719978193710686043062706458461853197461044525818790866916634114366038918331325624659694933486491379928306011226581259444438824111456278463431428712255503314750712103502612413320139756030623191276419511229448993289715739225788722545753147549582326792924882153670420886142647111454285828441206284932127138871621776365798164989201680286952213042501319309529435774613177789308614317620136490837385038589621589240458889988002538867369508416728445137964491972873468474809090149583697090095314120504116393332841298110499742076543312626308463190746998602555940822325501461442628877056423193220983810174256055310721744938205214280038981597355811746245389497584163182411956755951662787934491181653577629569133873855745595047067578529825000597655780815628351980836121337341113905745702700128593713236450578830339546992601383739807467801683777385799173444142919039479154920153124042659384318186248564165193663856468920445914433552678547286495962847706297937462338298733444452654255983750521147210477378501937527414511005433542818769475366952064404840692619689280126368426506154866497143104827752758384766012942900410999150287552956360310701934308157141082331713374407213427889998582639835764345089594314364269709152252238336755071682522009822451240278268902671835333144154556507070427580096741905524963501722724705936182329775353077311458353792518179693404932925966989296866616508373951231541900816500083049239225674393545769223453879014872546466970997470804197767144374440654558324668542495792606557057812390813220040126281699145390556442190412591491129803880183613290968353014434378352213655971477622680402839030119167722832020042568441473332193165761137048219414931180705333687724965161370607748943676250477203074807113749710966556954096803075829623206668581347683810040954111235098100614702715302431849148941014664714422375908690860564763085375273362470081611263768598383145731446364919115187575560278209499106451595232040100521647625016413921960875716430773391552426696065173993423149726174335625834748614142106369944377112323874589542789570594473022136014740849414967796052572517513117333589499547073468019128492552596891947958398321047447213104250301446552272742122693953967774288393984192519243667298766017340917830061982446050807707006833956635474734532048318222014099508897487764711382958874422525233760686712860554639133161483004120999993471665176727750939734769096804960709934863025101619334866503170491351189801533067792749699708472001480334556818685840802090209095075014874111727293751866864777235303690568423006378696814098059136025639774349031309500259762864137070357822655424140485839136076916725751980445653293584910427662858749576759823862218713042996149032307891430791949756913909006700740951984241732781132277637671771295230612832363807478758670865227247883684795265215890993154517068131916842080)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [579285906007988436431581652728403278976458865303760303301979674116,2476149696628070683185024571142,256318840006457571466680071,51428221658717685921863068055190813728169868397094460852180745,6277859094680280875704895971594738762704221300536636250111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8902636523266552478731942757351833777642671890786405545655738145161575586642588080027394395931818657234769413885430057697801972191586930923903064734136311594732918231669095712101624241718577918226572638395638727599006835627509432919475126287436353630910275287590712212155386916437292801676866390931705139324899607102805460792622375570272472135450356675043511658280407748847439819833158279571871666001890789135834353406515871801836745959294407577751064064550325791127173742148004585877895213122265573018927456255214856667607796877066752436548588462481436147480160121998132298836437745295542423756813813741556301987606412568441300702163512817235747490659241699585048148885413034439817716182059085581255825465002525994358037527722496189988579555403791874525002305616581057998138999762018375548675787465911687284415405801124361511113227289967162774505713967777975291161648429983196979342772970887986727220832711198313204890021260224943201494344744089928583986442950419151659699335169613535862403884967667171515993856400170628548942123782705533888502304702005129064788793777860405650272207550732886363527534595839307962229274287617816864632117890024446106709646489254629943413378065216753097742557040468144939265527898139845566334117307425956855391998916626207795190743780341824154470113028144839628969806450806738787625574885208375491997844482816719456604392086719264649521807089607264250403030798907592217260301028872817737295796509173011423099728922959160866435887910538574748953564950727898518072176643411718837775791785020555550494524251823918644476047410568122927407425470300384804802071378070239722012734116048097576085012153968446790278685568804622761138847684464026666663323161013722985859051872005840712330201549169409308570886222849156183381877847710205393367794882976387922908704805523034409343145137472415550725914776204062744249974853472607970820810802397930645182722064810393153274096408861034933834678078707930829546454956349639117041878290499592121403317589359800878069179776155948885622040522177952798658519850384537012353461708167887573379273565623295272775252900013176239251285039953429192300928659526824335703357109281413097541909843516382391018690439705191257491685431177864031643008320791674680459380688834249712183674465505217471578558095674017407182498210259403638658132497324980577031943730715604737724962926536656737410985571981116993507311901516872778562619756893535612570893745697794436821945843612187698236080578253907068089759006042624071352201533044584116391344118975755795558598507988183164347919283765896344157127352495127732074420509330363686582910448782749611527830399076437520961602938807138578106623234913111003121271313004321149104163821529049776046990448228065427272002541800952464330878908138094740935717278063608952372685599591188640193925744064)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302264220284781517201020928,421295371758705467574056719270563704976973421765826694002955425793,2228552017806835285576793921539,25962742176372263129407868882032647,2099763938661282206735015778313,2535573241236087292592080787466,31584627239762734585867,2476164203737996141722784831500,8600751901146032489903186796156942,2228552017807249618943145875472,2476144861367676229619079419921,272040631477986096472168469,212694653870081251430629978591428778010,2476106174708268757174098663451,25680714304861597833245,302267762492004611255801886,35049241881443712377145271124760607,275661652363574724636481568,275657520292902210743572513,256318840042486368486103074,231612340781377869016019861568157765062868877053931247155934006927991617001510,28272653800597365491250588650649266478268875435508984309246203259371034664,295010370201167567222085673,421292960370761106777113121079804413872012851473793400942772525099,257528356446190115056556076,85080896432399606901774991719746803760,357850307612056555664676914,10385831803406085208803622436247603,272040779520321841877620789,3723878398533872664338930374711,37783490022612004640826,51428221679674157765746413808129384879103969639658135181236284,24015373314535170207209913720805440,3723878398533818623342425708609,34978125583382422362214,307088411101201899805120620,28272842526813486525545668954834329029011110168793964916077672386844858477,149555675508627120747522684244203804785,307104349142302925967628429,51427927404602946221944574808243022679880926950177818603854053,6277862073949049270023267261587081473276720186921998784748,2525695103493445145635467237613,3169263123504034417097611057391,2139403405589468602703200950512,2535602259293131190783443769585,308312833285020260097530098,256314707251099346485909747,33060384707474399074549,3644650234838800546445638768887,243021246520722781740603648,308312391481989175639513345,4090301392622498481252409874690,2476177510334736138526879455491,3723878398533818590357076351246,3723878398533872664346716018992,11240882405261751075146307441185417430513391951,273244834714931881091111248,20284826335851861729320266833140049,37634654943364911503698,29858074032690735905920992033544531,1633553424954927371564205739463043518437718,362693684952237913229597016,3882326258719940343936451811674,32616690140372225661276,37192960029470452226398,32174977212080062175583,469077386569258153084983648,6277820180004615179691118900478717944469927178718690580833,28272653800603592891108563132964058806280593938721393655197299921690466666,309522350157142350796527979,11062509097488693951017125307846814380531063149,33945143977044304173422,51428270743478168508402613045642093080420045540914519773976978,1897368296122786227475596228646645071425645088676863911739824144495787680325343689,19879138484968348358113623721777611,290175255597014609049983436,170161873895369778514293055894283393490,6277865077700289394362157434672314906622880552687472908768,51428270716520770718609331242305875260724611361055848935627250,15543055800923159499774832210211260683227249602430295902343303792022436921497671866869,315253630766632054640929928794253792641444946985196773560115465474757469820358732563570723020655860588739356554861055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 504756118052782863709327651534219436169416885091153615041750011839931911691401734635304037660531239968384576104501675737356142032211179713167701190877228654293456262653364665572067823733310062102875621768818922779811296601178462143259666693921712119517040142306618062289843597495589678667392345781157582756724566392224290123893821439209879368984121164927842379544059932673236723421236341957533361934168812868155673676629919139973978639411893247988736033267574839916985140854698771571377960216296187280265420160557363259649747264568192257372063215398358296829335347386316431209729035306126386148913794130237577275947698359597136339669937752075810384198975254349750933472523737642606798186978842206562113532082323020582474325977620480961966147676988151978498577969814923852313619997784774132329613437334521423999549348152845282975272152670823080637601430203801211467222224118997447768617491568029875823142349656332459048149774849718889936294870379596454100149165541254946026316845864993727899571274442579126307497668654204209050997800213266788541218573236888997351539400166648508243183639089880829315096079715327318829327303793565297444661263300782318915473096694752009269568502349221196529304043264158073047861755999083250932362169799360016421911357285481455320224627550448316493986124173406854176574139573148964179482228281193903445141638191893033230053414254453317181016402770773474946005697060855373903766113128103243867785427271105544973011129145808069362103422517806010361944098522371776787981404727951287763898522110722731575532527542902104661135288221442153351487862559181755073470962385432008394182495889782808493852185490538980812779521956253896299501187291228685992876469053511698488108184059951074700214908336377096511705926164653087959647087713431407933509473855499709056826070092413234144301376509399768706446689021290322270644495722637021108532515507509336363121649911897174570545657254666093802352812455019853219540632898034362829379240561904219603398327992433356339437197603794838000014395316323759517664665557824727032303230605190190247277851960883648349417417603121041039814247059840624292313797220009136562103877070600598112983745834674738731464601947948553333191109475138860402078699822452118634643376757658547416199757653604912247897500287261805630866125622028046487507988305764070048705757603784816170115304466775986834077843223670066616978210675121312868330337190675964954115110445595615894048824031124592104674159497939953521685798854451135520744509436824047937767274713617628207187583021774012984113347694552164994285018306152326095228174616628598680847626778342796444173817781881807613948445545942033384106643614356829109015135817011943361116734469157104480993126484988987543991295509689775503050316865482038716435604917217201806772928531661862101099612115939939476178169734283565261334201240228017578905018970979075382746910614282979966528758646293626842100439856815963151962868361024156167225110465914713047154002174043649275183915089730765213083814735114898776523327780698055758854509234856113037594884203833253700573001395149134500357356716490296432792476169622419107423471678583820516953946833382296163322362)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4017553956854799017,6277865060162269746390655611462572213224984487604792498891,37488323869908681136844,307093723817705459116808911,766339488760420122513019512360809566392916505107798736,4594082886394813137,3927605124642085586,6277799224630012572495164852249396563273635631506358442708,35421856179289668885205,37783417916627104864982,37783417958408547637975,51428270719530735213987610191449088741334517806034751660661465,6277823171700250866556970084369383172531320022331833621212,51426652242590189249834665061305118794450335817424191496297181,421298585929104971707521168221555656146488183419374733406484994782,276876482798848542256011999,302264220284781502705277664,295004614078322860752018145,51428074545133533577418790508057442707366325312960859353291490,276871021877967608932834019,291385954105702490733386470,2535609513881102575493447621351,309522645611327484350405353,459410555597559907776633578,308312390563164690628418283,264782796915679820830972652,454574999820965605759785709,1267801733813949090692437678830,1238086335987392014447333907183,3525804362961725590651708676848,2169124850849731419436969728753,3525793483957514632296224037618,2535609513437822187798076267251,2971186667866548685143282326260,2812711000024906160495431031541,1049896472307865294177635113718,421289344784687440475992323649606962303685295857910585451443297017,3783298311641415384663353432826,10304553583165017636569135665093371,10304702164991478743359784409111292,10142403264408420234480365308222205,9087618921352024811390322480585470,421297580317638351740467502761512246139626281682458397831225842433,10304702164991035931339861804751618,19960169089388443691848181800868611,84415876746671973370733302711711668996,85080409535713575534448336886492699397,249923746626636680276808676727407647494,85080409535713576568276696927619390215,84416120135610186781315010644698667784,84416120135610193864954839932163857161,80427868191265308566993721445680716554,169496691514600756586147933799960255243,305890702577699229794441996,421300191665526045968060626351893954600479233988630736408297773955,691534197289090749127813928426111381805958,276871612173769171545463687,5709671416650406791040807536877792238129650569,3451250039540998787280664968375894448277812077004476903667575666154380,691534197289090745501036469582223857687437,2228535088418015971499210840975,2416735833167915199338140572561,2505892904176598281485359750035,2535607094701207700931704888213,28272586343138038108408897450801686654193769315425939221035784282263428000,15543233657570240098815325067383917172740207820320295732679332636706505789559561690035,92083167672587141939830249124469429796940957883322,15543233657570240098815325067383911186429501323836296316285257926432924682995012377537,127328713039644891799057863941189474367280470489192216421438019254644716139670683505138655,1225142812910331875394761729812626493971426,70000501418383235728600654625671273966869462846590195664705846843254909647019066947229601631558179821,70000501418383234150004322138351279185947608365803418007415778685231432975321384639579597335050329087]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4197732954617335275011586211831491649963272547302353768495422968764282596376364216124063878775094800459763184295751312129298677358766544587166548752039729046956540904182030430768971332357499177615849417695503624800883828128064453457504789912271135121741485777405835337241695067923183966894567205740951882697044961983464136512012027918506038096979174886181383584393553975390883840860494456468398422281364802107278945215358086017871912172645215853426034255170249384050007004805173123281893673919772388593054864833712152844986669620552835234701794186343937414353741532048292907198790812053858816610905052029351023000311610256574551668549648609064601811441983225324749517679804148236092571411007047778532991042696145846742304951963211513004768617442012684810831255633858736894860055452734795530587253207545022393966868545845752018104519410200036220088035337623109812266598664025312778322750418357086292451143166010161952869538688404833651111698645744281407815365925371755150184968797463042807708835453265757701465021258128799278428875907517017437192865268486096740937350856126991387180418788157775902596746869980414825449824527820246947649912477649124873254285142601077978647563237854005722291014867092491498203133807199393152522123602167920342443721592208588669458907439196807780008397915480841526306647615603597937230074336241730423418539438839749673059472320848219633437009291275093810397998264261308171167598810371159563193882865495747456141599221919288881049595767615452560144746090227362031590108044080104006326731192460696171852181190029762524407599023160270245827993930947890044078255399645699624516039897777868657099196239537087474654582175326533714495574212941897738405000699099588935647834328546686233182147598824418058675225983925848774216321986190039967353985877492241709933504517449896498666472042497605727539536050546420544597914073282804402321684513753862778899415679128281018050526944202055936346022123338435014725090266255363567529260398532696897090885067259291489414393196806722232986953022218246748682577403730481260654956492822404954134499244954563355182883075600169543601950672730190252349039719282215791333288339325456262765359629824867716943725150063954160480537442739303265671113634092984337348733440577082894740212853773582089394195794706014916739094306829860024437195386610787368325190279331570524489610775453369402757730377213221138922526602040337663315413384844907146036201391414380557699204652516441495661677017546395600257461567668226621513057049123832738270546371825932052144954011503672188642171966958758255411712680538675673863627507838085776651422586460253935334113307479059000881255340186226350881026307968445313346199262795116776967166161655308236963601073800996576473815082078459363462900647043530785093537506749503825584546749158353869745753896309343579243154213997976215374821067589338137816574738997914726771569645543257174453190456165063378691583422064141222298136932597471960413725264683936426246263646909790945408457628259893259376205296836645309336886244211400744470230330856716093784814735146521924368469520904969454955400374563492244470369421284756773)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [308312981777799533271424057,2525699945690716108436011981882,691534862065506381993547226121776928300093,37488324114002409987138,2416730997464690779602815687749,421290148229183653544532423175325369803715016853620971745781390407,2139382856949714265776266058825,280504588657422124186737738,10304702164991035156725125017771083,3451243450491827053595130424593720316883035859261228385245522884828236,430393531643407235837729870,19797890041790804217986280237177937,2476177510334213606610425715795,28272842528456580651322462032667315172530874681656326308095954652285017174,2525695107773648283055474547800,2525695110135119790055116446809,308311653576219420471172187,3783299521305050719057461845085,37340209683300512242783,28272990818039290651369612007831758430523552069410067843420156630448118881,285340734711847580704873570,309522645611292308568743011,3763492480381246611295070231652,276871169560024181851692133,302263925118853128749948006,421292157171467174133799244955421695214608369775307002951744003177,37634727007558166060138,25962752096817538851017276697386091,33650104048291151486060,275666374730057602871630957,31288920806856328879214,37487819466750415641712,5709649626614249296138148410325377285687843956,421287135171298834719864204586052438185692351048668435151556877430,37486918810581583502457,35420883269812655266939,163512407106055497606972960848680131708,291385954105731089848114304,2535609513438380717723344641153,421299188604413393665440762661568819436051653130335313739280981123,85080734143406172115689785660422921350,85080896432393562271902303833058974857,252572792570510914065176166085881142410,3451282953449089046937084312058843391441535625912151638823078579838092,3763566225299181200211601923213,1053714924651991962367140609291533174364189976364358800,2535609513438434796092506741906,2436547711122496689609221282969,273244834859060263306501289,1339504275514120314093336072836346551311533,3723878398533368230394339826863,309522350535468914121022641,3763488853161210035821708483762,139590177919436654624849254991234444822585609559285,6277865080988668078356689000630605780234517346913321131255,28558900518836120726630940724337917,51428221658716224063413813975782639778765659751701020823952639,696978714186270099941170210876477594901763,1747775317402283200554601264791981019766024,253902021709162212166835465,275668145617477685215927563,284129004662733820374686989,3723878398533872686337485446416,309522645737417289002294545,1812555803146926324958976580883,1897360153387151425124983537774239815495829554485241784566988853793787188006001941,295010370147117773816503575,19797969284462789789188843414658328,191031531319292801675959577,270822702007711306288635162,1897329391916700650815229750585462720118586825607974870957459729615512993670503709,1339503611224640976504080513083081382501663,421299991975361793393206867113108004248658696951407817044228218144,5244130914498621557327792884289942576131499890255383318253132479110434,5298050807832922836917126914463981837478774179100464463215339699608867,5298050807832922836917126914485769879469905397487440008638795294350628,1897311299071446528979638101755789303370436163530374949543617199097582231058783525,231605383187432437619584729220429188186344920779935749652992290642647889911078,1897311299071446528979638101755793688410620494824501217497095822595153838299356455,1897311299071446528979638199880408192289417764639327147501396641550628432092798248,295009779797226828402892074,28558900526089675608294316799991084,84415795379334564111387180996718665005,15542774161993289965401196535154820957908502359282474846443071701244081257083434114351,2436487257009934314915255262512,56377825827973983313201,1198462580961709028253224443187,32911838045551578389812,28558900526089675608296524681813302,696978715322273227601225777172449145658679,25962752096824622490822376517246265,297423351251339651318586683,297429254335577019732663612,2466273990020326920764349259069,2416724952245188803124070227262,309522645683327902709423423,421299992220567070993406359815459673131218872845294324207418514753,2535609513881012426525422099778,421299992220567070993406359815459672546880951157104468725664226628,309522645737393088470424904,2535607091896906265157354626377,3451289536271081611001200929150027092639583747980226693102278689070414,421294366515115607128311846641636302023115428034644293876475403599,302264220284781517737893200,31879288760580645821778,22433835009961551109462,309522350427382523064327512,309522645611279106643565913,31436620943808122166620,421287737822117265059297499866869091043306890116520510548689722717,51427657673417325735393404612827670381592386134445089815960926,2416677798529620899475105619297,31436566948994058132836,309521760167576760308505957,297428959638095574791593320,308312833789489389597859177,37635645818847963880810,29856974738307892383735692444310891,3179136414621700494063994936685,3763492480381408787072150281583,421295371660634732790788626582237648170416194020895658714923441520,696967412583883564673603673563082477542769,24096770406034376672897843399368053,7449145875023738987270514513097341836148743543,28272114542425456582237642533007553889206092161437013216039846457226730876,304671740017608549830270333,28272734687026617031190076440733239793644582499879311291241153687605648768,15416453767772203485967539201744264,307089591692989752648965513,2307781390870665064049204206986,10304672454430092307594128318242187,31436548934595548847501,15542774161993289965401196736169237977708154941355391759057780180566418450612405312926,231611346997237969825884115654473531901348752511448974513830544690503090085282,256314706512447442462743973,270825949499359412725259686,2069085621009909248112654954242737271905706,4107749086650342828,51426652242590189383726251862058534628543826950289465317170605,252573928226992393678359785033706675630,51428123599955156550493373620805767007232457657976745844710833,10304702164983951516895837552582072,3451269787403884314288562013153701626699933675249033736268697127787961,28272802098412620572371115204151562796996961815868331701619108178186640829,104453772075282772155442717298063783519111801042116732402795274068916325849429433039109196169236880837,287123632921345231827787419304745278919,696982703574217560394166525173456816283086,257528799204034895367740885,257528356446190115055902166,257528208872217734170648023,302259054529800367040470490,3451251684643527337325294901722111142741046144228655506241522391490011,297423793973223808626892252,10304702164988673883398495185706462,297422760919513692418055648,231610021551924682536488766848147915777928403243611779554837985500368473071077,1350403942564537838235371818403174439132647,1043057917419921665200673617204825272454198480029731806549079503850438196970628086489630547432,15542774161993289965401196736169237978073931764101691039825249031526750846058035584500,30507051718885703751297307517951477,20446778552776890976761374972976631,37783526016212301487609,766338757385180591502703527056051010750657908974722554,307100217017585012958993915,28272990841079769295251345432905711973253317526712161156964583717613772284,20771683412635460674158075918196223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4139113727520783383070000586198469527585726106883038703521864458441355928129983854890578410273832397227155977958945609529858625658855240471017520279936613705030717812158386206300823799697660827652838056349052260544234800950456127092884906648468667468126364007942733059880067704236336557887915506583627563362973030563409365593926257116785003855847604717570793196256289647983900250192478325701154921537106021905717379052013029435835034273573051167475540403124432099309477667618029626789317445467765506547795149271949148323808231220144798005128845314207427733475091173966110991259853675819086380923756811637598801372963988584278315759880453278998568739303200401404964145918618703676366751877174414149895185870238943073493891602070715012919251030486362467404738858711765033738939610855800432436527876297088747476275622251164068481283672960282847946909208240089435071142719004023531979662234050200830942322109853036398641459438407537945898656364639825576680309276164761829499020758070561418054362787152959931217039254255275327384295397235149636195594106813340002294261553367560060225168846761053101447824403697992654487947086316563487716880319343937430783774454060803600981621877926183138762962255745469428957365403581005657937457830483913269427991000981206646369035565771779267186413322416051430946989160215009731604946162138087431313380374836580438393432071268384319448928587680517525642065462341354034670640444514508626520501122357188471011181499547142025750853874469736512542173744745826181416774838841776347369341210870144400176616672009267835782063931672758705659213857739205842287887488012630129024638642824131500825600607855000196019157008708951289447482427560980874168461569826890077073973931305566411764006001530326278205809433919763242828678825422605646696052008890985215696279861192820009342147473157751406444057931127579138314604713052939785290390280586783567792038923408952345390116674380474838260429086248696937099987068288556056895615286571156053615522961085244133137301739668505542557260443334359568471692750083237029345356590975471103408569759031995188236435721177049820142020472426601475270839705419341515567142319663156147384237436760461988821641836039968750145066945979084640831572336998441039173219060877238126951158384931267137271988418536456108374070963785890158413669506620738535580029726115267425403196057606786983818838099270313952394264481305094304454499807852430328592107401307310381897048930298731625257949815970927805247689068564212164601963811135019543305956895710865796720213539245925593084961214082855540928514460246274175681469144750021590304233384769573170630003038194184072007418582930925109635335497266523339223154529329078263117878036879530417133118643810224990391284131181775125763221121254238166200548090299213338368287386324194712146065933660578425629696315234373793507905928155922824092159538062646336491391005269694014455957032581455212457770192310378611835406022546776169863292469176124855341715000254086003043151200124141075383417676172198046173568706906537554687358761845447533824991427736454138167665836707425183290252616980411045363542509683186679083628879922981474427638293496767058406213317475753214979435457164576164339999435385992521934569202623592473059369283501728379457525124399525480999427427791634689374797067325234344669615311033494054529652138207697548095742114497392114853952010523146237344645826855764539894768982233030798440009084145561415505902341675835925057761381221541199051830227795767802898323276992586171126303026973297993782715297838587694864480983103765863612027577296396148982457954158595146600438489705255890074603148)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20609027887392046307192482953076225,309522645737428272843038212,33208012896797813874181,34831578539479455079942,151133585719689195734474247,264782354121709476276444680,309522645052762382226628105,272037974534283957713116682,308307963849053923833486859,305891440447448977056439821,51428123608937181843925874348336037513090599033223858967453198,51427265279720114030004790643972374888402698233049504623271439,295004613916182279050862096,51428197156735905371396905029101730172091754822402908051381777,1257880076069948437562737532434,1257898213499882300444222692883,2535607094258377719380438392340,3451274722711984942788386478597084371646825370252437276065898435616277,3169280050826692272139925954070,1881891329073755308344841182743,10304672454427731124352693495111192,10385792179652536075982462998847001,9817855003816565987181850761928219,10304702158946406058651975116922396,10142413171556249846133802480868893,35049241881443711800614141754646046,680645826567266807663659079811692598664735,658855790409771905004532527396740156857888,17039816640556232254009918674562183241630752289,128627310138182612593645093906624390137673543360034,12750704599033541522881191076423800052601409141884115280513958732313917152811567917354020223491619,6277847119135150946105148065921498481326255660917626674724,51427535001928096315063449993274856993700660414860385208671782,11240882388646075995181934823196607724934438440,3451258265255759396202694875719365873478309919997457050249134068375082,231605383187432437619584747184111634077351898998139504389269917952499860282924,270825063713431874027036205,231610794156568321623123542308294810674588529487129977358198508164294076440111,301058835699517911549025842,2476177510334555939558418128435,270821816563995774673002036,309522645665335493895429686,29856974740725743986942751649832503,3179184782133839194698481933880,696978714916565619242009948898823781752380,696982702600533162113296851814684260572734,3451292827279852866642460439176123661835101489409526969915761897676353,80427868191265308566957683848541904452,28272950374823258246589925099508433341761143082261253791258694402005966405,1285060426521840917223159052494453521686091,15543100273229708497855277387884325712166232342011059988372410048385674554335457877583,6277811192866340855884000226220882154525855580522657259088,307100955878227854523047506,2535573241235889101223127457364,167502200929530090801243688399400017493,276875449258699078823485014,231611126141422346652147749353779786789534572796988271205742676754510644158039,259947093583189105867464280,309521760131525973862293082,30911660040108546434440618560200283,1897365582687527836873146558078792592860701035234758025296316102715332424199216735,231612009551486273006991881229417826331540309849344024622503824741415691132534,304677644146900954252746359,151546921076557315087465407751392009849,307098446130153936842038906,252573928226992393530623672071119347324,1043083780595864924018484771132215397194094909493153211814198160110195840917806975049345703552,275656339322847180016230018,37488107697127641095811,273244834823031467629715076,1852179558909848570153367346823,1852180768130816098759598710410,166168672528053819742415013560416149132,290164630128293160446369422,257528356446190116398079631,290164629966060217620012688,295005499576081594338942610,26043574683789260931854566999760531,3783299521305122776650426031767,309522645683363088960822937,28272977318316888472047066656398979613634901444451237594439707536747568797,1897367389730012779019680787779145231347770600679092607516617067927523272684379806,304676020473101509591965344,421295371660550914574467995394467851948702750487588626099161964196,37634672962157171809958,2387028896198043255503705382568,222469359995293901565763241,231610794763241176169388306553809292191858507300433372671315794023925769215660,309522645340992756230626990,20447154954256502023191889649475248,421300191591960272234200559013472854938890722302131041479137599153,307093872112330767941443251,5709671416650001251754816520731342321277640372,421300393857013385806912022665106745566052964430114634872656928438,304670559425987830271614647,15542774161993289965406138874148882418727048194417638211248929516380333616140001386169,305893801810840989211926202,289508496070556144279834790850637373738865511040715581140154294172891852218044,302263925118853128750177981,290168910637725959495098047,37192959791947214528193,304675871025422751275327170,276876482852898320895090371,2535609513290716609567498673860,305893801810869588326653637,252573928345834637301749856926650244806,3723878398533872699523302989511,275668147256834132020076232,304682957223349409549295306,10304702164991035066639934303805131,3451250039540998766327846566277441851532469063004287324243057471037132,308312391247718424614772429,10304702164989264179208858186849998,24340010744287881575528233358892752,3763492480381246631096749006545,301049243176385011509763795,167502525319324692124102191981284433622,1350403942564537838235371818387785034735319,276877220794718876200476376,297423793991242609478180569,2525699947904433569438148828890,2436495720228595432262971629277,28272990809811767545956613330579606197308458873048040453824413271889714916,37783526051396674100966,23319422840687685443304,31731822944967077961450,379619974628471217819819755,5709649624617486269012535774159800679548329708,51428270563869116773435679794069172127244292274774112390258413,51428270563869116773332214678934207934023322347718939622940402,1372170053591287854978164424986001782644470,1372170053591287854978164424986000977338103,231605383187432437619584741196338890676664864426772829840881094292192094265087,276871612317917347922943745,28272990806518950625990463908454418088707575033117435774230227723033157385,1350402616338675437877422097699664854392589,309522645521136743473454862,15543011306906145990316451236722371333978874894120163072387201017033471835964537839393,383169562539947324062642541352459464357323171880017706,3723878398533656460770491014955,187009079664241770740389126499940756063913810254788352583558288822907268583966006267027250,308310325320554328553398068,18499776098214308457709715590520629,3451282953449088996045039672331474034706522177319659188554168313749306,421299790960959750699188257424085514206930130211885900194395365180,19797969280834093634738913020616555,212694654236540526576022376203923922796,11374757677786755202008910901901701267931209589,421300392459215804607985088875008743478756122651685365744405487478,11240882419886666800483721440231796946107244421,91354825546755280050629423122611696372156126011306,421299991975361793394277313774336702054820322443202558499161546667,3723869934872039289680519536556,3723985992931764274761439682477,28272990806517544138362950176441549405052038233015019483912065120803397553,231612341010524249239934618887943512195276424770699980955238648366584313061305,28272990785125984893187271628426950031806481668239453230675526897271480305,11240882408584983076297418923462979747304480763,6204278346034288242609717229005471287978272000342473056255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1857761968457798003339763732710469141916412152588392384514580122010105899392074511620763146553986284600166445041743955086327748740924087747660244099488302392560983209600558600624696315881951584145768955309690770225393923410390270543560146522459784735620027245387809778024516796358853716418201037991921298365105361346068028425921097209994027882121807699962384845304820079150076233267555424292662297899838266595051341630130643303309024261220674780549469115171727400547634730534724137980604664691726878664107244860890646662930469222541378373462588436080005322627733246597224723217945526166278309818384514935023210343708262254756779557982840218671648297761716108714481820466109973467750511954782976341042024813396441797424573097575085076778544911976782662585366049463186596639930954413448141714493810190825012215568563179216143744020313458923939975652961194967997496003976509134815814769576191282444222050126806469632911497769525179850975052236617775687583463012216915354791689765576725093492312167257876510958547233195187116018282182019423955168993182160284658971795261138641414656627443636933508860461090159576123638776147956672172600503466037229535019838372770524356029230800914720127883677264249410538318707039800318360552014698355769332485130202762678254759490013891141127961706178738492435988750538285671762479372663875313377693655647609029011131596291196696849186512575702026493366778746310674875521458418028274726395399337580435766523289453185566324157516505624230690995633957177341600285459210009782821889434082483909001716840365391058477440106971558637414175753598475638977370629680229426575949738849287011972620012268852863277532405504197195392403971825465251482663719157914380291158001206233334658501522675003247209601800616071197700510921345286616417022494639293747082856618645575697056098480769014924542713004609371664975368876057780561381486077623445557362321192248126478058249507425700474924099486964582674980916271154592793829114311194135731443027107261716550012224464501114239792067063131224779632673154008957943710594341305795978157038380893924822520634533321938972765353436598194765452114706793451635578520006601851261804056641265937337022746063566251063422071868118619931607708721799448301164369389968122320368223357164908547290187813850175422851837479095020863589768215886232372671214523652848540099018138899872223968209097952272445920919330558365356139588880747705521751021289820111865977199210500812303458256865060354125045761825392445508474068153568808530035025952899713204155757441375190948749908909799495577985006498544238009626476079306744259411619494046903275214401672018249862509428585568572198181487013962105599578869147353607663326181113651720015885158747664416022395980892190088504991137603602333424929626560250050883779934424104539403077682345696028343242224525750649274902307519755638771898280073891683792761699549443983177987072088132289552847570887158916393400682664767629259624826995965480478952013066844312003027201428093999253192032084339669283914126115866884533280285478507685158468618552613759263368646676234396993262682023996762290722867683080602636316530364061307545405643035595543332650129332578634232737929512211306125534162297118242597315904529512541461678021901466837640329486506952685567689017334608813059456760512572639014501889583886646887855646694281929756825049930379912177624540132902480589392408329574554648221501984830799997623440944544133016693548240843176486251152955719299730973815606395798636443043793436756936446)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3525789855851890149130914537574,197400175209253154515704488907918057679,28272788615147273374464704942253031849059590612210467435544895430543188203,11240904201946077245576854656297719891614703853,151545135966977138335905973701822423345,85080734143412216007620714575462932826,421300392532781578341845134444000695853496458294302175084053176698,1238086335986581322532868071817,51428270572849313762432267388183648940172155970442468048937414,276871612317904150830621127,51427927428554767098796190493739416184951034571698745304326600,421300393734401769183693010066703978768127064076208408150575849929,15543241087266723386195865684725239249032572424056441760158612994253499159963742675414,573444380825552474451573581527937457166441543625258468531390018335990425576948808010967275339776101622261,127330230972067610557340058676658889291578502097128662432320990549994311379860670198489599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 790353560800399470575801516477836236194499645458158730761845562349016282904723092483152756377807488224512813100135431860038440969926906173697620099420862760385205296479652860820150032066491141568000528720214697072036657417162361578005589793219756570408547627694132408568716216322922174387675211070526431996614297060518137412396403159568116267060059607698527374180281631516583849262048914798015249279146026678465143123312714363058837845521585199587775696863640593491062789065987678133457695585635857349692592991368932863973585049957252462488580596600199362901893767205030078616270906842302666235085435541966766113984925012376269390326157811910639535514901131722131781467066461004880265746578239442727658761142610863844542508281681361927925851546651348539433761346916599506456066174678787681364823057363108951412104210447251660758330226474652535029087003077002915127205981351525312266842792593899888906891615922765825637348362227048298111740191483686992157943697059116637149526612062655950100004787171245589334900695796321514040213739181591237162736863566876995802789312050290979231561352994289917885319882180542010750186410323678497545193591158137132224652026224165068916552609669083939359618133440513061475090079330097153982468579865780516486014670880864914038236853933756707121215875952400490234366061891861034980887762386920840573654941477370299247572690803119056769160855738317439127690513073760403751222509861332535942408592409674206690525937228766273180676724633261589592581976564445705729099444122979296037840299369662584383473665469123373045001865154139031472434377633835951127148990116216418622216048179328830769544031061977200175306123619774167978324329677663328861013153490642195875100843722860121213881190599836162156630632832565135625716970755719568784286787096351459729079440097800876331316138635445345864382804011847058361741428900473238671744221747095648183090789323280882242752671998862259247393119028646691106578393529130779505925211568141064722418629102409520172112705447057555366380565866758456546646757175131829007300513485742792948457885191258948910826812701315204265209937368602784877521659012977030315516325530668339010154068035729282301925185276111325993160293784605947713962662093487065567985036759804868741914942779743617045318953872906692625591700672558748052036498621365078305064166033988735762240101882074176934771679405620570809887325650474614798771363153094681844205279665627458115894125458158741740963924307333946210520617296499704724652175756775498126207396899315346835483685665039442704220836343116503399936778741376729411348910662723469439132853470326283708785015498602718228126341885903741881738419992187292921724653431811615782972970927920151734033013597790135517669023312289605586226187492740573235379834296189335492693092159733983782262695963596287146447975514029472676042473266749647666278913277838351439464339417798802751789702178683957442019044)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421300393734377810421976835242439162626371601646566957468774998681,8632032662754649350381294218427709128236454945994914570943,32026880723170248696538,31140950614475461436123,20690147664607154918396022307562205,51428270719528541311276469145805532091157891242935727617385299,309522645521136743473455957,20446927153929782092425736781865818,754358464605020497790588094592805304957910602895762268,252571494337839955330280902384207962973,25679291031035611226974,1393966071032078092166210362582073963586411,3451278014324093682621002249610880127712608759207454385314784793764716,51428050040171389024354675686559024929580931839792497254376301,421297581298516318935448445328134853444603632547412339428042908527,1306833177116772006283714863721188244235123,696982703249649497591336151901919766651764,51427486021943030146151852369395403878716638039909396999218037,51428270566863003055930334881752179196795300847587213888627577,2535592584787088871020418605946,421289344784687440476036952358605693237690696745713055535071142783,231610242637010117458531035327142265996863140473083873357649721571334440264586,3723878399419406447471489753995,291385954213817473924834189,37783526022810445783951,83086648750900355681845256570205643665,2505867516734332337680407634834,37783417923224175551380,10304662507381364878620179015967639,766335836433808616182557345210467535183934344572707740,127326405935049031396566603662698397513372782515655164920874584150928679707358289050411949,3451269787203017058756188228710956365157288349933758362045848023376814,3451269785997445723636059352200127810297346416769657429024767619277743,25962752096817538851017276697519024,226096285172231957805474737,231605383187432437619658393772309370373200816302873804496251345316220180014012,167502525477800362327216089487285265342,3723869934872201469844639753151,11330085328228370215993663021981919360278373315,5885348651620142766882847450981748320259569660510079853540,5885348651620142766882848830443103784013230186249052922879]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1868954542322529484750641113620188476513418565021498987189281145872725577020623985958585323015872747917811348638532200789541025886245197588771889113932083263660609193779071135643758625164092283596396630042533892060091702655061981608715232759982294883320375802597119949683862099171071708275219412389774531627214731776531884153440844966232432955593506703482198484333759427474175580810442725422232674073889727244323785443983803284081450907350094160069926228394255473346075374681407967939595951239743705397658815374186260111118401594720300005558463968783132094980778167382638762065059170609484231108509195382500115506743846154758440974661397692082806694008020885476369118737531894582926929066510734116041038302845580665266668620306824435645010417664536712670060530593578389368641200113480031620529503486238053885053843876590986678449773745672434462167384414646189605959718225124761625873598065934261890409523814445716903491342934978940844268598272996262451433856579391664213990772991106278847454477823578151665085021902216113693926998173805494976061238409514977117595762993928948507827806413717799514739388901248052813256507294954241978611170123924548008434646781049433213943888982359647439531156901688469678565548055571523329801850631682392895239621609767379450176941330792142633194957989612864664305897665562687525613936695445552796318520430113407585986293134636068082404690084557248363669244784055103871457342877327605592891146490656473661298996799624286460367649195842744305995549600842119061927491384637526922436316002536337535660804817949924172591063631769799327055741391054370365991639386032272406054051152778418054868272734257686528654753320470636962046436025202104239508883947613211527720909960946838281899926075613798640836515867212656168777306825579891504730282634533859783432021341420759593235862672972544243264063212610281192426406463853326921053509878293280132552804095663153141428197328445402685469209128234020463066113401409944745429254135340020207474872273649960677330094393020055126175833933249941274782357450978380459465275661272801532394061921400414640442086775340197875260616566690515224284017730794129829965634814439997466022780428145044651775226893105209415131585419773786410702860503562755104016416409186212737760682156431887631687051450790594575576632501611773136283966115372265502264595080012086796507371125012897211280437658995965550816583147877150045236167760143267445688758775510423547648432879274835333406111204257304141920653186045819546566920800369508016668350284156057576912995872177894714957914063689836303181142895133147766484066446246257079092611302607522374505298119706731369263819458377969197686508458871718854736885428059256729113018997959155896870501459254202056526149038114809563970567177219041134775444079287201624034812883048314719590461152687610518960056900922879267018143555816355569074019350230546607437336236889786330913507702555530121485089351021344868850500289710452595746537907917652668070029862774108639564808876)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421297379523948592735078493261089628450712646392649315165303383237,8544942331140834396574363456966531333539628756383014019966698736176503537118825367200913058342092,33502710378242754946253,276871021986040802896422184,30832986472322295404128696368670113,766317930942236244042669322147335791503048408603796960,25962682755250377431154673724073441,1897311299071446528979638273458158932825446613155743007290462458255762245137901026,257528208872237526721668579,25962722369331634563323470496048612,3644650236019554265960088380909,20608195903425058517593006536107505,2371653599809995933940406606666380297788308410809430578229963358105480186402088444,3783373274634646513988958561791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 34108175052031859273375663706206986033617950810976928884847480181634202832863433899934715332297973369673634627490686423692836903913174051627671577485118515703110247135986850033414114434526420559083445655564086486643382247913839196932511189127847595161381713310921882956815586304478834675357665805443861339633926509329394136158126299630528584770421291638474037054024266963900264097215764770414735780854661739135605724650038076647721358149856448127455536781250201341354797475737785398788572996423125712372468599741959358767339790031610265582042712831777982522332783653571479235081044433944686254638034568410916073012869974747153647701591629506549331768486767123581230503928118347734577201031987598364373480183545347970631591332763870770744986134029597093046616447876717181210914898086243149741535984856363885958148764495512657967697649183402232544993437747196619955664321278539500376509113046253814004988208914443607838043740602369687218268910336894296097527153643030388632017934665402822454150306315219330040374430441813934427734303553870493193460449840180228923143008360604396803516624000468223437157734705303832447483308705691467078371367422302193344734157565953179978066556356078643610207725971007096846265135494840164888779270070598536791060195641914537675201159370912099857283693747449785267547274756589565616224531282889811347477104008454635777280130964198736303422867235107817922556928050574438080322826845425348841473734293124548069912605198599663204610529472559710221076592672242637528356132120388410157315124344379415775357758226102374321135641910047946956813975525496842719431350147630802305232324761793593272209875290039406594985202140420293826767823265212880045099434842560786162393683706799196507776286673967734076491155394355921937680248401092024526625315954316187927851465539274549636619371814732400677204430268024937593743896953479206947298723315896512316121399131341807213445512378599003221397514923377595855629643120620829235155095594104536106416193894500414658989098536854964371476648974231856980560273371800478087104416298798196979380946045577417153011300686857026337088038680928787760661098885549004930904003459828788966620091622257148918198665974880545858820906946607870574321389639588664964427412513718012331497046077717911568960186260115245489957447845575063362486956188770497343685982804302298552196933284048973981225275394298026810696633194654399230477299149086478449768416126008483296489812126438332020705448491043279733394065082982996112795493234890506663531479984478464643550649785316468255416859966154486235994062570890695405895621317861612862156564277721566028411403084731667891155583700640111273928423103057483796009650477737099475068662579513156811206684685967297556567513398005625463708497523684122083002624138430908565735307606444473257879727877126479711092072598689456595100807666211639256558037148560941845167632798334932251889709341432226549318)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766317930942236244042669322164262671565146471724394037,304677644146900954252748342,30107896884559181424183,290170534095339431124182584,33650104151658129172025,275659882268902548737271354,217631442927400348351374907,34535439787401395217980,232139881090491989481662013,304677644146900954252748354,2099763938070932333387689928259,304684728561435151879808582,151546921036939606610116493107076179528,1897351107571985900617099290513223353535917033936572422919446090970078379345094217,34978161645170424456778,34977837320018503050827,11240904201946077245576854656297662713785919052,167502525477800362327216087286110660173,168830536261553556796081254883458491983,289508496070556144279834790850637373869538597185892949009178096329634872206940,3763492480381300654498920670813,8544942331140834463270606857660659897516516121387248943450209903585468423846393755758875730945633,421300191665526045968060691686111000173278345157760344452464813815,2466273990020272877568820815608,19797454239743702809986264134231802,645089213195721132448705249868221357832200445431766765267351152379,653316735982327162659480095781008110357114124759934664584094197500,640152699523757514322240342320549306317252237834866025677305325309,666480772440896810996719849241466914396976011685003303490883069694,640152699523757514322240342320549630875424813222003436146796701439,646734717753042338490860219050779032895355756684537755600191137536,646734717753042338490860219053438705989978684298032930438886893313,28272141502372123732859464015898014432350106440409252551468644354321458946,28272141502372123732859465478068712238809731075746421520867194723105679107,78746241845180802300867340071804394680310940533750861447210756,1556482494999211611679832895071264654858570451890150791078363048350646509967767569709367469829,231605383187432437619584747182649686305351590341192187084931885114513586824967,1897311299071446528980241561785752248379766625294067136946727979340935170788075272,2786652440789964359110431767999243081568387303572557214443871909480740891529094922,1897311299071446528979638273458158932825446611826190453332971493434527280234669836,3451287879114874726158268876354236924506344565151999471321133265889040,34535439787402737395473,212688812456887237235283544189514458898,754358464604819034678066715283312307449660793821243175,51428270572849313762432267386885574725538449063309843966633833,28272802021065468948135198035635917389448662465545628564269040844495824751,152215023827184312238058231641702213488,231612009564944859401391517303307989741575033454483073695337095610781030852488,92816594765805975252260974586130755017479470098318,126291994953408136719734472779670136750,760343311579652689851447859013466491180826222916446139,1897365580478321884894882247526795802269371152636000786701336806757270092998682586,14583621685022841880044389392649099663318916064817704674428254301933256522229152793484944412075264755003807222524093556959261205468063743]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 58141351048853995919089582588432119254283322565906353685323217489906837670435033599001497114478608136248564455021085031672196441060079979481898732275746545069239044517626913971621393261272944855890149491785844519822201640332552641623690871038354636899504191999685390579801874718403553984275079521258746519299808954805779688248404702326717289497453378096063572836802322580751058243428280810574398508376897107363852245927603761368736986084990624235691076854473362854017104296900596136887382619911736668822799328247979491193662015642701488015398406552056651434799755226614162997935378247130617172436611302132409230450407486809177529208642058847176564737469081126515924125829861251100888973237276216501982690083241050608830015704969937690845678777019950577173230423678261074766496009248578687665275773999620418640938817291409418672235981649851658002509263945539151477643885601381490680981263925728080167479114118045396305719681842226378541543940562727536455246422918558874086562231923304621318088706191329757443964464523825589868929259099600462108046987489550327789254443226670140623090330896666709256981813876285877714952481417872816279304212187642659954993387566300984513980522583307765751594729776894504792533276600238839656681914925380455216751608811422593801000589973843262661446541107343255466916606686816401178209004819085031021128666581987989537893717838218857160866128913442208411881385978036460673986992611512406206657713044001864638260284347501942189783134968812116846158510444652839548337843889268654963338063511087286298004029097920818352792385617992748450815161588475665060066137482537133933654874069202059135574437940526875927876766034240408211939644619643438250588936248909847841320449784764419439361527774498020612988128782756539839726464177121924676077570570376036868736508586962400433966321647060174450475986852471655508432307306058277602252558364363295329656512909675852670125266020568411362065496995913149951037919267636867490240940763902798987199420474738705127321889324774443837469595018732327723367542964495847145359554987461408872349693065600944221129847948545100125444600513974213083040138585156281051102470227573999253944428943382807642590174255116135239107099449916589826248306590692275856444831448599287388209775842643836781535832406329413959588038979144837825385139158009633328686482777467865921000035476522903562102075975649052999604059289147602513694521104452309660476633921700229793795227600905240235617812734801666928681797830555467582203541620760230466531698727289158704459515313765353508313326488950038407702376509691240600554933843168476238192811983602368574810385784677760897117729034528684894346050808876877357222975967541751287547221842146950051544498234893462512298678445201572796780521277771035741346660721299947909832489801116921767948226085434670442169307300286976797183538551861234997844229187634268393336220492871528796772219512574078655108360118872959748096708910594645701411186488659186738655704997407702149778728893369201809681379517879738320056)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [691534195747508749200483786718525394954332,1897311299071446528980241561785752248379766625294067117130015353904108981789304926,51427510455061044281558521646760108172183374168705240899954841,3179184782133839126515875096730,30830530399284500837718460707809435,231610794695829790969536862920289938652486004121687503333144592102368794814620,249913362270612562563849603344550373550,35340392586737810581034520367063430148463298276872712388806569065425316021,1747859068908331772090998267206645454907578,229722915021074664740661579,28272141502372123732859465478068712238809974464661665340912282090121111886,421299789931014981220491806201569927938595933103660471235338217882,231612230569114241369571842489122255225024891798079548885514104920657068206491,231609359078612166712673608145296577367265482545808235327004447601834750552482,41634785255010804755175017713460077361098709659492104927114791157530274223,127330170152459990985642422047201722311717658603821418362966561060532712488956440345487805,127330170322939421469590813159291932676914320781115477529346451373119969815156921348303306,3451269785997543806346753125615413726824628040105474935581049889925579,127330170026478197895442401424950297224905632169183350290372152860765683226696057984297422,127330170322924039188225983541267444034128072529264407512766643520350137622185396600220114,1043088752856909397159464152473192834866498775554732864199653416382576504308691408269607872986,28272950364947820471070383935013681427005268257975574438038755787337017825,26527453307914289781307844300163100658466073339761053479686740950044803061403100702447748596568603883270203004455754966804991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 860251261514148539478179909790266662465924739104076981790286721255392645443289097382602778057103776491578238198423874656179528487764131334133648907214829558953662288159327607446391504864652136460821581653034496869134895961532355949928018370018600470528343643864782903575192961166899083505257983169878721883002436216746538343065553864308414610743865933611047374243335757945477306959216773379837536574279008996396424717383353615110175427628998666284288476206029084773733284682237223882268582106257869655739272854767617972340645541950133760313732394506803194875626492532876052596110840629392098575124859060986822551700611544373595621180635441149955949776167325896000980828009447203287431070785274858636968259904739799203682875828502310951869360114739352593366759102564539077383646890212500906076541971723039662722360506388874589392617875372894698696319746175853956610163115776866185305120920279438711769672249431482095772140416458203590239022641067736873395605264135812821269862853175132871106938334357324307691639225822151031892424955301311511653348313631533983886349983074643717521970254720336657082987355793605773063785847244821549507193380250494623645588417760976961942463767182218732476310047809589817130175887606961529462423029668282034526302988634905879600812036177325475882336190437990866520731416698303885912976138508063416932206940481845832535786753644208237836952801260987398800498773410662613289156691461319737371238985696434766571509343648656352224524186514592025088582685338913940412850834214879668422979714721700584280793174248967729117619203256623715090786858738380334900730022742511778164821825041559537103585910212104602142669911042862780384117098985830050323026837194412191672347376618199126108637900423887577210060058094389571890155428811627408766431507407986125768367728105799741719809114828408469100051420377765447840946339789469300988926396498768860150468999234599909237874853777824242724449731642395838487461909614761828349986654143424838335269061794525818925350111931132782609027178965219960962577765933504092596981454364745377706050812479723115844112664714360491772325779379473407619718919764442434754135819281119890967240967480775441896193484577940075369632464548544738133069616166063415311257452234166080952833306406119196945482617093524132483013514404677046055525388180459976236281006787418844199523925083492192898978877155994681503915102024746731037913874461886321738498962645039370112897222192313117338547997216009938464311153376228541710896091503441414185629326691176409499150192728550924336801348413626600861786608576325128741883912031798033124945021080483401755960791103776534602902653282616171882168215618385958219000898476283346154147799768695395377498421916571773775147322252159865160626598087467264103163000186563917767149487414533337636311608789418828736362427782722343838481935253967266599428920339062933695725385421056552426431490987766009667840013492)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421299789931014981220491806197582000334544974436393992106042894968,421299789931014981220491806203563769932273306913016181825758735346,573444107619350649312488591124802037554061264425502441281816547867339727518625216380805649139677736643574,70000434636198274619979335091097799853350383569657874216759957985463170915148788558337036132390185983]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 12076312523435982482914415043288490026535134153298099896623797874404467803023937346284793701891035631714010500613199205790332951644465360175097721889815986991231085725221168800697581420349887494256088365241195933726716630719760844715466308632579740635017445953616893067924479161764309641666622264684196713692192412003650180850679586908690295050708461227426111895503165958709862015343165662835890997687567612623290210781980953309752106648743145454370451463729867883509814940159754370944575350102365824460343358665624829330134246553230501364576523143044128866366395480115484743994490546227601659881531660890789756299803490611745401794918261528080445942999933472904168962214576700079341954985535352636846203249767349794434440722431484552764182621757232650189806583147055533208283597389088608943783602430869807367560426420934352128649350332671586259043901745811468403883574096435653726115248164592486325508222837027107527753617427077299143455945310129024337807093872479645284292515059446508385519938693551063576454867766492735335911439557637547877318698253716720723854785814604981083670001625744728366161587739211690466594236545613511272283419661492613385760839436476068649727548683622397616512883806644111326759427213700233941680207263792316253881114697963288544912389062412117043027092717782902489922254419178626746336974725893942167896365854769793779718941551890982556325045297205671101739797798055005914213011018880953368482778433760385310864510077504343481808296320336365307373139291878003151958906987521405729744706067194340992904973319678643650791112397777077159006110980521257538787507714800659952058945592384255569576682999357584682203602183500035449382578949787378511025129926900347366185441443956944757476670508136079821623848766715620361515544172699059641993691636684573278686544757073451183465909770386262767263795380172124089301498120539198129781516853050188571052326465655464425023044204887897438047904957939159156018827977759704240296334333685501954341760422528282591958838320231184289812980832151249722980839145201961967704788434320271413903296780690300888770491191448793416621207511550775052369839503991264296314370281800788928537682742042110220266931359629049257305423917422762572454401189538729203311315821313487822097477551484686285306338429328033558134964959453931546441703908023318938359845044528508526037216076530684929456382537503607472241817918067637113309402075346511288863193253182802124472457694776868274706762566948738105344214494111930552029588450697591937448732379903647993784272616755369658289099619216850274246095575740886312240288351361729426124203397061359565246309106756552089591127262633423937372857191431605167475513617748812557873535692363105241383047139415498216300155181621923003398574415540706966325735906797954091824885807337131909316322435797)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6277676490278799311214165520805849774891162086428174625932,196735561181635623213185189871042636943,11329998273769373285873456409504253581789670547,421300191665526045968060691686108809623455847441453434664903257236,3451222058932581877916581562380892655471360085666786898176507544251555,1897311299071446528979638248923263040346545293079313824846255645835297477727530174,256320168604306056586865859,421291755240793686269113971161212585599815727282421419744236055764,245252951054120384636087392799660190934,295012731564574978445978842,37340443892466804993244,307104497797253567973305566,307095053028124890708454623,3451282949229895760882211158206308351035478451136305750404047108484321,2535592584787070889605378649315,603951599262690981394831020304287919765804624178064679153127304420,33059411797997385592037,24339891873029890508270741239016679,19797889998264751588655474400472296,36749175161640532421866,2436561008569273250905637694700,6277790239317188036767273695095434898258568966318477716720,37487819466751489387761,6277823170238749229226067166165698339815037002675901082866,302267762221753456221334772,280504588657459513487666422,309522350535453520957975799,1257893372483076767402978749688,3486192698523052831414101716218,9817855003816565987177447614852347,24096701071719736882810317157215485,85080896313541645765783302704748047614,28272896474673568226098419785924522102212327099050119964538563536417107199,15542774161993289965401196535252933608559888670228780688163503619882794967414506171649,156867727846904408840717657774124084483,29856974740725743986933940524133638,309522645737439278428794120,30505942512520507894598563736071433,421299188236485744291789294503994908191615569811697647436073708816,3451189148238784635367957505169855152596847382748665083244950565334344,51426725808363923957362996112244375007920879358068548015402316,231605383187432437619584747184111633821457565069301211580532361892844962491725,309521759861331986184187214,10304702164991035156711926851218767,3783299521305122719464814521681,20284846164661568042922043758980434,3451289536270836390759286223262438210752531664316546871183993444674899,3451289536270713779141568662092349208418018883929171521258249448762708,2416750341606096287780224249175,252573928385564775880719306025218256216,231610242556107237178664869816654106873759385274017052492357436615172595559772,51427657640486404531012868995846738742567664840499902769179999,37192960009647294950753,421295169984137736623449623060554203608163234807177836346991357283,305892030851352330064145764,6277841117842580806901937170665724774826035351905402531174,421294366515115607128311846629005795971201361487249705316494781799,51428074413420082928658382896714410303762117414343169213902258,421296174957978442650025095486662788931840680638530387568870993332,421299991999890700417128437279084223143743434776443823375214620087,28272882965085370880402850850809312531296735352665075351404710867869019586,3451289535667204667418603035785324703365883438423402778998602065685995,38483164270648917519125267484403790432033687745684792852217789845086308617757698104459182773141467133232313970175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 184033388796049790442546155602251682523053234095208195796371640661851555248736590975677128593145376775600590846852280788736347359373871826658070047382164776664485508748415052811868352495827430365652076971731848984069614228669649871628269030654880691476427607417048369541057242333230070813626983093992463723666170264177703714827101589948353695764788164237760222102600236617337005165392527484243860003758977415909970010570480065084367243055991088123251943150241832669558146987185191488225906187675775321316154135972995228428244878805924033041015740754508923228114753307452260240846246584186713824791370559803428534824458661859694255433945439384314146305186837412862294217075497973566762293483951097442612999187267236880700253897326417910097052771596036031094118986439285578626198501338829876089785953707700208016921158587222205146261442412356680726777336429835943214878353505358942811497846484487359744076275155574812715555871074253179370791151507080432060681019359805049086781476480952625066239520138832567792986284152605251974412073168674467844391817347715758080988477761489495883887512594581641644938363210708662219779528878935823967197021288951965072478976533335320091271310456776747350110841333709282155661957651016837917821954259216535992867177816118729069535210473843567262341718772719371831350866676130983189087349144032104692152783600335605076312282508305616378765213002568600473581913334776411215519233606814944203735641758375799685261569218191782230486983432935039437734495561425682354551183548979613801490104282147448969037080055707381178562301238741468561811109313704450792652507202487125543830929631989170996943972238415058080366883421020682123394755469186945520117678742695898566353046419150210373635530467951488747663155881952629796748260110661988492244777216217076015600168636719996567336579518101274094144295343820262839476653165304051396872689016204252476093288544834637226526163951004096474454793115072695718655379000821294881222457606159166267926914024059082071941912834455652129008415522070362584679852260189665736632987292582249973243889290439205090062270167752955120436627302252868200146962035030705633148640647602168527882348491201064397013277469045477940403958781817266578326332117939551623294015607022046085367312033825284981098253635371027947022845073524050097299689800641656181299211567357154050242335493350029757358306144715026786040224077094279682382820660475972861635448772039722707181627167408459272022504370155336799074367153456969384677004623537179029302191344236018386367928728223128800926366008991044839495604330117218128993321949358916667284468512012654473454431125937860236333372144841851705773807189810532625329318517232843733035810332000395427891771185027074259320981978459181398714907656888555278016425208188805095291126462839012134298669132854010774803388554700590526186761510653587225127823075830034377249851856334212239602076061318426622282644436842182295312448483666264875412388282292271364406553210062663561284232442295153960351322332715226875761158992314362180548765027402372890637634281589442951307002628030008236096645265373)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [231611125858319866368995061390556869545688603052700245916113366565205073374774,6277841114919443716877244005946583281949677671551234649655,51427755732175102862551891538899266196799923219844777844321850,2416730997464690779610332048956,212686865177129276496447943445840834110,2080055731869835063316160683557780145876545,15542774161993289965401196736169237977706058654971846715723472085399121100401005211202,421295371366377624896226081685877632411368445320137343559814524483,3451269786198582701378242521788327107239001875938238218698606341172804,10304662526724178028491842681876037,421299188530856596839076014210429209772607729168166890923472367176,421299991901787040558885520830738164233824423443850476756679962185,51426725808363923957346662559118838785737055867709877591486026,1897355630479575385575490902468468775258111290821820040119214740002190542880288335,15543100273229708497855277387884334692363221344044499659998051186237919022278274625105,305886127208567416810122834,1897362868810382410797856727009333539594400363091038168372631345946201106011827801,3451289533056690559076484785159186512797003606789201171703557935509084,3644650234838872560057064107616,231611126074025770993189602912200944556295527103480558678423478807282144161381,2786652440789964359110431767999243081568452646428367409165145573328237689954020969,15543137328507515833367586871861497622120892031043392558693139075346616002747325918834,231611126141432219679295478242109406936813513905286473882267905381691810557558,231605383187432437619584729216774764978094269209104004379172126679440812420732,421299188334685194986829225583854865711218541874471261884579229311,196739293224245370057611453910075354753,421299188261089483122634695429682812798890653543038256707063950978,231605383187432437619584744189494333138785334751626727541342048713622978211463,26043881732821378181807250561347209,3451289534462810363707493141261007271202336277467219319378376808902284,28272909954657347928665737272250884844658211381520862451986679074453892749,304684727138066730312478351,32174923050122514116243,231611678348552993829870688748916218360898664621861494193154012432250205810324,6277772283673937815021114047665737693072231564016123555477,1897355630921327616376874822461653987111203541102014187084451030472070695773712036,421297581494720652073472207887599652489920640139359802567427010214,309522645683349901532933799,28558900526093807769041019041918632,3451282953449015436259808860484938950284389807296382068079454950698668,421299188261113437499979773624125472474617713807487027362323672749,28272734691963934294847304887229869151226874573659353128854112502276861616,3451279659025059370082754798132968790291284883975461342836576572321457,421291956108049218642898435684548207977428493230046518963086470835,31437053287174132051636,51426725808363923957401109731993018151275253430655569579912886,284125167235591924536389303,3723878398533314187198811385528,15543159560588649398034319856329006484432968913407687594788833704754006181152960720571,3451258266662247107533546012555475572705292584867557093262552952909503,28272640323922272889317363218859558772324462795933895650806350210371858119,249917580774117165003100735619352637130,20771683422316459934362984196910797,3451250038134927986581427064261939522126071369503207256141871801348006,6277820162831970941053008394185272126163979788100955975629,231611125993140993674645764574822548890684181805676922396013397597384562618323,231605383187432437619584744189494333138785334427068559801658189761670185660372,231611347037751945366150076387327085152754201425451584232544402462671507468251,35450820426264574396900264930124293538037655651051547627182045106654719977,343786037064784827287459221211116599850937362159180407195302394795638727290870,3451223704437139199122624832588805564981286371189350361384061248647159,421295974360406206508182594776005159003036217942506216140405911544,51428246052920659908210517035305607932331336595626423372132348,421300193136730745396302992310344628570419595438275477955383570429,51428123599955156684308735841572721976643547560960342059036671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4497382049681148809538014501155242851280490213812631003510876393382319292101916439708169448453066507497385769858124835614871437333283622057148056375517617283356278348713796864411526134143349746243546263715747924281639130961851410632774057757196996546884495625403168820704095558975904403002737293883901829953097068529300812309151862991851336256539691976271857538904453009066512872936713252693032258358383816864739094170738462416791432031814986469931776772346646413522389561965918406184925590028365552894979653650892851043283463271201580738405003855631684460627202053891954157006000284201970992932035999646555052386739542022696568562572050430276032648913526093160781304552268730099304436625248391787908009797122888131089116188222875809452106215610912855108178020401549617946667766482195302540308622177920772162639474254121625854395769443695011285419392344673499165815887898543660346952351557543575454685160055456706616608875909140658071808407951905606115091775112305310758935791339414527796577790518337504602767784342715414811447580920316119893933669113043924890123955786465157472954520446772470835805507645008554759942232730534132384445193026649874375965141049655041440567240110519225973792949725783776207497442315897638344982375372878015959847546350143697246068690175186095288769619935436809179517280103971157217221327253897220902837825805721640896564885940818345833935733096508978624174094532927136710900876485612193151600550115009836036162343601081355365714467097341867305024910468223726465575689284408089487432412081089073616895453236950988645915188711652904188039925951943281044456953448236671264553598442246646242579288988854580689546605598868881789222447931322342409010601216864810126884926146554178953737242988979725098428639556669066564105852458888135739872893383524787836112942465210678368979359175490124980453725536127117662628411088482913674850945941846654047317475180350373867884252700639014561569421461913611032815958699024048718583278530228521892020223787464842336951514937202586878593823523982008279332700064502932454743300290788214303197103524858161840152873658538338911538027931814310176308228217305306492686295626702486081416772755335953571062226301283571685399441027922220467950031455447859793186681051720404031772042022849560283532208898430033998197127648610824432141663110581440380652172729968697306943420140376989836916433072173240467580989757552081051035107661977399162976614368480888021390905593527230574915294080820789554794210969211099785442298997682637489244582487543756872742217868599143579451686605344594351109799254958186156462954291085759900831271353544154806146504012329058023879784109779137909672587767214598874128166887248697028716508742029085062877844685929243268024814116142929706042938489999044719373546087488724601231382660094549819562468502934014061046111449780206955928878320252693362182025777025437740451581911818110413449926624204601467105975450673549845234009790883794904760339594514520957935260408070256502723851336920178997096592224766591309043383677837795260226068738621296504564294033426322927236055917089080723369928116829387451504375640429481424606454654264627429669385081)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [228514578974760449793077252,2416744297419774144188091248645,421291956108049218642898539134375679318991377534683686768479219718,51426725808363923957330326344535068765951592351266327889719303,1219687656266128356013880578235401487003659,2971255582984306988123725279244,28558900489821015503961362915045390,92082364671494876976240320940938712678578795753490,3397321908036597558812127498654412491495758012076034039277909734797348,696973397761173752458366480077894745862181,28272909954654535713513528281810250103930526250931303075148500519124643898,51428123564024138707493810364256943314657574807508787823292703,51426725808363923957341218039057603533127261468204666429813031,3451258266662247092560096228875679562407279961889480366362001555763496,20284826335856732030056890752545065,3451189148238784635367957505169859806274244456929133779284257686860074,421294366932002286556630368864883414113206835477235617039943381291,51427878379718357412546875013216392942903680517089701284196652,281713662087026933195387181,3451261559077113701768938291250488570528675285590407004956943732093230,421300393685355912046387913910030700901236790304184741656645251375,421300393685343939424974899153324776315087178513687720257253191984,421295974409556811660176877509349456349615861057007699237759004977,421299991901787031058991062816981623862551848191891111949473067314,51428123552052613509926366181227149657163880118225539401953588,28272963851510605271382131429058102445578806458251520282208971335486320949,275661652219459536560632118,11240729942145695721802961387562934192019779895,421296376094917271255751480270515928281041596111966083019455770936,6277865059066054299078130688032958365651879218065003426105,3451289535065412106359371668559729643737364404854312119908123995451706,25679903520584933617979,33649041181183684423996,28272963846570876889643440894009510108297338033634887711167152676112609597,421295572625895141760613709289469757699740335010469191623038120254,51428270683597158048271525288466342236457298014202668419821887,28272586392505585357729072690990207241999862835563377946807642013559599424,1219691645897167597077750661756028890034497,51428270572849313762432263398957851821455678023792661783032130,1043079802252940652454463038018901520854639066949771379329795349743490387663588200829554700611,28272990796640298410424045724181641223320245135337602791422060235534020932,51428221703602957404901841350984404174622374699657755504849221,28272963846573488678919783175529720095844735724247813053970024826372272455,231611125979656081416623552883710716020435176054693384469196230619448000557384,1219691645897167597077750661756028890034505,3451289531248639973188307705736032584012950567842964973024439232803146,231611126074020832269560953730425239059342928967427344944310406853326453780811,15543100271420125671409626472076979185061542392261866456004064479144280062065520849228,421296777829506159138720414441987229450195795858838129875973222733,1897351107351089551269919163326549667263835475863065522858264428725835566823682382,20771683422307752566704254169952592,28272680767131876659130740687201028455371531007444097787482991403195085139,3451289536270713764175059985366487550960543310153182287744093299585365,20771713137714435128307309790146906,421295974360472057022169628704235134282744922966844217080163512668,3451282953448108127062060631503958843430980754275184817341219763827040,231612120114239082563625285617379289552105905810760333853155539250984206119266,231612120114222625308340608234492365169500438063838406383166666942576767971684,15543174375641593264689875953395690574981619097290579362566167880237485808603550888296,1350403942564537833399225727999505953960298,6277856080696209985323126411679270296687798948300474724736,2582561437478980859128708028466845044886475500014190566776520826420905073448292580820715415296233852506439836267419972019,421300393906002345222190118932691623934519215473744462404098372046,421300393317428275462169226496445195356263850021871793582168257023]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4725364856265560735837132268893834381397179593745610632021059191376544921163361582215190626960633617527251505390903555182141627527974151365196677033944745423095117989880596808789612864973136247449333674430685279049946763255208919312330122413927987621309925425944641471456673605576261930454471752188395173469695331396431030910315511583659599110361020682542084051461506731706375674403316842110196715493817227640640344545728353696206306848587941708100623273928898745768598162684166469856608100789426007018007695836215374775667479144083563697853005798642033927951855001601432618159787669196030119211104420720402785052917985970105686184508888154240630429673818086973353310734978769269403021067271859070896715854773216205852911827480963603693197286354452699713642134148540058564048159679493837612257965985375344020012408759284472924225029931301988584141602347089415450073489770730227094326887061366272743653650404970707966239391231786823626130129259985993018296011398113613486272262773077611873487832462676198300461477871437739667768411049099472431607652222380323848506864605096494520114465797580738972558844814632081318800576617444871171348348892923334242183817365983908622561118999124929802948940423342777062058004658113965494955727460069076263643849368855055765020128837845680486469903151459921716226365905537036708297506943603598510451124912855905590059621669880850145890735156019912742280284740358570301174667260076612474187439920616123701226665164720070222627303073106336947546123231548243153350592399478669401962218862487409609521353642287246778875233305752733669010713351198054203812948590813539668326632989133613741730289550596359225047960393200652080157085528840672313960417245823905990197216150691462472055865657437328830696438410136119311145957103463897013357740682956143376643453198906433235044405766789960793555522597014290300472068397876372121315259633720164721388303496311871297466038788338519296525894151788007663580913257409845516335547092429261146223985615390901695078330502724988899581529332074306945064782467498536495921684696709584761244536144938643512839331323794067440888328212228637281261931305715031322597502454673874264375859416205117040889328111503647674394864937743018288699236326411655879526490494197880089441250714948859155139150202339332389498036808275471820033598583084634871893969998858837957352744712574842573135725082420485905350639364077862817958523086595425032850186003641039299845854874786024455161954281882371097457270341674580777487358096104298593204810618252430409410648163699389391713967898323933464250574287782760866835356680291768702204075127504175066970247311799372951828449939341198267078583787559804444573075253806767648006162153039478335631637534514910634009979768439719621554975197097862885392093957179214779078170670704908252038760884473347885526158568326744314649256529669398781104843451586630294360637453396791989257080710139280930804495220308997541115365862549797627950163155183976205422845854927159261978690058927934396116529900722095570526645776228219427345085788269418920132343492756596262347389202)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272963851510605075222702198224328579033457091327358565042919399574385162,231609469385271803370528122095368727463528837996699189871661722727249022464526,28272680767131876144203258759273375458044317608798660757971559632191009301,305894244352561382026785302,1043086765628434850979257813229275942861525252024503812361290585606899431143393237775699325465,6277865060162269746390655855118882505530671714350018769435,231612119844614931716526765225152815165580108478412924883674149260296851468836,28272141502372123732859466208998002175470894173498683054246181135335731752,29856974740725743968921741038105188,499305107032317927720137402,309522645665364082809090751,51428197013063352199767050899862584378008512532573958970454723,6277847101230150224255598753091703209191923489609043850107,421287737822117265059565125142805152133056250148866237465428407164,3451289532052452373094179675435801717325484083078009791324294264828801,1897361962638208712779454407954178903811294365921517178652202794889932887974392708,6277862067006916492701479130286324249334511105657365508998,3723869935610359491758892266375,4327492740269343213090023982022200622858707901944087017679996148691852,275662981718140127677133709,159656302121224415094231012397501469200944450301651660044309804567201138550421011200521118,15543226250495252555128046363991246500507573683651331749165725263898364382359021433842,31568005071170045588135460474823787709515304068244390363390975277607000780821119256286297464251641506960304786910689931211775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17828428492840787476532762628529648737555586082321123258728874534359482017589821655302641609835014637777622891117959562741942340784350292253837040502180270518672849100962629782780191354809874168741076635592592868813900839266572525530236537400201332857249790477409766432884484835454578369251758648863391955109317928944518775947465514683401852428917573682297932327004419982267197661481748696135011892044678843535088604491293555473050432747406680921950399279231687117772849736121368614781659625705935373525422386626773299386719636387867923865680875346236073699078876272277015256523182763556935721645349462441034812702609890558816351831846584267951835320073394915683508598740043394095433507524753432186576457366372594004227314843500805065523926733863519952008015858233497965933585665908971755718104820464538287243976456963650637309146692688727405242704712059361015488310798106440896521323375097014803494705982828966897813765721138000913414090928577526026827727555441206241322531150018671228907846111999058605204041761033125435875387433061897444995463602932441947718960742203985542352128757817449884333617778732153215287254576659012122208163485206160402780735860252336697089165084213238811297408210261311908168995397788504765183753282966808823020280739740345814523986440024910993211917875244671352638374125245627088493196124030098852890826926385423214298613639164179063649165328100606419598285510744052822640665724148064830510888008176504930712186006366606775487530162279160322026674214800590628628760672528389661583110798634202854888925401207377069125575313764495240313378185009249975826538848988527399629045736342279113628758852289994293414154722426476478145490262099527416290485758265026522030901105696394421051427432205132973185032600669817729742929900522560535820511777981651765844244855872289837098909109647225903059514666017087898967812140037928584878793098412911592230739653136873849660447962974829367127888589822095224017892890316902242499948711264108697882236231687481334948901267042760922013995869094058347794819010588331618230871344405018945658940785954340359048016625322713667367493498637186229669179865420549739970988327331982347650375312347657928854707434218067896329273442938454259672793743227721039953422324857349083679863542796413885097458385416912181148187235208566982719174547227705744847113003960442265621581301260310208579815836122172402127230504333273610962294001270019001450438161064465199846526955735769530084390048362233723059553649710361695373156854196638387974132954700869847149544078425572116478583106582088946175463304875023617400470984057527855640689084810592607338382548954383663578171379208766220970885615977868592553742464782075965745712800937289405429016508861210789780239489428373661908323705858899682474856197515294641795535317741796039592178915175885150573206863642657870005424613919985911565255672508352717646037262595576084883418986312443534611990146820739950724950)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1897366485656158759170904097166896917909331039705478052852983938043581189101368375,25962128096456232308585561372668985,421300392532781578341845128986852075529046942955289992484585649338,3451292827882430089365319647619018715640935864119004425227981974058277,421300394028613961112874242358067014415100268694056225147286631725,421300392532781578341845128986852075806384199299976283455411369279,2416723743319369188481472017768,51428270689583468754778903641428635311263193262713368115852714,6277865080988801893718909767833163199181496385489360303588,2535609504140086687503584409062,93547479214702760558874761488078936052324510381544,70000534785042971754008317186417130738851624378789679311047453851463433672352566564157376539317417466,1043089252244409381487329535139505724581893066489516022675072610501252144956364819638378214911]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1362460085106554912096651609979525399875106621418876529031358324673317867229368365141297278647318191719341200899465320348325927407145073443419827375843219135464001350574443646010378081739788219328889327278705281858175903200172492785463314565327937074686195749009336282778887618167175658814602493105821977553850743189240655555255719931137673874391929302752154899299647848530662723745672480730868473157934700463248713591738451724193604183999421730610355115190395851325502388670486555610523681902096279672090630421039665570621741975572214189954275798612949851617154356268680687613597300676498137622814350572562360942017034872015840426360815904258223803133843280067126572457106579946615978453245834481460829306735099763179168815205146188310612107360906777345013695953066003907219836994562560341787916630523453358441712076833670964708742966215111398235368824837598950076406258000708184293966279840635272250971779173389451825744410012073958654432821863829944258292794328630588211284428186194482384321064009640613937176762319104599722847851136606097157541052251335861457416407088245756183306967200807970118513353618060185162369228247978459719052503266213618859862752818377610877514584972064592480186553840860630188897389780049265846514602723263666352368940759431153354770431414923273510722027230430131082647738916937120722022074386410063932490572638234138630852577035890634956721677278826508326530892983051425611965223252724436845180351679313797086882024638014738015626411774200305967101028799844448855756185386451760246090598434857145750371428960452016872960832470179837170481842338950569832242293019747743126961937984506568258570293607029262956267141106178919066674617737465901826879485168845608218854916762817814506815090347387253337394008152070914771648699396583553198186673109015473273074645118423275647105260953133940665456455461682616646032150109846003862807126309193976525388714676257714045517817718106125904044581725886826640196617663833910595551877761567868662887838347729286780829074398871233955925715570757220850015693303562839989761058653001985270333920317174899632564736824500911901402346961326444581782069327308161236345557972065729238511677751836940752832867268604982050175480486338608477128096990008696060916928513586618249883698857670876564607217150986790747140369372313177892907401036161293224958966718173210823307273404686837919234170954681240075586480023713474263838750418437133758027258029845414255283105944378908368681387296624865182715087440342514808567998355280994863037974554629515824202103622652694568388403878320750871428524713282882041467495287746435544440032065515949528193158786022812082295866399579898627850101711364202825775724841755323877167396215443618840705744141750389251279324899089536251800464022957081157829108530733045197998391731656756036959064821251594141808362092358498014530179908137141525)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28272653807186615750982030572290373031083087318451031316820786209272805187,766317930942236244042669371732639127404171893027026756,6277676490278799311197547087030988103210078076319642335045,1897360153276561677818588373217247384641310920309687205297955271366657464895190854,127329684537150694185638203480149845313531517135028590153845531927886067030662419196065608,1043086765506943935563166947952705182359043660969121547644806305933755802285218527936716388174,231612120033339495502977552695713172796039202757721128904249712135184812259151,28272640309110522333615652727835965936748494415616108353157999854527362896,231612119871574876776224376407853699719446070042370415358025548113109500999505,1043083781081821192176473649370420127722158289704851037975875065564561413715911505038027962198,10304662544865148926483182371780545,421299990798270513594276178164111223305817974151896445723645753331,28272963785682387332008435603360021763065470944952369878041861237423126527]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 897438343207840902474464316264900602004563090355352612214257319728046577952472431767301204758603360225205030841193941374026187467342415405147655605249503955032370698843510708235776303180870881674110303913829237139129236758504067460456910469565393922694525497265857130587071999680852932468012558796508071052967374082966578039175770716825553491168259817355662663471504772735500707314689419233106335254670872104283399104233076687561179014966601817222982727487685103232109438893537100641235936394563626077026485192236158274256345055293393111068579424471888711834178396681630265022796338864132538305393827983203863644221466423334029298839965258717231786820597397156423445590540898894430175371045182760924932456196656911746510938091025579730226510350387883517703501804881641139216495963018884152587527463329456226676043412149345750629693297830350719137757015839012541902833498837951868897682652496191207188219228692869159743980757112741883764090673179948358603627892224145385378495178161400083716075263263416993210291970539046603956778185178787331086815053551913538264519475979574672863300500678082830660220836125841947743939654606508480360901507171200653518530591554172201515854223537057259382004277174356478910845008021768891802096537795050561577944440882409376671829894838297162623889774614057719203033769723650114107955705540835517555579380361952490109850174611594025574336640734533975874766048546321169739124840429247940999063108749934370252011685146564765178676249970853782822517063339978013599705346016324025645337767900910051745033436413662566925854131366523112310252229466384247853735345784737085871681369736766641576658273787322619907712389952217479521763957702717462584395130668911052554347675150382409954328970289425376486607983064996675586174814387963957185490137169139363389304078255054940083653850251857143093827543263541448815650374821372611143750302706290232933579520884054213988618334209212069851452130138947344578574835006659689619792286059459542326832688154712742918438263599426217372110424057922874323819563598526892442944429616682948063571005955596581686296509362728451729140484981721184916717061133029848817006002412250743976603261465232601705980233477850810756687349163539074289544513625540592533083180415213255430105739184573071911596072642652352433939350961957645273437021839975128402827319538559860407302697429469510944461057306819027127399428477264487873129123093952618068186580957701485305827514966934649406948359232950200472231917527023299788155275980926310275602726209164204148884798309088638354269706990755340629590154568735240596847018591782862363956118254160507878834702951779838486052310986333851952090650614090323988397986207850203439838496718212405740209767529059136097510572342441943561643101415931349460105518650361352758973590710365102516800491232385732362143864302233000690576213234172916)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277676490278799311197547574363418147925097431541614557478,766317930942236244042669322147335791503048409678264616,2831225165208182464411643914120331566388678075944173387060497441958097662948194604,3451189148238784635358821558715576437435411886413413458770285783071022,766317930942236244042669322190859039596668313567934774,64283799446849889820989681241220867519035011831075127291722044,421287737822117265058449902749994613541558823909177272885484370242,231609027633031131771822614921096827601561114163348408512662338109737175791953,3451250036728808157997502864719243925054207730794691736299270438828377,3451279659024765068081549913691921609150491434978554927954306259663197,15543048360374701931498987783700208172532292724683624852515963611430332293184966539650,2290483782358174363391191434467227251797968176704331209494811071991798360007127692375437030494976451752895359793870590526403608754650,175073322435098273051676305767335315317633189313321211613847056453341687218496967872887270,127330048861655019426470189652519779728455398735684770363676023391961813096549652590541311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1519364530046748612506011274834992827313609417700132698001777981606175350992254350154493712028744277810367286784473412797365758802422831819703761248869980148590029098934557017492419306079391704786073676657376897620535314433497460703133557266560802710406300717311069799627541091545961761653830813907353616846687565938909404720486739090380918980086799780496749200112234052836091602946471285800583592159175449842056870512818043141613606698172978240205776902144574825419398827695795098783447049938053622697548547639220777024587067063474294440409705032646864558743488864732094468297429910109556734604387650549169639340886867433764933481681364956509777228400352997244294952781211035750769541412850124914015745387425983375857635353889961607646356780852049988926683183152322338555075853889678207786759883433500536592878905338893122527821441699947589730104577157229697639045773344698283049684918511675827980865268071797782007902348346661074319289725784108269822115366544844047707264039135307479950926315498038558834792237233682435604186625008678609857029209550182083505804122180155743348655340840843739308331952440738748701071088192605722139363451657016406945482326335251136613138255912198268469909421124692600968705828688598512558234700177252679407055214361144317197858162788275117092592889919194061238965768097967138035032631403709872467869154412703172725475083538454349677807013048316194276778693402519081243834986719893180884016383975220027226817709086510152203656452734107803870147310336209088368031433499486931207741225423727514180774969741958783789393236693886010233567753090152129446045275444606739730937587042209840701612347827448103243924019154341469116780680153074255140085364983298557306384533683240076781360826277407023055520014909183216530091331446996170004914809464528313882931458440093858150136362868778272127432819229747545347243532693739542314690757683087104882249964029895706126462797202360288260924738849778818218090380547351350252718560739604239319305066348309222363470621190802476500116972582832403243947321340793105438209940658498994735726930899711140802654234020021483473534601842044219924973122108477207034262407942822650785883089768171721290609759692017387407744202414925092649096497660145821727000520686257069837932891437101111153942750265214598190214864780107044350492020194690976117935186029524171741784635820908860791325049741783366108179361980786115953363132419822361238633975523833977237017978194000905592944315400365167408245825237987918815094865590927877726709187816294205956273036901177623184746961474461097792572047888455561439638527105211414469929420567774452034495040470211099306252781061835799570604493568683802728174141033066065317518915450558447805476988415742092483836161240826588812522345723755345046225937119909317423500791580891525200689939580762958280490488640043257099160913221944523334123555360849333650543513734347841919072106326991996912649898188)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93544669304472197759114907488688451111211963955778]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 67 s21 14848 (Replay.Compact.unpack 67 14848 119542923503042478599888530993793061250115454174936054149408562963277986586528318565117427198361835897791454549183178371484814631399881165850768775374518638402939410439551685264410680297208764680809063931557203142728285935654988425126722221365927933241781119136880237657099153792535532477808411668129294198820171263299856864380061865760748064868500813964504)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449657822850820930940372355735532173524992 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14914
  rw [show get s22 14914 = 115792089237316195430841143854647028449657822850820930940372355735532173524992 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have bit10 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449657822850820930940372355735532173524992 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449657822850820930940372355735532173524992 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449657822850820930940372355735532173524992 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449657822850820930940372355735532173524992 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
