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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 112709673787525) (leaf 6346382602072256233604))))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842271574514024582)))) (.fork (.fork (leaf 44532435656713) (leaf 82209907429036952849072140)) (.fork (leaf 97316510998665) (.fork (leaf 114910844559497) (leaf 6493974569610265067656)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 87421443301523)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84628054252200188107210772)) (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 101715631349911)))) (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))) (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 50029859676187)) (.fork (leaf 85232590957989897410068490) (.fork (leaf 102815008776339) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 18143888236557) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 18143888187405) (leaf 51129505521677)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (.fork (leaf 34636696870935) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 53328528793629) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 88521357598865)))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 54428443107331))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (.fork (leaf 94019452690563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083)))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (.fork (leaf 8412526040113757855876) (leaf 1368103)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))))) (.fork (.fork (.fork (.fork (leaf 101716705222823) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 101716705222821))) (.fork (.fork (leaf 101716168319113) (leaf 128105521160357)) (.fork (leaf 101716705222793) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 102816082649251)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915728511147) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 103915728511141)))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 1433647) (.fork (leaf 61026184060971) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 131403519221927) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 62125695688745)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833321) (.fork (leaf 132503030800529) (leaf 7084346957107568115856)))))) (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 134702859493557))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 9002839869819446395028) (.fork (leaf 1499191) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280857)))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 105016045559987)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399648939) (leaf 103916399648923)) (.fork (leaf 103916399583387) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 103916399665325) (leaf 139100906021045)))))) (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 70922862583841)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 6912925767))))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 59928551710733)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047)))))) (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (leaf 121510330785989))) (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 48934106587207) (leaf 52232775721031)))) (.fork (.fork (leaf 48934106488855) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811278492) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212065)) (.fork (leaf 123709890961617) (.fork (leaf 123709890961569) (leaf 123709890896033))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63228697403427) (leaf 133606166798563)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 59930430971973) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 125909316706469) (leaf 130307766132933)))))) (.fork (.fork (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 57731273498665)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107185) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 136905641238713)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067049149)) (.fork (leaf 139104664527037) (.fork (leaf 139104664395965) (leaf 139104127525053)))) (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (.fork (leaf 3227913) (leaf 3326217))))) (.fork (.fork (.fork (leaf 3244303) (leaf 3457297)) (.fork (leaf 3490067) (leaf 3490073))) (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845)))))) (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3490079)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3391789)))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (.fork (leaf 3506479) (leaf 3375413)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3244351) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439)))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3490125))))) (.fork (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3539285) (leaf 3178841)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3211615)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3408241) (leaf 3441009)))))) (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3539325) (leaf 3359103)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10604306462) (leaf 11678048302)))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))))) (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 647179) (leaf 1695755)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886)))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 23] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 24, 20] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [30, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 43] (by decide)),⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [57, 53, 29] (by decide)),⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 30 2 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,46182978195471,81369497767952,310099059052561,327691245096978,362875617185811,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,94567933251619,94568470122532,217713772433445,367281180872742,376077273894951,393669459939368,376077810765865,499223113076778,499224186818603,27651248172,19596021805,27651706926,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,195732667797565,230917039886398,160547220000831,230921334984768,195732665831489,459649822396482,477242008440899,512426380529732,442056560644165,477244156055622,512428528144455,459649820430408,512430675628105,477242006474826,512426378563659,398961164933269543421546573,58794086478,63089053775,55033827408,63089512529,63086891090,34536232497912903700564,204530908565589,239715280654422,178141553659991,169343313154136,239718501879897,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,56109797486,59867893872,64162861170,55570829428,32174977212080062009461,195736426352758,208931102888055,195736424386680,490440443531385,477245765030010,490439906529403,472846644777084,490439904563325,543216462696574,208932176760959,208931637792896,490441517404289,486042933760130,486042931925123,490440980271236,490440978436229,481642737930374,34536448719079703908487,244119770468488,244119231500425,525629111111818,543221297156235,512434432610444,525628574109837,508035312357518,543222907768975,525628572143760,244120844341393,239722258862226,244120305373331,525630184984724,521231601340565,521231599505558,525629647851671,525629646016664,516831405510809,31947657370,33021399195,31410196636,31409672349,31408623774,33021464735,31947067552,31946543265,31945494690,33020809379,33020285092,33019236517,26577834150,26576785575,22281818280,3664450022650534889795930886313,66311590058,67385331883,65774129324,65773605037,65772556462,67385397423,66311000240,66310475953,66309427378,67384742067,67384217780,60941766837,60940718262,56645750967,302267762492004626020765880,274910391472313,266113224183994,266113223659707,266113222611132,274909317206205,274909316681918,274909315633343,257312835670208,257312834621633,257308539654338,556419732115651,547622564827332,547622564303045,547622563254470,556418657849543,556418657325256,538822176313545,538822175264970,538817880297675,279308438048972,266113761120461,266113760596174,279307900653775,279307900129488,560817778692305,547623101763794,547623101239507,547623100190932,560817241297109,560817240772822,560817239724247,543220758712536,543216463745241,279309511921882,274910928015579,274910927491292,279308974526685,279308974002398,279308972953823,560818852565216,556420268658913,556420268134626,556420267086051,560818315170020,560818314645733,560818313597158,552017925607655,552013630640360,30507002302834934255472677865918699,25962752060549764190503218990452973,3723878398533908715133967536367,35421856170492501987569,290175846307156131593326835,33946116849130403926262,35421892403824187412729,295012731564574974149791995,3367337155829698736959615799560,1851340786573205404646491160354512563736841,33588581533914097254983533853282572,311907879299243541086212366,23909610725211147211023,2416152849,4026765587,10469216532,36780085526,38390698264,40538181914,44833149212,3490025758,4026896672,7248122146,11543089444,37853958438,38390829352,41612054826,45907022124,129756600832301,116561923903790,116561923379503,402469848453424,411265941475633,398071264547122,398071264022835,411266478346548,402469311058229,402469310533942,411265404080439,411265403556152,391704363136410020340699449,391706724319651455163306298,391706724463766643239162171,31289353326164871090492,33650536567599693697341,33650680691583862575422,394124871286943072905269567,33945864629959086248256,191337842970945,200133935993154,472847183614275,481643276636484,468448598135109,481643813507398,472846644646215,481642737668424,226526510551369,222127925072202,508035851194699,516831944216908,503637265715533,508035312226639,516831405248848,25962752079892577304348280902127954,101210296660,1677082984009473337116014682266613420593497,110874169690,37635807919851809476958,93181881081063554290827707446968378520659747344737,305892768649057683332469091,257527913381994995692802405,2079965361398734984301899256167,104431063400,111947714921,111411237226,86177911147,110876397932,3050432971794649084212494340461,139587144321126226558567657786004550357399794487662,3733767402735228284338795843954,658865096222756303902982649870322852565364,114094936437,4209126706414113260082641113462,461828554846805744978694520,473913975381508598435877241,2476177510334555939557612818810,494455678061052546466845052,362213089491720272475294401758472852007816082185458061,2535607095586705494856107430286,115708039567,24339961177119318538449310005236113,295012731600610359648588186,2060145022143449308805405741467,117296390357397353511685126152612004619517305622940,2476152119350389026202514690461,2476152119350389026210031047070,2476177510334592010144664064415,113021456800,116243075489,301056917940763964056211875,24989077512599129068293972283920804,2060145021258005580073207730597,291385511383846930658562471,36750364204313750999465,20771653705709708026163038458679722,228513546299462681098326444,461828554846805749273661870,295010370147117758516138416,278084965896596592349352370,3268312835528038054057002471860,291386101679666085457367478,3060342529211794655077981491639,85080896343200216257398988732896514491,102823137725,110339461566,102286266815,113023685056,297423793991242605182685634,308311653576219430940381636,28042366043830084112838,229723062631056051436032455,102284431818,3773395991840173693419877044683,696981374102783336584288512231770890441164,15416443854579744614076152982016461,110337495502,478750269027835068952154575,484784271504135513069195729,102285480403,3819501137640591829,249921312668153555985076168462700843478,3773396000105323967912179667415,696981373615926277934134157719443315626456,295004909280271238586569179,301050571450086497807700444,308304126367774272855937501,2525627403204806843238224007646,2198811231504886504404969624031,113022505440,2535609513438380717716632736225,37783417958417406104035,309521760131528172886528484,3783299521305122794240196153829,3783298312084155274431668621799,170161387127468202615645079795671437803,105505985004,470277161668759962972721645,67797605706495997883648211980384342513,309522645683378482124132850,2416744297419774144189433156083,309522645683402684265075188,105503625717,24015571433298488652639064568369654,27009186215327559356919,302266581756288517379789304,3723877189608053071708579172858,2466267943767591120958275129851,309521760077451992008266237,11419337390112333567633306467140779668836389375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2443436650096707796016339484114604785640908097560123284917700907812412552510860758613957241854668581217376746603202085380116446704844673366821866855249658343901589559647942048902063546129656778040877696713546428840859994442572509106149180010300664800192366356657000154173665376934918276846995936946815956377064127913097503787716686166796995400197045711881584000858921817729218946802271131697026695605331430127878497696889315176062251451586504217660405235773900490306498808916758389151045251902542373793821240967391494366614399794185402127522435584153159824345474018183559375141418046611095099737402318756356647207256199540042914823570012438212906233625664156775649471050852844399444794690693776044200154649133884233508908575854919569017040724858788687384564932432911902972711736126401194530102162573726373448521892401881779895214892302527682594210256289638442406055418819148682292396383947257965265613512842044383947870060962631790603442918223977704423571693781015474298455800818743049846784091487270335185704221525511443143989818564918567837513292078563885322246518090251059337554903657725533985958392793432312840764807091568262854156150734719868261377339585138262031360162900968916522097904037500064396256376968432226562609253108341725408486160520261309846626414394097336226929682375292622882628250859358919877138980563661589470931906768552754532491087888889681119716401410687958194986382056499555455887653958707165049369638529685927428623069852570840356412269444713162183918520394598568487992792689442230779576044256151552357371958190942011853735711065348081010482754417631488513594060922842841778863505332755891869082031512847158837703123724117404357003551312114092862719986361165614866453862715936978985801424247603270486505853060176400233505595696406224133762584606323579721746839788943488133091260921508765630838554348744872037137392388464784231430284112366965415561302301186258964432922066022750400678845911825809881024816365004630674221067773294352027321231430547814709504244084515708063881571485017992725206489353268842336506719745348527540925755671697993793222246452653375511145335935771761633072526011692234831717101295378814996398140366447397267963552413785894587640926455838592754565476160119302818357127578974515414661153991293356768730553759011818272589388759579399175066731850061855534815642125795702258273423942009568785284600771507231583824716924724597759458999504479163815602366019041062108164628628573924049005707680244351744874947325680290797621191816353716171168155800517632240992099547608303927607963690084672164895447337161830511973298125937496290609030463801470682539643170491139518603756906663199661273814435728133687045194608831762037117279086213822605999955360896481661463127224069401444463969291141973106837328797281305802338783022564769644648317121819143447022674561189655135499402300176988166834291277096277665263884152283422839799192439714429651814960113428818748579929976542714471210340519138336148890748379508782594972234668756353209652072172490993373557366387673464592914106235412930258835764089650656085539735207584025939506895574361066595791889295305179985995478771657087689365718183196478236195752040476234705837148820636971934279361394803140378530059304624408756342391158768390275703796470849736282909251530080072724976535037055262420633225676495321231761420364137937809829043105903548527288583586127893953872168904494316558719132450709840924109292440312844789832984693703717654568406687383583126914829713953767234137340781880951341111114139404082297083803553420702037721891279294735469961765070971457388048532820946413215249274539196871732990656519873588967181458410536358666435275248114407033166250345052809486047036500224210322846176752182720126595221127957739787639228332901697909755180400832035652666455292186916147496804125345973601135357103936498894332225317179280455091042324335170371308315430440821396343622681672119290281497338245481758878862357994518155015265400365529672797390077978663596533948081844920815236595087609729742064484224740023997083305541585017718454076644434723003106781526913094952211655453736783708194269027723037156271059736525356728263672142779895757086275200979679054118454871492617213978995532343341525043269762811739460235242314040136892513298430113859485851345189874053622607982155656599864064501129941934873930977893201255831991189066309714313218)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [170161387157184808187556202357419348482,461828407236833154376339973,3763492480381354750471275680264,309522645521242297663721997,10304702164991478401066422056653326,111948763663,301056475002715806500065810,309522645683343297752044051,309522645611327497235796503,309522645665370692764242456,20771653708129330841086737917317657,3783299521305032704646872273434,10304702166201142054406405964435998,20771653702081897369456455469699622,3050424501049752422387882791463,37783526058004213338665,102286004779,20771653682737313368193502722331186,111950074419,102284038708,309522645737421677652578869,2416724951802412891149093212726,82956292663,3525797111177821447951515521592,37634727005355653272121,295012731672674566863458874,3723878399419406515654096589371,2357267556681259363553881133628,1881880445346907620353327534653,101211345471,3179184781248341435960600040001,2466266734841771506305476989509,302259054529800367040696902,2535609513438380752900200043080,20771713129248264249400481673581131,297430878405763610013012556,3050428136091370625695795515981,302259054439693164347757135,3773381483992360453135567819344,2535592586705838537842948084306,309522645665335495506235990,2535609513438380695726400180823,2535609513438380695724521132632,24339961177118580650671964993720921,2436495720376259463441191572058,36749283289814641971806,309522645611292299977790049,37634654943360616010340,1822452069906183584195434549861,114094805606,101209903719,2535609513438380711117683921512,309522645683349892941976169,696981374102783336584288512231770889917037,37192671561568915329647,3763492480381408740881655829104,302266581756288516842918513,37192960000856571286132,37488324078818037895801,309522645611314291016176252,37192671561571062813310,33650104160455031427712,3525793483219698919142050632321,36602664210315653419653,101212263046,29856974740725743986936139547644551,30830530399284500837764638853993096,2357267558304590876233798455945,308312391481982579375968908,356638134624984820550341262,301058836456188620449813137,84416119848346442007584596206913098390,4594126867935236770,24989077542822864908519858592584355,3773395991840173693417729036964,70456386216624323759461067773664432856,30551177281039104840410,309521760131547963826410207,111946928864,86177125089,372358007887384040822149907,43204940494870398008804077117526119194,353934872533978300488123161896154944901915,2535602259293131199580342620956,2050258427971232285393815507754,115170382679,51427436940173509233151416467045806601438454348224472843981739,309517479820038234369332144,2436495720376259463445487063985,297423351269384840449135539,461828554846790351815906229,3367340786149004507199608329142,2535607089239926408871342543801,7871663438107430137165439016327652557014271048367578846188,3050356800613450062417428124653,3050356800613450082208637424622,25962752021863400093065538874381295,22828642178165128476514806276129153328407558827030848928036133773927345652710194222079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6316638695325396504505523845720920796470606890847006618027449983992031874605481552822379207590775111941007487750423109970018453945267093210765256967338005724955390888767688415821432457495917064284009314988696300061635584263895454560099706450619396436639212734920779668882917539241565847540479720701495676057001285609509614690749046701740003080822361822711455252665299820440109077232556495842067680840555448041525506499377382159190011553075300973043587572518727032922249046501091902503825523015843527360057149955090029052480022534287384166905397719686515753560000994336888332787208111859134412367742821252293482083360193315046009013891940259009955172117156971107734430938361888938787401655654734243914741794460323114488103537668408460984096191476915845250379270281883695739812533273063852338357856573856174304516838778047929970977037834087490701649589372451519467241640636178517232755314675533689054929338813019514616631591347379412697249515573581791374790374705942522133352630396888815883771388191568343406920543454276488073388239233650932334475196228887146115365608300853120030010279367005358197432268349624396962341860464969877996343826990116196042765168468680190490841180017283897155940977378268525441414600742584556046477140810555803893971678953292075248625594789064187746557427090195167960511295674115947901415837957400052450201142766332787020728661653858972330693987445386096508080782795699821590637833142326432005769482796707293048462161041325238588176229072415814346126214050824537726385226831685027662758156852631341590116984825171896296612616902059943671474778216681299979984556714931327494598338300788327134279701439757064842102463913033783180957400354658271016118629194179530114886260849612601579054567108897290807736027417473759457002637439446815152944705600857547990945340973819665202362494011390523821732823054142641592344643869945913384069112624412908502913600050290910555652369668661413812481219946572865185714966353364359995208595469971064717129465243272372882622632774292382427673306107835363419877837039553304461893901146943208303472794512811695205567682113465093546643603056480224154202073887878745753717386625091592815730976008908288674401691860728266763321680423330584931344317326642998005159775744453798890131162977244450864939430688283819147415785749083283933706672580701530884916317886209271837489610151780379802649490053539101269061083835124651712851832425568039653088071833384737935749903872065361792698145192338780647682905528837281567697339709327322283771189894122692532415249713898877737687738596059819870157247474100548563002766876980524677286225002861224127897899877308673825613005939754150203116785586051039402612783710946919416234835432367000519327330230243680880902286009095799126610106149610288354411360235197311663102846450942072376294230196905484875617665590529461148886444817772005177862872326692544728378315020536813527583633302073698946315426498999499204220924208788010497471660184934723483891624001351568582844626584496456463713758695925108303124617770030630990604639528286063643539517474400573156325934753006032122414096214144244057275247381614153517381607842371773449714079392649942528572050963355032396947293293872323690440982296884768426599123981)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3783298311641415349487571768344,30992789678531565930457468298040359,30830520495764186554687255288386601,30506011840789780536677421177148459,479948568225676996370371634,3733781910583041524623105070184,30506011848043778176238361639556201,297423793991242607867565220,101210690725,24989077512599129068293976579413159,479958604479581744309408937,400169500385016218778801322,70457359891139638563532955323616924845,110873777339,696975387951878086046353748768250269406426,115168023818,3060294170850303987673679402252,3733781910583005487027845076237,116242683150,504130922225378620865123600,1938453072505124126963317885607733932201233,30830530399284500837764636974945557,10304662541229516724192954207573276,308312981777792938081490205,30506011848043778176258149627237662,114097165599,4209150892753042071183292896544,115168154913,253228318989209752806616308309103351080,696981374102783355927101626065835537732905,2535602259293131190784249074986,696978715322273227601225813210044405650731,1257898213499594034883698890032,303466651661380148934579505,3723877189608053071699988223282,27585315141253940271372237661836596,3723878398533908723922275439926,3723878398533908688737902826809,28558900489821458297999871284516156,459410555597551108461860157,28558900523671824005096054492927294,3763492480676610742045980366143,2436495720376259463445486867776,115169989953,4248750463800889492696113747266,25962752021863695313052498836362563,28883270503974387380156560709915973,2931643918988356115240303334726,766323411707191597816184633343442505811504386391577927,253892933046530587658666959617190630729,102821303626,3763492480381408725488492254540,25962752089563983969367094224262478,213351479155282403686396023352931915094,30506011840789780536712618435155287,25962752096817538850997489246410073,111947453786,3179160593728676871368181159260,298640689452888005488022877,113021064542,3763492480381408776077034001759,36749337333016075900258,257527470516024240295744867,4209121870120538982411681273188,3050424501787622185336264856933,2476177510334501825987165656422,114094019943,309522350517430315079472488,110873253225,461828554846790343225611626,2416716485041508486718147040619,249922448552422044946299815446302037359,4169536812676645655884194387313,24015571418791378817272311907095923,3723878399419406482655862363508,372366714822651027402134901,372367305118461386107786614,5397335743342004957008384139956039195459458423,36749283289818937464186,23041728506159402222755220095014267,25962752021863695313052503131985276,231611346997318608388455587757340867362513993621016916920769080998920736118144,305893801864919384413312386,3451289533056641495266261233274855505950345811794574676598943699080581,34831632655246777521543,3050424501049698372594478257545,111949288842,2416744296976998214634350712203,28272963882771977150709973821418761335856059405029468509929539159196603794,3624823851101936661010415195539,3733767407458171298338078070168,1267801733813660860311990474149,285340734711801393967175079,83086648750900355681845256572353123755,287123632921345234632269049637967238574,189424401348636873194902144500269454772,2436545287220325404174139561397,30830530401702795198825277953578422,489630011036498777707058620,3723878399124258614864468776383,32470161148251430589889,2228553225847625515833628431811,99063207364,696973397761173752458366480077895551161798,2047375332365407684828060050179816663684554,84415795448678549124518348053125010891,454574999821002989960435150,37192743583977506772435,85080896283817780883480220993607144916,30992789678531565930450872033056213,10304662526724178028491843487176150,696981374102783361978372380764608531011032,696978714916565614411619260651752140183010,3763492480381354750475570648548,2069166696128345225446328200138583983822311,114096772584,696981374021653712682104382214966485325297,696978714916565619247766071659951260046835,84416120135592052156078966266611766772,2436495720376259463439580763637,23909826915584906827255,297423793991242611088889336,302267467254038449236809210,295011108088938300936132091,29856974733472189105270564448540156,33649779844097590302206,85080409535713575534448343484636206591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15247506524049945799314552115267569255890486136897169616709024851206324177392098833924626221771495034972893819015314798530298368559613520589919951067856039011554784583977626843140801489951458296223642109491793251623968450573928052546285710115735728087768509073815845814575788198292982947659572872774126812610897263778526489305791183638491631874947821184836020629589981241905902665086802259210333027117266638605925456231797945646817195185099679583934632410741332126559969769118800786143324084158269413079545660491694329753273564408988951469438594976759996518973113934985929529124733396343277301781153576213588194863527192663419568638644175967859874480354251247879722899279367316945570392194186016630975112322422259312608533923623368613680687495879840112576669047969331085504269907347296600603211448209402441548513645782170994142915627302184094600600608383031062730134281738008847177392994744549165578923987424813174084960922744160557002785621408019063759472708926201919867909691608436782355327180278004110437993403322248367749756037447594054893890321836099754242173915977152261668753640891623669985687856037039653315428473536170050120603469732046918263211763980617292649382866830903095215755213823589141882399014257474181158494728386812606562440609025072709981514219363262514807449824929086216090456187217610858570439862902363039312779768919573496935331790166180344472713664556711786907109651295013826026317462342866121410078570631896180080101605173235595239262322969849143903533296290502240867813488050555325760138557202555192059829518811197177155611854160542200277624917891520590856568858481915527045845538766443825784170200284261372191864882341631117085719746775946428130829243783992488111295850003745905857375367209738111788368254191125941023288713213364768147492206951948817951800259092656022181780463179139355374156297065451724262823226534034808634164778021967547996153875966105611291126479293556582960341397235893896600901218653788941972293413018736212581025538630512162294061916721142296207443468520989330497848205235835594449206074853687601494067439247141976882150185431197432874571887148753104209805637744657292793436107989288360317290186531521938062742783006792234731539801331883307777816797006246660438308260961001017903199592151527827742696882097605885538734502692313054835713649428231773197910513829340624152528213239475691511013547686600970577073679389821949951519732215188698813585186466596941481735695464125927573443668106398657323213381308466880111056084470037395470555234970722096972988105310732116706786142565879524156649844033858856453452096939639880349420891121164655471092154432135797910878963578707544867622344036940591409524661944189334075345686717926618133054719529750787799182244201945232058825798945121694717472244657410314031652350654322976386516033650336076501597334436624238978456895022987346987477837837801295786579330034764442021698821470454006150321416936243343955264678983086463450808512399282309777141125684026140278434965266161449334922531378003775234086999842372170156477810276407324527156201792503531755154669075237205320997502989993731052893098465997701745827472340874949675802953218238115745032349590625789510031701630589641571049944974033234809807487834319687672465675450613092611330272846065905813050236244283942417807159840997812237235844304230246811851432658588)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080409535713575534610490663407588864,35420667275173707650562,20284846164662158320711406885869061,23909718829193849738759,34684040540910610683404,33059484033738884519438,3773371812585659403318149387791,4540129834176255505,32321614270791040505363,24339961183164980600127593654916629,696970071039894946381681397786508253992470,25962752079892577412450068075025943,303476393019612087007188504,37191554706249824998938,3763492480676610709047746139675,32026394321216353146397,37486702611429177890335,470287197922664710911759905,459410703171527897864082979,295012731564574974148908583,3723878398533872701722326570536,10304702164986902995967419068749354,680637185043761743939122031412482794526251,30506011840789780536690616122512940,304684728561435151883965997,33060384698677232178735,3773396000105323967916474635824,85080734133502650030519274997690799667,5709671416650001142840272022768066078206072372,25962752094399687247816819125556790,3451282950234845045740623424959961602448641047290419582419744265770551,28558900523671824005096054224492088,3451291176351585448823385549962328162318201468887903878739231066986042,3451291176552575303999028605513742091623018818937868752091854859572795,3451291179766843771252462288589196007899601667345088784003279159727676,3451268136475298053580233493539417957181585844200547672465021399373373,3451291179766843759265956476204432838140713316214150032090941182875198,3451268142502051407205723251084463105928826207862066288620230509762111,421299188677877386597151152187153024504472015406363169607430084161,421300393881410580839857808658722280376423907058608506702056560194,421295371390864625918057422813976483907927776223558678961504294467,3451268139488429498184654081394046947416250797256626081233043545036356,3451241811214865812642120900886851441803051986811934871343330608715333,3451269786801282547683767776229478601102391246614593692195042637026886,3451282950837741117332105015982939059906431108501518760833949425899079,3451291176552575315979688411349181651007166645371649279058193188558408,28272909951363928014548271522740151778537078182085979893723414829563024969,3451241808402380914283559014032497039573506120426697535187207821629002,3451251683036883541190347865902869678524919526422641080201482534295115,231611678281139959911144413810938685504369167258335858289764984944367242221132,28272963859735917684490751100171406509017942141572897983275460544967743057,28272909920095524359079027391404137047800893382316108409402436082157393490,28272909944782110603455176081154792037700052982636095308992306171595363923,3451282952444581016025965887604045963430551092026183240154344435127892,3451269786800914682903445975869544367840595463705500856804778814903895,3451282950234845108597982058740209296168135735789490215998593013028441,85080409446555291025279223808734008922,10385831803405642649075439992346212,30108185147923100735077,32173968282603196323430,33945143970446965806695,34535439789602838222440,31583672463447323907689,25385530408289024743018,3451289536471188617030026101247407389630817094473565684594064883619435,406215605132538870822868588,340930363831959589640279661,360275538129070279925765742,442483380261475680100226671,319167042135229309839873648,355439244482743809409619569,423138205676134613663028850,272040779628476411782600307,253902021312832249476519540,406215605402765844656952949,406213243949297436000261750,151133585431458815287268983,308303240906033340366493304,279289906697023172663088761,297423793973223807016081019,1257898213499540007081870235260,1257898213499503969488221247101,3723878398533908715125376587390,3763492480381408787059264886399,3763491271455481050856539723392,3783298311641415378067088447105,2476177509596668168808595822210,35049271596843900279592537636476548,252583825181264243213455123227094587013,493256788495342665231177350,493257378863210619048629895,4090301396164705704361229620873,115168220810,4248709354123799555275068380812,4248740792394188442878695839374,113023030927,105504937616,105507100305,475112864947218479671547539,475123491568991181428037269,106577565334,106578548375,106579531416,106580186777,108727867034,489619974782594029768021660,489630601404366731524511390,109798790815,109799904928,421296174957978442650025095486662789020972363467095781760117413537,421296174957978442650025095486662788941744200952831444166573463202,421296174957978442650025095486662788803094916552868853377871550115,421296174957978442650025095486663356938344786028150694482346415780,421296174957978442650025095486662788882323079067133190971415500453,421296174957978442650025095486662788902130119695699275369801488038,421296174957978442650025095486664005975452102881604260794387568295,421296174957978442650025095486662788684184971164542372690264299176,421296174957978442650025095486662788822901957181434937776257537705,3451258265255759402189005582226742896968931024852928229681731359119018,3451258265255759402189005582226753530792897304179911478161411157169835,3451258267264775272432857840255511558047257141289836353926948702820012,3451258265255955597537196870497656541306197439112642098908661237585581,3451291178561125229747943646295634274313278290887814897979518935275182,3451258265255759402189005582226741566767379578961775145525202748184239,3451258266461306250303362702484530511876675835193031578577035586344624,3451268141497322732863353476727078471406159004103792236118773517424305,3451287887552010587335859336357269159612248518375455064735393852069554,3451258265255759402189005582226741567416416686278628599091514789598899,30255578934535570724532,34682797512225863112373,4863988760683452088,51426725808363923957428331656732596300691244134938987476195003,309522645737428285192541885,32470161148247404025535,28272923426401953587403190900964014139306204893755803928325020603674171075,454574852247070182097589957,1198451700629332496592531134153,2505885652097600298778958632650,2416677798529620899475105158860,276876482852898319552911053,295012731564541987458782926,35420883269812655396561,3451189148238784635365399877304526072489951252508537561855054954010325,166173459780896683451945461498086233815,291385954105665107338073816,421295371390864625918057422813977376551827783811284261022806742748,285340734711818994744170205,3451222058932581877916581830158631708723400156522315875798224357725919,308303093296032159240263395,3819512132756707047,2416735833167861145145346496232,15543204031988363816607770690926737000242313008413488358724126780655471838699478488812,2525695107773648276458404779757,3451269787604751581785884327015216353765684043836646684906743728609008,421296174614663522535611494171281751146043851423883735648311351025,26043881732822558899625518589286130,20447046011897116604632826269275892,308312981777792936201656053,1897349295007214056331920395821030550376186039202545850664278432352672054413629174,3486308759976618438091416278775,256314706512447436019898104,183777976401605026627983097,231611126141432219679123811802038032648705119598755215497633141469258544223997,3451269787604751581785884327015216353197687443251571365656427955656447,249913038346299138246847887147439757058,167502525477800362327216208234809530117,302267467019816075650635527,2416739461273719753907621893898,27156778182317086840588,1881891329073773311748234581774,80271873807,231610021363185309610830126446285539703851444232373951158410550395007902062352,421300393979502268076687710350362414690289786286421789722006165266,308312391481982578569746195,127330231016534486701560997063695075334348305695243939240824507567021249099710914611812117,2436525944407211570107343935254,34978161647371867461399,295012731564508993519982360,1897363773767471243408752984173158099747645404918588656813599782519091377455666970,2436488466673677744489534297883,3451282950235041279999834305528835870512197124976783911627631906166557,411048357058066173695498016,290175256011325970941253410,1388519560130853821529954436256943968491299,696981374102783355927101626065837685741348,277154422952952319775224271699651991339,10170294133399294109311005329875657360950990665,309522645611320888086337354,277153449070441320806481346283101099853,85080409565402373451361176314947868505,696978715322273223973710376501422668945243,3763492480676610673863373526876,443691420259010822885676893,277153449228916991009379161167478527841,16770857370669050256152377948602193532389824356,24339961177118137820708011818653543,2416730997464582686614689027944,3842681951956134581177951197033,2416730997464582686627573929836,24989077562165678022353925388539757,309520579431788082558932846,2436545287220307378776486647663,279289906678997778231400305,279289906678997778227238770,3451241811214939372428082463552052642460355201652748570821195421620083,163513705180270131314024230653755332468,23041728506159402222755218484008821,297423793973217209137469302,3921925832277013384419533461368,32173968282603196487545,80427868072397680304756257846635304829,3060313513663706087305293993854,5174273840196140618334971227265175119138002815,82955900800,61149356139072222536005628373580257154,277153449228916991009307096971806906246,34535493832798366832519,36306615475246240864137,3060328026086924428792954492810,80426732138609165279380033112810231696,305890702469599640033040273,3060328028448395935792596391827,231612119898528242028041746099516687980691219452714041331707818753253020964756,307100218566825491315857302,3109858921414632362678089488279,37783526057994817869720,2047343430893508856518516177117276456228761,2292346735076584550212145894468149568477082,26043881727984345999176293940336542,2535591377779136125314677610399,7553024106797208068991250214271067637046718848810766964642,3050424501049698372588841572260,2268127411667122595333709862821,2535588958451757370159563675558,470287197976725500236961704,3763492480381246525530747344812,26043881727981984815934859117729721,4549874753373461475668332866597104210155804605,1125473186273193690495435806302118689965776031868655553,2228552013379490587304383485890,83086567542033778560863185592665511879,10304662541231287863867394925828044,309522645611320897482627022,3733781917667456045622029195215,291384773153545293903960017,2069121502376488532258625379062502541662164,3451256621960987091125613598345102862865974300557474291274475608381398,28272653800602990093191516977676739416396575814480843422718009625350674391,28272653800602990411974535816823104243332222051447414366934006340262991832,5397395639021407137048467986849182812005930970,295011108088942715088803803,85080896432399607344587011642351163357,85080734133499023252970383310096603103,3451241811214865746791606913852915900911486666638824783800985333962720,2436495720228595432264582240225,2238421686427551918456736684002,295012731672674566862411747,263883642161099218228120454721857394661,2069121502376488532262019579972065099388902,32911838036754411624423,2228535091959916952035344521192,10385831803405641748329126239180778,2337507670653596706381431478252,295010370201160965587343341,2228552016921805888008971622383,1897358344135595315921971209400239453312835928719334829193236054958425718192510960,85080409585200949090504828480282990585,265995560126495510560413690,3050356800613450062417428781051,2297893588806168727225953851388,11062509097488693951017125307846798991126665214,11374730455193182340016615544832707070337718271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 53522799148501429618425685184927979690663518267145054887505625774145576049200198605206506059917149881092248973154964257725675551093366770946547167436249200611994016297902593301458448661015713890211445787415767157352364456390069831486244157038875553769842349454097171101655644691959632445574726035722026447148338126763193270393407791607977836468976967230503264638950349695535438681671117408484321906104089443511000836908039744652425823165023957614432369855532200059170851784214596140310184363052605869489391540342838601447714697226370304619294093087155862253751810827051994431732422094364370236233086202142166932781023834528507317897390863144799590101385313854800081318057508845809504949515197361109308393230657235864342073583131400763830531439328438968681049207383188666634841231247206672904003760597911381876694520875504062665265017087027157291374993769701532704442694862700003016559804105323536012543648518594833235416124855001880700509161005979773153520925047482422475460657134204198047011078970880187767466437236734639876113118266334267583022879993327530193212268239688477500861887615549315983111815297703003760076348641568824517384146484868115945842851736295271779631622370681319289806861792781655902170920772398138609447125076300939627366205050452566074310791077687809815477763860813539373379372339467495143991643937158612327930217547252066054726399955996776576566610215317712521127441358691159818593421340645244967298081081051299870956177681867471602797630149615506910720401410545037359113583986938429469712411847598372049963340643755812577733230003263179552666279753352405255463753529131241665927682467085441910422428932680351867802954003730447088427834208433377577225859285580550860314214045305092066063559005706018377389705384291499043215144994482232766674291070967305987421376296760476809761597711100451759876070663588484758218398526335333067662972962896160798824910832221620352420865631640940583995005949476291334965765860317624716028806658100198962824424262181303934743648240120442699404866448020114555129073255104330090743799122929242807465004339836085042821963016857670848634520218418864715644113502311459972054097171707116326202107596014628714372736530846406437153650529679842528243508639051145634485830271431182624997744392380123346635625408198863390075317442682192340576757639799309331170273940328387145758404107742118184969703000857885561926711890791119887200517626797528858673700466122821556086550964913125605202653212957531563988049243316670072749786741706445003733328885300061469058353814148831652579014442656275018145776251199688984426810597060257376103553215281794749231477898267633562223315960369256023814645015875975161716664330825856432100869018314998716028613757015520305815219444546504873730117818881704432287017827362359682245631300586165573855897085616505073524831215400565483499740566536477141773023931495254679285676107591554682608797970018491276837889275035182780561490770191730638949227441047100555992467434076225014880792156022690329297844835285091808633459261744032814948989626938654703446260616585668052357562028629381862020242567294007139154592016250688243107772635044228318652863437403518521830862750624014896249496332118734018157199198178096635429285096831037270310252283470180539918703504510098566200161580078117360739390607289410701550823429714785487780239480426554290724999257703896892505989203437705797483577704136458557127803869377912068636603426130682720702462512751518850517465879854208905047773046567810553616454714293422778212372895969957825897846240893125221050834764796031355851004000698039822026766041215122227985550804811807764702046903390638944489400087544673539728658061597228495583169549106312236735667134859557019535697581507484736025624984639670227626060637231577813982978427285617242030121449199231073919063735131353968823983571634105241561836824214435460166600835258276375913341110036058508736640220997873434849434861522977149163507643127898924916232)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1388516896887678726222996641882120607733760,1350403942564537833399225782042702287706113,276876482852898336196401154,37487080986365644445706,28272882978252621215061017168600166252816903724073656635341802349746100236,20122596786517113258000764537804818,1361255759516408360197053730528824851634196,3451189148238784635361015238588068154239950664171794532844557982144536,1350403944430539332438731522341208832808987,24096770406033785638477357816879136,696978714185903634628921937929201616295969,696978714186309683797953633063040772675618,28272802088538789489690562738489975662501903496499513337762458623267477539,51428074437366421970140669302093746168840731786284533917063205,1897355631142237424306230205098075508889950276705003680011724245518015055675693097,25962752096817538851017280992876587,2436495720228595419067758450732,277154422952952319775224271699652515886,151550166063966664552422298146500515888,2436525944407193544710496950321,297428959638095568348846132,2357267556533577324573147830346,309522645611320887280113739,691536856150918650112532729344155108448333,2535592586705766480249178593360,302263776968369420979116113,25714123101295973877070237177899863084182332897270429345060967,85080409585228759254296400410623383659,295010370201167567220512876,34978918342278345529454,23041728512206245164304390127392880,309522645467170511610943601,231610242556067740248254324789350768541414186496853516436449008926390605486196,696978715322273238481558189741706977777782,27156489905753658497145,4120019202840044132796371835002,1897358345350518378862136266934688036199784539818764924577322251169850164679448700,272040040677724198036314237,231611788709083154867799031257797400621823250803339658467116071853891504740481,168822178809387606603971444087015479427,10142403264407387126731452154550404,1897351107351103057571928772479822724531872576249543348454050932611467557672491141,295009779833293012843763848,33208084954392925542538,1897345678823412162722442866388613376824396627818042075252131967189380773528377485,34535439789602837731470,19959772940112653781115855713048719,2416720116099134423836301367440,285340734711810198651148433,85080734133484510092530887390011889812,85080734113695610434880810926969329815,259947093583189105867266201,2436561009897618968197820127387,276876482852898333780482204,24015403004543931401038843736168605,309518217906306064357267615,461828554846816746537982113,275668145689535280325761186,29856974740725743986936139279145123,502932032605588156948682916,304684728399065841694840998,24016026984352613386135953000929448,1238086335986491268133580740777,2535573241236033231802486790314,309522350427382521721100459,309522645377118313494845612,1361292982525234388692270779564035243088047,19392043726113140572729973571590320,93547390322096707022329655728941594799471171705014,307098446706524521676904633,307090477604956506113710267,229723062631075845329590460,231611678348552996038503154481377030997543562949314817352410458263663508625599,36602375944750834129089,28272802103349535807179360199241973266139117839000638279923703964997949635,3892234614885201898028365322437,28272909951365735231336848658312948383714152694288990600327172205730240712,4143813095423580361,273244834714925284021344458,3050424501049698372593137064140,24988522910625383073479552463050957,23041728512206245164304391738005710,3451241811214865803662654841125783912359612374603091998577281064671439,3050424501049698372587767830738,18243686561005654557808087485114705637470836951,1065681701128784267321395332142932783121537472054204638,388084079850297963568535775,3773395991840137655824617052384,3423140386208717026,309521759915285021760067812,3763488853161210035830299433190,15543196621294652668816122306934500664356805143912338664981692818030604214269857667305,2416735832577565334785567103210,3451251684643919665163953558331766705075819748732595673288095120136427,3451282952444777241305710708411836086457331330811473353920562011740397,10304662541230549831941871387678961,261155133526676654541412595,222466703393909317098969333,23204334450932379557535878146889975,24340010752750362402902629859858681,74445774203715787254945616538280204538,421299791377735670955334382114577786665182157631751741381955983612,2535609513438380730910772795645,32617663014660034664702,276870726549892051369924864,2535592586410672580881959852289,3763492480676610709049088317698,3723877189608053051911195859204,24339485792427016597706669793253638,20771653705709708188323414859716872,2227012519653604516969650643044061765900553,28272963854800810794402770748959161156991890727479427319233260474296342794,309520579431796873013664012,309521760167585557207357709,2357317124706043034587751717134,295009779797257610433042704,33059303711606328695058,2386991415807583766335438625044,1897361059227111058558031888993363190516516388888795099020217289661135198624848151,24989127097901136677734560738089240,80427462424200768616662332784906344730,577178715886279451109385750502753301633308,270830820106540948193810718,85080896432393560500852723380489984287,3763491271455481086042254514466,696981374102832885625458337764288428251427,37634781048553328580900,170161873994446090742926733858180765992,3050435381382074904257051629865,696941492232277942986023552320022304397611,36749337333015270103340,81345354029,309520579431865051323341102,3451291176552575303999028605513742091460749638588341105658077656291631,421296174786338942073045543350527921980137734901797000075553970480,309522350427382521722149169,3451189148238784635361015104778146463659495767420642836103709393328435,3763492480381156539303864473908,308303093296051953671117109,44214974365898902536844484252674918008472383723831,2535609513438380704522493204792,2387032521352242679496432884026,15543226261354405501546259334249495122799234586805373478671886245157095923739637225790,2416735833167915194939288623423,20528215254729396253992505972136256,28272990836139037092138529348571960613604439935892934371103604440923281729,2535609513438380717724418382146,297423351251352848142473539,70000234375194425419612668075723991671004067872888389273821899263182571664090445453250776724906350922,2535607094700991517154474826059,309521760131583148199024974,1747775317402065271117677949745274446715222,5709682287072412713669700215611147825574091096,85075865751010491825319086883372407129,2476167837747515529981718927706,4120019202840080170391631829339,3050406367162404153156858976604,3050387024349290319090063022429,309522350427382512859650398,2535609513438380717715827431775,2535609512847994848568916416864,3451256622161854361624860364509060354204408198727664391157317054142817,20771713134087214659384079620970853,15543241090886109706253923729535061965266290307857272298740765070566324933364324145517,3050387024349290319090063153519,11151712112846314364934975364545932863846324594,2476177510334501924960393042291,37635789863667294771575,13426268322421921368446390396662831565031512447,1897340249191954157198749011769569717255036034436079187504267481894727937885641089,1043088755346376376434845222750102107091700959214197414379437822996035587424400653653226854869,1043086268305198449332811086022959335296373342741463756953265813558832006701301896794776148446,8544983081808040167837614901992878750352168712743173146116519720113160852134759767482101423577587,4697654127978183676607786815234847271841019254702287565783011726905457656724545229183304353630501179761498623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 647658235014435847075340670473537510812780144122849570888907275651750916682019185725810944857177870976391988838772715504722301559396931671920925662443402973406109494111564142289470471918957959446887186770181067954908065475226833789051056594189356299739451385902892677708551198860752474343046247213221557826224323177982476906332165216660103016994687296727018093499462380342027421185388637567027134044500422561987803506397749478784684393614720419137951532550572822699751250743667995822138905525411179524176505042636688486025355115156666709349933035788895927445094478410920345888961167220707291873378479517817682061314356059370989102853810383161330542302826874377748999359704838034279436826220975170284589428332810587019951373024475978833217889342110206835386917208641575308635171239268845020141912319596820783294518935982237990488460775044130887150932398893237542005682045331078962332303646251459840715543425499517177011527016916369354837141444025706389821758897686880861517380916762279939264282331810051835441110628391004582131742805039074118027773654194023792778872392303857656599018404632045571462508625458278611134811786054689392204787382385441042541166141771889455642417617060992592646989173759326594016145815787877061544591794210523784732441142375303458413993716078663941043399278536300974266578608165030672597793926468380640998738501824384055778333775970776674688333586690294746387746169184476037046381441467420946941984041438270609907116809001639386482980892930303115903851487008108189861744723636843101743979555974902158569413896619624888038857239981294078660049580479009587751327394814313111677768548405562395328413172239352808869699778362409081536391348070467797159623142113442702754241973694778444712056250457484617823463905355667858120123028667473746220217788252179525599300142211026498544083062535532353118637587324040153518297003159233898132383282432387538557283667647432810112104074860842731920296821811528697650815030223134424104200748136256191936701135953252621531972159681194749212377529078620181458614706419390679358341392258799716606193971637821144286145638116778495489656234388550695425907552315052331929832177712870451824011399894603098228212892799831823302782109285709271332913888897560211047378996895480227246262237120383755183363038911962601849219033860706133504346146284743246889322433921563405342681482064691651176908174433141032095429479431203526500486951380668393686696982798767009894398184411022371224660927859020488883378162238379291838811147845992554244250046569783900945884650128487406358629541324470969849633950590185595215204496818567746817496086364542482105817128681999316779020590946244029905748673658181712009947969206183414377058471965894998809627165381950929327797294174394924364198308335213142254561398373425100667492838585966147649909854440310850012594004950505780109563865100806250521843080336593485254106955578590030788538095927082869032893867776656963027932685089825245549997191158539484017132835412676034922109223299280688556802526835586638380940275368896091787023943401274804094042523551393953489156173430430637443607513888728011466439418730076293341392180928608919941363396623411896858868403056535635034059966642600186249002078396420185842846718414564270490814722480948443725538576652249795228937972658696546306275534561082279724202922809951898478063059135502566366224926414363464356964340170116578228910495871489866546115809007914987224036520147838827135363081978741221012773875564966442000039289411162122503004)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309522350427274739782162973,43204940494870398008804077116720978463,421299992196062092769480767891902026883388528721989844663947664041,36306507388855183973035,3451282953449383318997966564914241228238481088569724355816542411070126,25962742118343085810029934066703024,25962742157029449907461019797461681,421299992196062092769480767891902027150783577207631984042158496435,2476167837747515523384649161396,125627218587289243271293650236764363448,3367452007324409046482048129721,2416724952687964710671736806074,23041728506159402168703226862934716,1897362868810328467861632884269295430080290191307710632487695695302435045056092862,309521760131563365848554175,166173459731331928607828339608989145794,2436557382677474330519436204739,1938474340153056681988588876679491552418502,13203380631230153812631440553786947424513825479,10681141232232407127149178219058419678929386244663539112253309300096142713368396435995586120817363,32800549929483823598080369395832911653571163130624873705158453449552829242,421299992196062101538624407240207108103290205712015956984650963824,256314705953921914972576625,170161711646017026962641094294803848051,3451289536070140783694896796170803453280497963639996707703858207136733,1361294975961431271617208356259085382261728,28558890586300848794977315641629665,691496974361542933617600164196860528729058,2535592584787124941598610725860,8544962707468962364168535988515226858933690050597924420251998225069209420541688804027385512467435,2535592584787088910602568506348,231610021551931267366933194899284225381414040099283092207406014238499487521777,231611678281133380102675619200766382493439752183435196602293327070509417798648,15543196618580333771170764165060019858523470996135106107742194895067388153027548322814,24339961183164980600127596876307455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 618965932349281507472484622360505174547486183358240830275229776063649811215058175432677110287357609781753268462433796294170155600111558681149809381049131598470077660791684975128481020778121878417298433256552580247848155140457939091953124976844964253797195435749740364349232542849023612669861375109769116382815933549539220166926382914390438100966628371428480510851250981387210119071287165729712907222544330814286375184759779837137908587331268749041978708740069427080419538898485031032856106191396495317148902809830999227560055631125330428633560230154702138908097066837711821330674782817102140896672535115366134060425744157130844509454367941203061293178218145735706459020712581905327981808962743053322765734826710819521427297359744578574024136840331709405645566011400915094722416492013095905701287076364373267455963333710169003188234890955819994084369272810180477283040497736402501903500159681858492433289096603512798722988283460080056684428771694935095894314166495986865068917944508598870479368685940842066929705124896876374166426660617676285313934367290202582713841466184096529224463938840804472526672459539504576642734425726984835897613295036232803423807226319258213765243626882994338439400626328407541761032315831334171463152535113352533045619855767884537437198726353737957529948107569863508413797948601371275000544616679532468552941253784066068928725339570383224635394794178937224782245816337965150788049467225978653891750423251471310876045868337157453400688863371999068028311670915525723711599336455267472206679913552149043118410997165482404338093588145548121531572884242035651802119842124728114768047440756480998407700911194168248837801566016423864384775486325128356783461830534937598351398744502498800659843602079286437845013295959407120290638937320712223124657437815106378475379844983005892781848167099969514237590557181414614981589159411309460379359144605756757899821437539291047417866911581046507265701719781714332583181671691966555287776182833751037824296317469538707191992673113496355649054237350962886978080420805997727110928156143471441968008072918841176971056777017385651967896909118077473960155537999648106927323365488283509778717295895780313467609599375717788641238411847514794339207895806545403701291756633169613357354912750874006477057906097991673009506628001538534632688523532922177915926297395407462669279764078383904024814314961881294986113933601189430229240903176900857843578849143247944318715955976176276573424575062059924627848384058708554317023237670469739270716992023896042333637749572720701598865240075938258318561183295473781844546745209870294883840891750899307979354255752210924331153887237135342042012172517497527685481899244077315690562928952942714639756289221990840023024597146179897614349724361601204450916564847923083892148823168931566880022752571726019573730425828520589279547513008544008958527680872909640998217651179131719166207807555525151588)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297423794045288006176939014,51428221703620860933774507799304446634985745304399982833343691,579285906007988436431581652728403278976458865303760303301979675861,2476149696628070683185024572631,302264220284781517201022169,2535609513438380704521687899354,10225109599637741990550980380364518357369782053277582630121,28272653807184406039483783398029891670247552695790203160472891196800146666,238184952586128548187151595,2535609513438434760911355878636,2228552017806835285575988616429,2228552017806835285576793922798,25962128096456822802563102191656175,28272977366041141562129223735058254640650472252127636148397946722157763825,25962742176372263129407868882033907,2099763938661282206735015779573,2535573241236087292592080788726,31584627239762734587127,28272963879483981854144996253453962758317639818491552997264891962012081602,8600751901146032489903186796158404,2535607094700991528149591104965,14273424374200738966173787666371540854080708042,766340952314052721970175068632839761933105599727148496,127330231016539010934528443169572717568551018151039442931132047053197106582288932772158933,14273337261909776663259854180323809546617134552,127330170189536981466196467405576049338628003345234176792355944275800252200489552578518491,15543233682906386104856783960004648974077768744619553034781861472310393468167209786855,3429944684493588578373497567570257824669184373609837182482855147975268661923991572681748772064957532351856855728557530623]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2636611406518382936303055276344878949219045915637996333498501057093029796455117684548431014188342644853311050839375889285902277975884726615777601269653287474542663781108022274785905085971591774533465022556940893275968984823193297141590765590501240686630971390405722495037681651383791085360540228306134745762532037925538707402704631792975817911615797571259854851537674729921698218529020878087914746004300062881022245556183827596162002571484825101508770497801202228127972319231701450985560524436237826396073285205594435903660213914271564529889794181017640490713296510011234411839874973583676378709409931094401346462686699806599394878077487535877279690838711658934669920638763364544141465641698440095338642369684129473389708510435071792057816753950297686978992854894820872005094335585747162022697172782572051913093517696244714561251794512132477566566706524827614471674521586954498471952634979182854992868698985216399113550973962737306297868303700135937645625124954589783341341985175998914151370695103341111926864164375669609427239141976974342818364624055844479500735128140921271381176303370996638577342569845798742799650876818036377190889179546270605812808253196818981896211829106631589326216703357791372017091852815569959006796008154449125350879411851695190189828858265978390990955642571001668661008834548917844206844692150181231356652838471550135853400805885150994096072540104721419598013038738683201434304469034609790544518394117537164402743231677257029447274592678622735171802780609582206418591671654796499218801077413413727646378047473896881303116964680082638948389010353806459514348860421291426043511445540640133492917565730740282689700727329247244894855210959290698504742744460188751556745596201806524992277804396103470518511470053140068084243621333552047042449683934798482781318261992752947625120101617119547263573617980914549690243134807310200398286543054353560106073371435811567542958050494456952846736307242195403790865155738433293324130677609088952380411732224729867990910157868447447339375179916009213172991319734113688249819567904047903347947208544716307859072578679590132675459176991694467713119181114416388184107822355071349406910817383093961231762879934730225670805444891088333800091841824602928349265287337141908521290384569499414211448415183347359131326183060229993530223184624949976667952851319160333170043961334228644280019415864664028310122172202191888192239058051116376965313739770970233913340879927437605935679216530017073713548549344395157928178318457861753008930268207762432442671284629047322137653136539737485541730604778009491072514241095862158872663065422965604218288129956021927769149858891106286281173882328466558771903942738937011475820052748522969827007796058245505498923380374950681824838272136764234496846139474930641813865729829482228044021239515984499629107029721730281370479320073167399894526386267360887271212404990858)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2228552017807249618943145877048,2476144861367676229619079421497,272040631477986096472170045,1897367389840521646487882943303542099204410506133185311912118943202291871688597250,51428221703615014927225184187631631895654880172321359103172400,31288416254140858670899,14273783760234443714961346295782053087946743607,212694653870081251430629978591428779832,37488107906035924115259,2476106174708268757174098665276,25680714304861597835070,362686601186334227162308416,302267762492004611255803713,35049241881443712377145271124762434,275657520292902210743574339,256318840042486368486104900,15543241078219141144405890711349891959882012900748954414113255763346347324756099768136,1897345678823412162722442841796847532856628218201227976369221018407359872395812682,3179132788434969867679572074316,36158356792969037356878,295010370201167567222087503,28272491986615712195812022353704772022736696135432267293701674136157200209,257528356446190115056557906,85080896432399606901774991719746805590,357850307612056555664678744,10385831803406085208803622436249433,3723878398533872664338930376539,37783490022612004642654,3050512758685062296699623055200,3367337155682124784364033810274,28272977346295086604477712901402136696615745539591904374869494639071502180,3451289534463104617817116158190257955993803776918563664113824057696102,89890513737817075153905211564992372023338460127103,28272977339711461437148629742506718004294002357058438709341392392841764739,24015373314535170207209913720807321,3723878398533818623342425710490,28272977296920910147249675884814456632451002673939564876316111402682982334,3050387024349290319086305058751,168826884992028897318206788302046928847,760349159236631407319970243245517659787493010526085073,34978125583382422364120,127330170019067504405137014545834436415335925647526776904717208780027036014825231732350975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 541761246964041369606062469653622179343693958825956447374884582169743896119472884244300369798838626040079025228378484178941866371056900631144959729796148753673163886942153816873243238560643040557286522480627210842774744680511508629234004896689638195950909671855919843129168697081933287752305586796862813330975174126687175085325227291097595111003667733146161658571753553959525222411846924275875867335449508329315659647477104796070255893187559829475761462757628231854776651740945870389475488196024886666527621451916106239798318460402219219264953765623500242993786843483844630150389488860838716696164416544959696623458631496828196951577569932534814217286315954694420456399045546235612966728746688026818178673185056063447505861800531352725192138060252960514390179978068857708276585781797746032321525257213352091150417220225928381828130023691425399842664540376791941232953281008344829289957352925829609638828950651287085728200197984020485903593946235948272698626308350840856382069271149592420194979974117193955412185380997585675486647717055979063966576005531057034800207174307949721368174978525434200087558220356392621262634851191902868761541615612713412454541904838410930964309299097612255179696516887914439915638998426003421811234943315790433485362880078539969220241484374405413503052509177407733129133375740271733463745550265866210107660188478009377234734896804898951127123858342892935503092960076531823582868135857672738168751831279511520846738826814627817593742933782703301496260317301133625330861429869375819297611557867639330488803268532617506638214623321821471432071513026113381308568625110789499943251322437513413909451391229056357625099207748611672122638321205110653204264220456403444692895604026196713177471469808560239087197948642215788347970978001436667806961215669640104205194011808302877466964087284695845167574232608214662397232663460647489846098626030075478701823555052446026626884479157277007774961612282961943106781951695993350553136582069322486026556534777025264596764051106642563529954598237848411844488560126664817832710845204610182899115883515732922874053869021670762011785094008347802390678439952215620431118044778072830937196303232328400957989181090441048249887064788411817967662943247624230462997538339855396370103821787283234986762129754682009391027210023488467600385921534901141542606788070205968106101355268906961735381951199346656103965234429058848661718568518966185616176001627099747146911421796125136537902303414268053481080521361565513643109679712542134942788755275178800255963813304596420420001892294497755850951595828006040184100568359988910924759764136811219713163694448054711986883278307334776517981020886394947644354975385719961359488347304463303000252943163489321769306887390142178900576586015673834765222941659938493723124827977947205867848810731351775407905306394964714018937876595337355393870599701125052418065271899187700393433858599969336945741291497983222721485842517794496004)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309522350535486509255925870,3451291173940540789459188950766675189772430733267514707520608206233722,307088411101201899805122695,1897358344025342620608676897244772863734416665352620316132954382674122908843810952,162184964348604985494857252019271508105,3723878398533602450560311927006,25962752079892577376412470936084742,3451291173940540789459188995466166908506907293816403139757680463094069,307104349142302925967630646,3451291173940540789459188950717668545706062598204496918813334483935660,3451291182176564153911134332215867741337899629574024229753684105273842,3451269785997372100987989275433358797942850231077989080466456392409588,70000501393946264771759020667481040889680903092494972502797323678350144031935742623884896526431855103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2704763394571369646269344415772524211527743125406013437721119345815192193977357073996997866012487349910473636470705318349994931939410643096789250854795981505410730125956251370817116766335248295027148767281457524277674432001277218832024111164255841718224023459254948714459690395969218187889814884787100838352155766233888295843764948574263155966310659820244742090037404257277417671028082010550960616292119372244326279095214191309255465506332608214385106266187452246012706615338086509020372954671013227972180664715608089957475604313429283269101111376946340417204865679792307030090858275976151892041798451929915170157497370047927313882416131735008590150004800318330289900136046847716435684548835727541262515628096926844771997227975872919172422188991244881756800898194636520008262217300599438525201610237739242390960912631035679278808033430785443310743613066559758875240254809196544018548498373614281469993291891071723795137364037695288631535435663386679974521486152196210717563395254366785022349208624760761038073808493764844324206682321648698391395406409116459636513700948077088724592925221101090088983616725834079760073413437799649920961115372222852788613161492791669743380908426253084871887893119272923934741979286121454899716110244981349657313449127849817760356541039112613059443220620890611609173980699201271705561212129787069328657694303033754004990771094763822203814876021104819178690227143823430349938204404600305684986820794208392731161653235716516174623538410348793015313611034022788694703148678883178087295362015502491168442956335766007585719999594884363202333460047752368071887212855780298458870337829559596344819936182060328597791261628166654518048275024090592267840597367784784985938055175874604080896448561899259442668550576992387395055722498117769796030227416184547070714407687803278017546192140236466758027542243395776663639451720329024303053628768325424131657413618793019836015031248232177706260499982763199930311624092998374381354035773863970776014367700007951624452959593920027741645735890070257978358928868715412322169716757193013527645220532147480369937097770932758887483432995060435079802983725176233550570067061503079862584913657799667472071511801606119356110405108805084434892648155658563198969564398354502575329377490651739775287972428007717994095908565044051377231291240634264081413972984382035160687891162817511715852451878172702137583353062445483071994288946866834835272431468717059396916061108187369826593268181886890464573255934879933343847190936531846011372042516571347854931194457783158162074357618901627249283166879999358311914525634815537662026962729687671931109639163642807415420311147631060175720234275234600069618974373476943741346183261024726726194953427611980126194057318052563058942233375137682261167674490988702524316892396682351982127870375750462782903710231930840926371229923444707660907275083117373718265)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24989800519152310033249207044710978,421300192131413670588279901210652898645759591112967777846899417702,2525695103493445145635467240039,33832128924828120125821589575049832,277153205770623905612335743204943077994,3169263123504034417097611059820,33832327020619486815331351280919151,2535602259293131190783443772016,308312833285020260097532529,256314707251099346485912178,30830530399283172329856187434967668,33060384707474399076982,24988770503469386293974805406065272,470294576908542163070755450,19797899940475415060339222150619775,243021246520722781740606083,308312391481989175639515780,17039674998013049738214102396634022754804245125,24339961177119318538453712347701894,279812878904870586479869875017007014543,3723878398533818590357076353686,25962752021863400093072132722696855,3723878398533872664346716021432,11240882405261751075146307441185417430513394391,273244834714931881091113688,20284826335851861729320266833142489,37634654943364911506138,1633553424954927371564205739463043518440157,27585225980556892053241351174398686,3882326258719940343936451814112,32616690140372225663714,37192960029470452228836,35422018535405181608678,32174977212080062178023,1897366486981738947886346090286565102549341863239718664410912605728817002373358321,3050406367162404153155515982578,469077386569258153084986099,421297380676394219663215911331501602632804462127827519405686694644,28272990824623317479587112209594710634228833715817593046818838352923370235,1897345678823789633241374023337940411175856418660324136504840127067394628851245823,309522350157142350796530432,11062509097488693951017125307846814380531065602,69124724113781719544478051191858275076,33945143977044304175877,3451292827079255306379670760514288983812622940852158991001548795847465,15543241081837864775480084305146882198121993907671975730929557089135528269076853859175,20771713103855361729286629803926382,127330230979477397434070061872085446095305017746780447958706712754391198742322279464477590,290175255597014609049985943,549954795844384059348931729188500370236312,49218362954070406783105636123528320796090657093890786888197025,231612340902715730773556291115655359460292890435719452226813830346898446132218,1393966070950869225589088713885982123926527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 24923334100880763548791599207789756085607910782047944543995300116060213370459794686648543901824864389831678186969661330131384729267007271979706749229853394903418223705251481109367728689238294006195694859928841840301572101122157260682592927249394101756699539396965877417572007327561453866794886448530666148409554202364205594271539769836553878697816511075147032913320543671891526365327641845323667144035439438437882019477019726551560570224468721864128326841018450153806934347648996836666366563418944868084706496102436098369987873758440133148643654167960741242549958096515308453915757360171284213299886543385486075738484871587311757685115140268253348245713416297079890157151893067273631381235776484357975260612009629292936625999905118693656261840954911728938222682480713505713324948142863220474249773409218843909200408863740943297870069412477818826405857065353746537351223160461902686623688282385093887168504896482426063770957491948285456436860758562707684255047319045477552703812935108544695373327786503218871892068483423307078265078107657203656324315867772327631943081306278284979715688299468331146001660910534215316928788571521845743750955607598822032719679120481579601799738180325662369800844426395918798855427772815742332836517717082277189353407620744547528960875364251329143133852095462575397646289194319416443205564783516313435461546208249439606711662848001822600966308977733551490321948893748204450647248723423277261012097648598640083455300105391969338503065901279914089821110860929816933874120093075158415633458446925466309224596057810539593169344600775381723754588957180983630427172074025224003073217439722867861258420945442382074281956705646369686021132247656876053183420528982193803078354425239670899042854817157246713950872684921513685109895676928565859160849775547173394757550309449925541590309455881959512011690304657753352027659641344891373566314887330574524768989951726652688429256660653017844471092160132114457148307596384461585895979227412797957362894252675856189392122463615990806528932752113230443260338690926916547659653044403768409764699783265897001961779119706682302665602683809631363577413939421408812632431435302608389780918608186297572414589644577056183792412562396504260295728702004304211836364314733665701559517621258105889269113567646401313934199173091873959664855272110096935249843860726454902150946587910864194049422088380571024551259432047565276659717312296502702373409338088146001041215232146724882185666418515169513163058601896362884779199424474808317092711381128645598780887591299792904528941362602180262826682165657123360577970684945457948471715003900547970615034100262352184163790315737963158623119537652216419088147802312326257529900673609737076322664654116063553467013290164461863114807856439324004080657646776922140705193768350647657840475917307065739622822565015514849076126459533606411504284289396596228569285110475398047749634012165979180224638655743258125724466608266497676878279955217689504122145489900)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428270716521866934062106896563798911633371039724382863664198,51428270716521866934062106229759033386932568539895171373769871,421300392532781578341934348311171860168213307943903379879382394225,163513705180270131314024230651876189579,4017553956854801806,8544987154387719533696589680683770597539889323312170659593160786162734110563144065203921180599709,38483200968867065415807457741591834965876041541086147836593242833616039226742854648789300548812547306915279840767]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 505619870572685086009162276762636198586571034368473534759565088238433506892128164819130439908728607453534505978884182360158752559262889190024314777845570244026992707469210137910201010153789778494605624880384267230961724523371900911625160752803196849681344534134218957870656942719068039153916697417028715610849915909500514356818416517053033441071706019823445254562165639309753786220978546779157852622331491029747629381398746215515818197833872469748659418541850020429104050121304750061509209280981243162715290330721622787334278009252391726512935683902459873282324519580205430748263610726305273372010741491925116295278677544931682803969261482855929915874844740600976483447480171062334295688575688589267569163980600378743552394372179630410284566956631105144544222305328275330772914613121064614335209678712654039678922364361284991341967631086716289800885388347606670214002161723471413320290403183139944001290014179427023164908605912094611706701543216255677422844888370987326594986159174768268727205659983572584806125400734970944215045957801902306807860114584302933380079705636373395712670089438404604401623974962312078974950872248502711873986148099683800728923770335949334088473466781126753922253196977115633397808983680717225011245316349466277944378701352573565867301204821849532935362645497905492360275108345207018646576181205845632653750159203898866799607640281645881658179965246658987890773408593341904289129205795918207463884463352000143336244827941805762331656795705140998265494643172152830591429433520212255559198983557358799346971775789377735837957530441836148059761464782520779272168333110373947102293504472718622004689956256396344019889745936114045221562741326750759843655948812007501987100912864178759525354378625000226307700538336051255506889145801850807635388514928174043220603738767478601102767872211865896697342358604088272419142797383986552239884424817258314310685055966216047195059905508188742763643701311229241793863569581319547567412111843623430596438610026619947699373083920571831975471665576259965203039533343417541194388207918045573811485417029577992379675912581677355726065128154197189876704295363018977897910397163280668396059288792032973492544840404333861477538849433590429747708960380110007810849677468552608528016988712864104961276025271318769549633844358149067867680755532677707581260805657876209388756808486520579034074844814739420356861134366045000260978059972028440957351005178026659644059863834414792950265278663913059076624240784718362368466573778741617325818936002704347221609432668518785228619387639263831461198330667919493344782689533587881319260697856653332546110765038778166913127094204134816279258052426431273166808243637763449462315362836308040311146519167160056094821427098285186629472857863769134645199457955652410202838989817503003278208602851771084)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277865060162269746390655611462572213225002502003301983772,37488323869908681139741,3451291178561125229747943646295634274313308001448757747106116514260511,307089591747032948176332321,307098446184188333862725154,51428172529053658800042360942227970903037131052187761129727523,4594082886394816036,3927605124642088485,421295974385000965142083611505498130453878568508502621121516840487,35421856179289668888104,37783417958408547640873,3451292825472170253296601645475736546018460913416165089551328016770603,421297581445680785265869306406377549059602139870854028874279200302,3451189148238784635361015104729142479752891166392234633115884070020655,28272869506508619188043886951516953165110323363293512668853971420682561072,442483380261466868974724657,276876482798848542256014898,295004614078322860752021043,3451279660431228175666628072338878176788087947980907018824179583460916,276871021877967608932836917,151133585935835589569193526,372357417537512892522473015,2535609513881102575493447624248,309522645611327484350408250,309522645521233511772431931,459410555597559907776636476,308312390563164690628421181,264782796915679820830975550,454574999820965605759788607,1267801733813949090692437681728,1238086335987392014447333910081,1238086335987229865071686886979,1257893376615922043660958737992,421299188604440320005071888242188094397457581416635962871052674633,2535609513437822187798076270154,2971186667866548685143282329163,3050430545678742395942117090892,2812711000024906160495431034445,1049896472307865294177635116622,28272249347095908756361240327339843825352651845668570458855013694233814609,4129922732009214690340228736594,3783298311641415384663353435731,2268167311384726566704895469140,2812711000024906160493820421717,3050387024349236258299932616278,10304702129925102784113584255575639,9817805478959668766838805465540184,10304553583165017636569135665096281,10385792154261403704605976006796890,33831970449157917228006705197622875,10304702164991478743359784409114204,10385792185696870026159227760059997,33832327020622881016240913838646878,10142403264408420234480365308225119,10385792185693475230774514389132897,10385831803403870788840456084301410,20608176124192823071773857920722531,10385831800987052239343518724793956,5274040587752291319977939710027365,20284846158609854566378692655392358,9087618921352024811390322480588391,28272802026002384428172661853462675976331537677425283383454779028643161706,34156845569442210263649387090323051,10304702164991035931339861804754540,10385792185695836269885367168312942,19960169089388443691848181800871535,249923746626636680276808676727407650417,85080409535713576568276696927619393138,84416120135610186781315010644698670707,169496691514600756586147933799960258164,236630168396478300087043061359214995061,70456386216586847059251190246918006390,61151628056164430698994070552520238713,213351479175056795790732156204454553210,1248182324174529051580930222212465619796093981994133115,3138931042638668686165800436755354380098185255366554756732,305890702577699229794444925,658865096222756300276205136945853451871871,279812960034517467256709745548062238341,1198451699891823006217954698888,15543233627717592092319743434744513621087306045969067838082185357353698923951011145415,421300191665526045968060626351893954600479234136204688997974189823,691534197289090749127813928426111381808898,276871612173769171545466627,2416744297419774144188359550724,5709671416650406791040807536877792238129653510,231609469533551510039856640966037310306021866091463178080893746784671764489993,696954784917923604346033700616312324007692,691534197289090745501036469582223857690381,1677068371670753600593998911891938563761940,2387032521352242677289356568341,20771693320998858068386715007985430,1897366486981738923203777730468474470492413067261828567368303240496899390215989029,101210040102,2505892904176598281485359753000,2535607094701207700931704891178,1897341152050777299006474278206776762800110270272988086143334923948217022679000885,4291466474824718023864558912680818246503791186560116598587,696978714916070380360382073191302124807997,3451291179766843759270706490341121158736242487528821518109030189279038,127330170122817216251344384096503954936274229628104898495004487789149956919324303617337182,28272141502372123732916350777242836870299877951140745241270391126262458220,754359559214765170649999667046620981112062627963217777,8544885286672555652039498881209029578040461773449070876252769954139587008003686819630581715576701,1225142812910331875394761729812626493974400,573443559905566220062284315249782999043554586574422180286021860435399336028660279864772672008579372033974,21156353388897659981021628267260199495980810942404456059628802872131203629853495334418311215568315853141314733029404015601634,70000467933569443375496294830937456378859514501628501820337072627798378856759670293468771387970430962,2804122448823857758551114394571528963166754252840467278806132814260214,8544864918302145864879837212110824973124365553848313453655798269765327107349225347492237426829311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 19624650297521012153198417416461442013984016982407553251817212958419411770619064854339696797274438149540322225275387272089174098325521538232564939336219451905169041182181169579157859230590597705088746443459228423992870649911035697718318266880061503800189558066943818743160639360882340991695274506448219582688840250850366272561612075665513792294817366071646375054409751604175885523197182192105493218335176334037381784700635616823626245593697196797710963670709637239700619899633227018890175312011886172406296037744216632235424706036693027945910570383628213789252470745552971431167491338942732187910151756447958974745725756212304681642607830463832690964858193625273807444025020482612731933940085713885042000174408133450401698113028317773461323552874233224380255497147368825647167520876531702647869586703271034098722966674602549373248551553208205238231046158237369654435498535725104420082193087267213413624860978856905370314774169492906442904435322843342125608716132358200445076616633793948705149919479583141113582247819064638171843062776076166118755706960812690852873943176296835768582682580732381583131470276647115220321367100155324067459327267304688027290882235902139908320944673221147723891140537271373175325993233518085479206691471281031562581737080851994719800597862673795385461401987691110933539678482095774470938626561926358410768082677704240750170877262531267542461224409827582472414161337610029474581393416989509692551929043747749301093104508900261441968109263579581898504384474666694962726597261746040259702017554010397849129329106025162308325851568993794389674738731626723419980285748502228105426460286572496903272469000648841424580347769056573090567079721267789570572525178706203402690406815506152877359172956619456423524994137896045821986239960337933212851057270718575785700488907971777998387857634178465727450561723030484876507101813442371784721093676056839549745860241057555827151565854361899148198866619831377475643115028363829472897485781708711673327138642636245337871368548649643536758772567597768210731863082719729057747182582558863993192493226141913999457014447516462012195262800836188052611359950942905148980115848095537633805244553311655171066041486118484324016511295421206464541826425782766948301702971202121951017221379014968148170681731016714451850256618700750001043395905982788183072480148901200030020819267748575248755391721159688457361736941277201497116319545387600831836925720184541284815291912922039257537164056163692463159751138754440160856864755655809242928767621293288288811661307061632888087697127829745365924497394439611900317604896263721304363902085492193717084499505575099426915093354038122645676255233538648046352543406873957364520206389490204200118393845378859823961015988864181792884941900683098507691101347057739889572548914781598585104491189446006650740223833231126054198893156467793431094611157193048821351111329753814584596599145974228525367022645135953125787652734039636881949471889793096301861047858055410812725900850403327879230334053590026100734525371825400123655968395961564446615229076007337956923460583172591576025452529699686988622649410399773758395116446211753858167563037217495438769475473841445381911022918413230118356148265222375412566468290802201578397820817927091807376)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [308312981777799533271427304,2525699945690716108436011985129,2535609513881102575485661980906,691534862065506381993547226121776928303341,37488107697126567356655,37488324114002409990388,461847149182795861154801910,696982703574088819461061451322748981094647,84415795537755828520043403888373803258,2416730997464690779602815691003,3451250039541023319183036451065161869617891904047218606935365890517244,28272303266989042141333462973245510270737691451027055562799587708420139261,2139382856949714265776266062079,231610794749756267728383424327144611108947411185954444526242130638460544788736,3451243450491827053595130424593720316883035859261375959198112561244417,139587679539010991618061380283449617961382667725058,430393531643407235837733124,19797890041790804217986280237181191,1267796893830737750308275661064,2476177510334213606610425719050,379621450422038109479053581,1897358344135608800834630598261208146267485419867184372426743969557742502240233746,2525695107773648283055474551060,2525695110135119790055116450069,308311653576219420471175447,37340209683300512246041,2535609513438380704520614160666,1897368295681047502979234705975328608384034763301299348702707436078112733553142043,285340734711847580704876828,1897354724970117651118479696146103770642717231236387115038784139441220358310373663,3050356800170584100455439968544,309522645611292308568746273,3763492480381246611295070234914,276871169560024181851695395,3733781917667456036819493726500,28272438079887017028446432507539433141616527999764252146829905133365537063,631635859755516942799583328910709858904360,37634727007558166063401,25962752096817538851017276697389354,37488107697126568405292,275666374730057602871634221,32322569069099636369710,37487819466750415644976,3179155757435102593695609923890,28272141502372123732913355794967935021115999454398855722156752529955662132,37486918810581583505719,275666374063410497268656440,35420883269812655270202,163512407106055497606972960848680134971,308312981777786339131894076,291385954105731089848117567,2535609513438380717723344644416,28272909951363928235272526737726952719786267289791546549185678671721965890,5709682301697571530745411503067556399972755780,696982702843971547809843369277776825297223,85080734143406172115689785660422924618,85080896432393562271902303833058978125,252572792570510914065176166085881145678,231611678348533247774790416634687425543230037153626280802718525566652504779088,225993748123297664182642430146966759761,1053714924651991962367140609291533174364189976364362068,2535609513438434796092506745174,3050356800613450073411470666078,3050424501049698372592063326560,2436547711122496689609221286241,273244834859060263306504554,696982703574088823093889658419789171927413,1339504275514120314093336072836346551314812,309522645521213707139393917,309522350535468914121025919,3763488853161210035821708487040,279812878904908069673603906664735582602,766317930942236244042669322147335939077000998280341991,51428270743460265113345309484894117748259899658022531495799272,28272909933260364286673799110019543777590118164765198684287625373705742828,28558900518836120726630940724341230,1747775317402283200554601264791981019769333,253902021709162212166838774,19797969280835569518415182232168951,275668145617477685215930872,85080409377227021309897257387905952254,691534197289090745501036469582223857592831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 9854777378683288467864516467341109303682528623986085606258878255029280473330858094125311936264499722724547044267121242044880010368964370176361077684667061783805570056563147191260846024118467285775146026747706241751594714442981422772277684037096284793398435191615086361236949309460895616559253359601887196303455688714247464737806116465544938617445234038150584701474906407852078063252928055130923008455321144307586364607235870939791671580992153936024487044501728435182359456231024228054574836859322668256517828358242600664214172895481857203404074373556572899400755181319228218167056656827122784127964596870589952022529504717081107945361888570417208321318909567641487605070279536278280392617485813288652565002211682279634951082315500502273202582414388641047297986113663606630448204564884262991771547208374175590810293615025456024283056601539399413634113373028712299068582542293052452758885427012254460839004376177058238546843376521310349744388939768578543350435034577365812501819063320792239219947094716334599238318998482979888106831933812414853238175352646623196696933903051040269216779795509269887952932650980372217245170862573699381807511382020407279899497919319937025852515077147475167794167637726353154038935087892446281524896932994237780342249483878378735542276734494739623772552359613713649712477223464984622695515706887435244656842248368792362687259108428880230979012203463718190289075105699440498286217292077538033780447184106258870026196684848079550410411577014522093418684088385522829170200227216882813558193022083554244205968380698178298872548065363335123418727560781384674353097713890974950770581951064348268963979102155488289516727778740292121949319501969540613588812680163021145556612476892529210280459986745656567370069008078559889217988733895904846323159173886524605752570801048349356388790331079618590559225437339869113821978801283974837830809692411274925213131176631088306357889496738351828660882794044691119629195066385246292510200055819333277105818300015271691192195765733190700266762796716381022295972843904751978756958357544577475050357493584723416625856041175104657403439728827164673136016197291888323568296943093385265423114423498573495125143742163687595675375431888569050932435633422034634621144144114081539847871645307273379732998664322665647148112035469872320249944000693676714384862591807447744728516582522563347697238400554543373441042059021977566182253911676134450683579003467385837308530585781041669535069126541064378082140777463974329200622830242688287885282424351464259355872302023506476307327607936804879065049985268684967770555297877121787871681256919904202313132059961913467364958002397453650573756489695713317299898261614509449896911940518549917088470864225197001401628913603797881741361117671699603889264107365134643051272382454770205485061785141619697888222867784093638682899666618520843521460092369272875805851567558586003343957805837821137063133411387260082087486711012307035982281734880773829712874570937358440848491996651492133981520126156292987065651898980152237010745425964709160261394811748737564684517092921781615276818370532762985103352194535437644878408613123828326772442666001624891912219566041)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [284129004662733820374690314,25962128096456822802569696576973323,3723878398533872686337485449744,2535609513881102575481635449361,309522645737417289002297874,9024387428850178427128082408408835087739501991895963281947,1812555803146926324958976584221,295010370147117773816506912,191031531319292801675962913,270822702007711306288638498,461844935573579579212278307,1897329391916700650815229750585462720118586825607974880860980043898555192863500838,28272977366040538764188231606104884089115019108225100080955393786103376424,84415795567535306647334745246839351853,1339503611224640976504080513083081382505007,28272963864675645943629798365948960958357809943065541417696438845688425008,1897311299071446528979638101743815220455762297850130349285925643024361331573795378,5298050807832922836917126914463954585302737108497272478600987567860275,5244130914498621557327792884289915323955462819652191333638780347361844,5405890594501525396095794974812033107997285686187434768525402008857141,5459810487835826675685129004986072369344559975032515913487609229355574,5500250407836552635377129527616629067531052762269518774838015285963319,5338490727833648796609127437094511283489229895734275339951393624468024,5459810487835826675685129004986099621520597045635707916116359870589497,5298050807832922836917126914463981837478774179100464481229738209094202,5513730381170127955274463035160111630691834263877597058449816449854011,5351970701167224116506460944637993846650011397342353623563194788358716,5338490727833648796609127437094513278223768440330381230051311766907453,3031252380862857525874755804129555847589294918727056755833870201245992239514200638,5298050807832922836917126914485769879469905397487440026653193803835967,1897311299071446528979638101755789303370436163530456079182031805779278020063930944,207399332357043023068759798672553726649246146980212775620498099565968980399787612878023235,1897311299071446528979638101755793688410620494824501217497095970169106427975772743,1897311299071446528979638199880408192289417764639327147501396789124581021769214536,295009779797226828402895434,28558900526089675608294316799994444,84415795379334564111387180996718668365,15542774161993289965401196535154820957908502359282474846443072910169900871712608823887,2436487257009934314915255265872,56377825827973983316561,231610021201420692692421670419050235345108395837563055535204217286325885741650,1198462580961709028253224446548,3525799527258447132141183707733,26043881727983313431868128942271066,32911838045551578393181,28558900526089675608296524681816671,231605383187432437619584729216774452745878100087154801772893398439455954774624,10385792145795971596338167433439852,297423351251339651318590062,33059159596418252843633,297429254335577019732666994,2466273990020326920764349262451,643803781651498107510304057972,31732093114755835898485,2416724952245188803124070230646,4040782583748739252703300102777,10385792160306032874743317551557243,309522645683327902709426812,653316735982327162659480095781005108233643969402142776314671868542,162184315222353895374032518914072783488,28272963881131093570174853393806201060686897663071797240309020031317879426,309522645737393088470428302,2535607091896906265157354629775,31879288760580645825169,28272586346429047223051308438271756840558127744316397412914262812610013842,22433835009961551112853,309522350427382523064330903,309522645611279106643569304,31436620943808122170011,421287737822117265059297499866869091043306890264094463138366139040,3451251684643919728021312192112014398795314437231666306866943867398825,31436566948994058136239,308312833789489389597862580,37635645818847963884213,12332715314162286802272137536875192,3763492480381408787072150284985,28272653800602990436533375490269623936360029390838599623949151843224824506,696967412583883564673603673563082477546171,25962752060549764262578406019738300,10705599130449636217201461449741784707973196478,7449145875023738987270514513097341836148746948,1897311299181901437062396923657468736463139898505889433705559073666103349793958601,304671740017608549830273738,1897351107019751806726821248829203215544634160631901896264647390065136067935120077,30830530399284500387288126004832977,696981371100481597020858298937996871641815,307089591692989752648968920,3367452019278331567207791340249,252571818856393613757007678943158774491,2307781390870665064049204210396,696981372966463282975253967034955984939741,10304672454430092307594128318245598,3451268133060186871685762749131458675193410146665971554817335003884255,31436548934595548850913,30992789678531565876379096182631159,256314706512447442462747386,2069085621009909248112654954242737271909118,4107749086650346240,3451189148238784635362111498620531541654288520832088651822619127884545,252573928226992393678359785033706679042,1257898209219372878658545167114,10304702164983951516895837552585485,231610794790196185519324373876494962651944967772956995512327134166877136136974,249913362488490010363574226686024395535,3783299521305122723869572934417,1897355630921287169874855401329513197749394186122546236583039264026976831312669459,231605383187432437619584729217870445131284820041316112347518313125887137164062,696982703574217560394166525173456816286501,257528799204034895367744300,257528356446190115055905581,257528208872217734170651438,302259054529800367040473908,297423793973223808626895670,10304702164988673883398495185709880,297422760919513692418059066,1350403942564537838235371818403174439136065,1043057917419921665200673617204825272454198480029731806549079503850439405896447701118805257026,15542774161993289965401196736169237978073931764101691039825250240452570460687210294094,162183666145628870042725544627421129552,20446778552776890976761374972980050,37783526016212301491042,51428123453277756101735957907918799674906749719706924416412515,139589017583722903455449925625923516366415752801124,307100217017585012958997349,20609027887392046307192482953079662,37340155633507915410288,309522645737428272843041649,33208012896797813877618,34831578539479455083379,151133585719689195734477684,309522645052762382226631541,372356974671531139325012854,308310325320560923475389303,305891440447448977056443256,372358007833314454061362041,3451282953047354520907290861538934658177034565549082134591815891725178,3451225351548708133355277405705497209669986312371922173366745879718779,454574852247034997724982140,308303093242002159461673853,295004613916182279050865534,1257880076069948437562737535871,1257898213499882300444222696320,1267801733813949064304158616449,2535607094258377719380438395778,231611125993116308695633617951807635042417653792370986801560543768257571498883,3169280050826692272139925957508,1881891329073755308344841186181,3179184781248035068031240809350,9817805478960702433045069677341575,10385851615280202633383372511423368,370025925398298037826508276871283672719759834322648689158666827751517554158473,10304702158946406058651975116925834,10142413171556249846133802480872331,32209664899880449968965264942967696,35049241881443711800614141754649489,85080409446521439331226377345578445714,85080409535653122159773757137777601427,85080896432375420562882314982115388308,71786750255154611560057517348058442645,84415389889574636852173257515528235926,680645826567266807663659079811692598668183,22828642208920745747580304456017588584893235846158293506126998183737875136120336100248,128627310138182612593645093906624390137673543363481,153551436710386915750325180,421299188530832643557857164014165767020315219550839920731379116989,3451243452299705919160228612254708477236700860590068699463782895627199,1257893376614931234149139491777,11240882388646075995181934823196607724934441923,231610021551924682938247803829322483661160254534941826083774253397880127531973,10385435594884369820824174739762119,9817854989305323991041999526210505,10385792168765562006875540051241931,231605383187432437619584747184111634077351898998139505598195737567129034992589,3451189148238784635358821290954158976285384951076387777722813851577295,34015257186132137129113835710592179150116283037509264069200112098595777489,231605383187432437619584747182649775606319747944726604831819459020437162503124,307089591692840209402735573,270825063713431874027039702,298637885547795384210631640,15543137288699236190338719193915364765198422077385481504012869926651792986916692863962,301058835699517911549029341,2476177510334555939558418131934,270821816563995774673005535,28558900523671824005096063351303136,309522645665335493895433185,290164629966060217620409314,5709671415985387303434368606771769558005459942,696978714916565619242009948898823781755881,8194737283656926349393194939886570,696982702600533162113296851814684260576236,85080409486188720408187519901994626033,20771683332843994855908165164248051,231612340970099135967568057089244745921742546656892159977436488026600338533364,80427868191265308566957683848541907959,1897365581582763064998491778222874134435071905907330261409195111651026543469046776,1285060426521840917223159052494453521689598,1897349296553367002629925092662446387655362728946067124634463311640048948801874943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 25052204223733845807144393969125720769676391825183386986410264025567163768139292850033906025860237764938100267925545003402635523020970415138321746417519783871543117933458219036959339602629085438865789810281321820886686393173043144660875026377866742304284920887644326941633323275862060099632597509174483609805834693416201715190879717768246607464244023138019482441236261209906943561178806076996103880626049368374635744033953757329088796245875264979741139953597239519685204589029877378036149110800219262586969809466232480072268351584534075509227123131187559441969191097657730140127326723219355561656862288978668260699315114123719225621982080668011894494878234903972303263602741940964241738459036225860708989706562682920134301897594801598730775565364012557777826620132472212734837035266151038594859412132303974840766034407832842810261926213782985404854596088917940992797667772020605207617138947511472566480361313201953348314435640860350023671323485284151202351651317209453310066546569394440578158391126153255154993438950936552018026476128350882382199603953163915287349728419446278497746759418573426386547651175345448209726842755840857509920826031765539802170467629153368397580071125665436334359388246454694358429302672328688742896646123846953066803199551019802680988681586105565571039926260688528822656370811360852599325469303042671247492074494285177140142282690171936584757044533619483108555498659703408008681564452980223624922392056410379078982416426863152607523634688234043446404818794913552797076993111564831990271002879644806099925831535089099462323840763347057331694390790796320071683791653028860274439295756964714937570703851187576655898884230428883304177741370136119926963720689257535782914701634122405698045813797414471363801919916218432221383742557149182130979688518667274180242893432014438688816833330250941348505793970259570713221532087467137062029686583189824109871847462996630046855112135566526858069254458792521864702304699572702187106560708505576025884329196821475561756482687816246522220639398570223543669751906044918332459866758409120443072592137564863293968995263592714666972914117373373167093291473303235769607484206950412035750036614064978916034756954691352315798908058494257885159901719121290176882979921410610910099279270243754785924691196579396146868923916766773791811532655748642579671451771283672718723640079920224237575140900301748056188668777135817097929489597973347943489311944338972892198889039063050351524760093874232132565221720487668432723220588825770556538094905073548470657952546849064639106959236677218654575042140904222070066527701253067845934796020606171111716314325723308999963136896466136605716673819379086710409376259425718237554952722779672300933711206636169077490707396754771051165069062926541006804375490720646204967203204936295950319121073799113157805736490162696532621094840425948564065482719244893822387409398972284382461693007631622923996817068599451557601237496598465510103432974354125867988431591441650596007358468812433492711140348864904396661884592805948790650415213862353488630913126697166921583638870363036220883182063732771234055305859829686320493161334013626428938457101129469024173698071764558223209062843139136414744579516917074116874828843412375546324037758200981553390280067784995844940440841944438377985844901657580847627998983182628796746424850793203604039416309450851459533733275154334859999343172602501079853429388891207112351903912690622006315039906055045466304591301335712273303774301996012029968219628104575485461545980185592976351882581764175335099084165271040113240531466320985833822677878543765541826616826494257801611685706260109390595187837080299404324156834164011108716045797057853798671561532125518936093628002882057311149486926548229194733417422179000817275100823128429581856731350953861343317399578174523162779398)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1043079802374535348342214101905805064600285259779379559416905878842444346329483543196824677378,3723878398533872721526152506372,276868955662447781113244678,421296777559745039771378423722448633911428048707726929341700811783,24339961177119318484397318384167944,308310325320560923475487753,307100955878227854523051019,2535573241235889101223127460877,167502200929530090801243688399400021006,276875449258699078823488527,15543159565111557028039838619288904577804861358291535453590725686973687366307871108112,259947093583189105867467793,309521760131525973862296595,30911660040108546434440618560203796,127330048846858060100934177618780444216926495660918356556036549094732696076207164891245592,302259054439493047862275097,15543218849757393333536300818996048327014432137111859044635226653619337824704316484656,304677644146900954252749873,151546921076557315087465407751392013363,307098446130153936842042420,252573928226992393530623672071119350838,70000167572614732855522874548731236218780361103092818985602828043509053351753608621897146215751920698,275656339322847180016233532,37488107697127641099325,273244834823031467629718590,1852179558909848570153367350337,1852180768130816098759598713924,256317952580916272591187014,166168672528053819742415013560416152647,290164630128293160446372937,257528356446190116398083146,183777976041308259002788939,290164629966060217620016204,307089591692989750501354573,2416730996874286876269943761998,295005499576081594338946127,3783299521305122776650426035284,309522645683363088960826454,1897367389730012782310689902421562065582680788933857211679826266772082059314637914,127330170115426424526363177672928234476601660315492699923687992397433421138469184307375195,304676020473101509591968861,28272653800597968142069024836847379974260736928747518305921451671931497569,3451189148238784635361015104729144473432516560511756581996408066288738,37634672962157171813476,2387028896198043255503705386086,222469359995293901565766759,15543137326698264290751520827783462245374268268311699578778790686335626146194782071914,309522645340992756230630508,20447154954256502023191889649478766,28272977265655720907328333302242974622223996761125960114510391042361961583,307093872112330767941446769,5709671416650001251754816520731342321277643890,28272990834496746754295590285213018902019735191333039255720704250984967284,304670559425987830271618165,15542774161993289965406138874148882418727048194417638211248929516527907568729677802615,3783299521304528244314002271352,289508496070556144279834790850637373738865511040715581140301868125481528634490,2971342619297278972306819427451,28272977366041945227310782461029799491565062338379033695942572355655478397,4558181610442861695,290168910637725959495101569,200059199197423565285722829818145582215,276876482852898320895093896,2416744297862550051749986872457,2535609513290716609567498677386,305893801810869588326657163,307092838373989921058139276,28272977366041945031073530094795976940748426984635888996620363557845773458,252573928345834637301749856926650248339,3723878398533872699523302993044,23041728506160583048569716004269205,275668147256834132020079766,304682957223349409549298840,10304702164991035066639934303808665,231609469533551509236314053062807598898303216280648807054509203544040690068634,84416119897888222538150001747999337629,10304702164989264179208858186853534,301049243176385011509767328,167502525319324692124102191981284437155,295012731564574972805688484,28272788578939744650092319258175994443264300520141991099053124502460214438,1350403942564537838235371818387785034738855,85080409535659166788871830281772641448,30506011848043778176238358417943721,276877220794718876200479914,297423793991242609478184107,2525699947904433569438148832428,51428270572849313762437713235282379740503442885982835130150062,2436495720228595432262971632815,1897368295128907773841216187468227567596499374160229121378868338497881491305835702,37783526051396674104504,23319422840687685446842,31731822944967077964988,5709649624617486269012535774159800679548333245,421300392532781578341845134444000452434870653531425975517968247998,3451292815628546689776394493833481674957482674447463922329396945267907,1372170053591287854978164424986001782648007,1372170053591287854978164424986000977341640,231605383187432437619584741196338890676664864426772829841028668244781770681552,276871612317917347922947282,1897368294907930570982911558547803775653461912595014293514462107512049658370108634,1350402616338675437877422097699664854396126,309522645521136743473458399,15543011306906145990316451236722371333978874894120163072387201017181045788554214255858,383169562539947324062642541352459464357323171880021243,3723878398533656460770491018492,187009079664241770740389126499940756063913810254788352583558288824116194403580635441736963,308310325320554328553401605,18499776098214308457709715590524166,231611678348533244359532148096291444847327987808190378744600300544869115276555,28272950374827477219145730774085397893540802048673817986410805238543854861,355440572648317116497341756,19797969280834093634738913020620093,212694654236540526576022376203923926334,11374757677786755202008910901901701267931213127,3451292815628546689776395341365253700431872764609630771342048100265288,11240882419886666800483721440231796946107247959,91354825546755280050629423122611696372156126014844,28272963864675645943692655724582741206054125982368850728791712189784173949,3723869934872039289680519540094,3723985992931764274761439686015,1897368297558214649773544471495806985763750041378059516757956687159129257861361035,28272990780186056379799888532209628879753995445141098200831709451209584120,44215465085749742767119465098903155711171554618879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 57417816883090717045190303944529164181796037342932346113101153567570517150290347261031405205494848300932046203982875856905442202553479003403512722545722127778097505932028258836537103107249785191050040546088955627941752651834620433764793260025005709477715785768484059980718275844671586180809611616090064943929048033766395322826508422546608380095838232223362680563342166627109304689286561171162795014691056193127511086265337475715899495374491669729615986888361667996259274508463006338380978221483760393170028705698782755107651804045751359279317748527176926293992911512100776049873788230434159229215169870050695448018346270954292179106612131307039221459814674299323628706947940621892056695891695660843638182026484748821043869797798203938934270860528758489836429538883753867429973642966440997183705978054932591716110717234705433996744418036399414951304764647099407225565151484728150375162656242108953753239566198948440325342579695992041481287998975843118421263701247245760347343643128382294816658305987054694714992754780450035673130657805117222615387664711929773245757055543166384701001261785253203534998020093453646328922496210385805388420180452857431869102502076431790974790134617929297244985711171429977401807291660126014900001821910841810037189304408441407746387688156274504961102144570648980950396308572415879080783808409779155827883414737947710452259859705754939535050234185773214476738050912447600449277442539521343610229946970843497079272450505817161099853224451021749681977694318423700284306848344193504404590924076895598032996251493184617632726461907011568780764198223513567544701540373062045318266804630199026891267947979494591333761276701016518501746505939960263182305784098298830336617896202449873470120510269265138467550750339193098967626940882211752727719610632854388981471308099786669637190962866720089834978454338820584057595934363917229715193212581457565921336565472678115434004022635608768540891047049871437846601766291850170363735257936596338031161817130740905283213184116386049854121322103193559377257901584776984202854166129815694356213788578956985682555725457365751316748263221515485058431056477155775187531868995365538939993907413825126364473779250555451573530927511045760161530431279347333376844164527662441504070520207532211347871919258302130023203630529924692730335142660226357400473784729210654210914301922059703670367080970866643299864878479049265083013408804271485244781488039298592265376327573477321665815760981514007733712492328971149105377962505934494411507721334127651032373997203648074802739966490476664774359157314489524734454614864302714893517891284883137757256379179100438066088586802193064111820642912556240104261182418866185366921774953396825271218914528837826233845566700029547895277596608131448578914044187258444789464615613555117534833591827161010616488776755912678225062835002086238802382335722244678300144268391245054488394651787566459034641538405085929243625388792382289267536333788911755028034347091033278691146012413940858743990660971166909726920216113652294755605463329573526756773836932254891639095174834286429777940463819836470280661947377971716184810940245726975740205555367054023457446023302663637499804309848759083693900848234747301744018370831116362796216290630040316384414294206364962548516579476119502716574570533613391744845409683304)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3525789855851890149130914541112,1897354726074666708857773030335560303099719172844258822920495843387368910885924535,11240904201946077245576854656297719891614707385,151545135966977138335905973701822426877,421300392532781578341845134444000695853496458294320189482562662213,1238086335986581322532868075348,51428270572849313762432267388183648940172155988456866558422929,276871612317904150830624658,85080409535653122159773757138315390867,19489294636438416189189831891096864223852109531193611605696809903248729475883961888665,3451269787604751581785884327015216354414721151153500138473055769767834,28272990826268420449516825427306119276171174826854469337686366977715515291,1043089252244594671449837827598492958204354808110415510180340618246886312692702406794680381352,1897368296233187190972206540935558944888942751059099846260673024713452795772973016,1897368296233200695632527629261032867883378775971739977662094136151288837441499120,38483200953186117856751079503522479956508851025331294998673532382047198830207903924737313422083130684651628048383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3459387314826594282545553180784724796260329652374433600863965679658913203662722421884605507124918268996080302925795687514100362974275822061289636146916632184787229573875744111732253757200096788029995313668873787495403903209656061906914812576032819286944698103933451164411994140653897239462384743806196280950313899617532288326749363383202351520691354148705337990747974681147258697407063106671786819586748350545685356716618689373520944492131795955356726171183010962598190471759104020005780820735669679557563856844720710132074105215905880553187197466759749534548266038457114435631194789943350958169906334808799507826347817777056552208597644785223984759487322711058305921798971895445670435262024121901967249953778523921834644105784292737972692111675832958879410607378362483551668041683000229960706870525882303037915710062428616146763184318384806355737634802266288346159093525132717195844091282482677928440653575935659096035848554145279078156129704557759493106815681007734245515662263974233929661565781547643063947826528204294820223670965475469486859565596182536244448918184504038789227478581988738274288644290969704806225420645595310557850670823304615582571445519324365262112814639009088762184468555086121690160797940386915951078534047843581862547864601849970217767376877863414462857249347632427897062211557063341373129165108661171494606232335368053710246008525948084306935654394781923425646893375986980493276593962233296916552089122550607283308488661666521449399525188071063262134750481081458213950049697460744994395449785890398220774890426229528152437191722444640981396743523121892951837480362559587824880712693015907156262704801813014002219591507716243862141993250986121715618670873717885891371230187971560305318424242493500541165293091318173002942158450000064729913960873929858519715073761612608176837590230788056769264676350516541286015263933878656462670706805152698053270011636216153863764066579815248087443190998721352314192576032133016928313204757726267393488601362759199866875605867841197490592822301448074757605751963575439830169061647783484561818817458457986536237932647394062389690234176813034863865689090492137483799728763529784436841249749360229101527457816534040750170085050103156447598877583704329166395010780895082412805487097308756488317574876181704192386957615238601879073397451970863334480634779129821476999533439424416621362569926871686083041260761493731271811458349138939089378268147991127537475363676906318612121734036740201880520632637715559024287352611836828624030947286089224414044227483467125152580875292536279160966089620574598846189039518149059497993285303576276604355293722405120529678465762875743430151307973524200063325869836053311129132094115491527345923715692676815621978834307500419314860789393568009822562664370187004682317131259880018577129029605196045792563143275656761621000913371502661041777879520427018967616609428359332366799953210075171903460813199180)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421300393734377810421976835242439162626371601646584971867284484203,8632032662754649350381294218427709128236454945994914574481,32026880723170248700076,31140950614475461439661,20690147664607154918396022307565743,51428270719528541311276469145805532091157891260950126126870829,2476177509301538271429878001967,309522645521136743473459505,270825063190952745406738738,20446927153929782092425736781869367,754358464605020497790588094592805304957910602895765817,252571494337839955330280902384207966522,696978713942564241822819398456502809276732,10385792165138046678268707366711613,25679291031035611230526,1393966071032078092166210362582073963589963,19797890041791246993900453969015116,231611346889465654870345569286199047440266788549741959470017268720164309741901,3451278015931056282727606833866158596059826641078656196507683154473294,28272802086891075049228614693526266531437964251602109644909561040966955344,51427902869701573468677073402774400495248566564390831179870557,24340010751541436493220407258001759,3451240165308475834806201773111309880270255885289250936784768421769568,421300392532784572228127629099088135441940204539998788619466617188,2535592584787088871020418609509,28272249347095908756361240692938227942956463217912643336689938773528457578,15543100274134113339148584889548394817632301917235925904870072621109609549667970756981,3723878399419406447471489757558,291385954213817473924837752,37783526022810445787514,3882296033213266749974723178877,2505867516734332337680407638398,1198462576239126330816802369920,37783417923224175554946,10304662507381364878620179015971205,84415795537810231953065727845861962118,127326405935049031396566603662698397513372782515655164920955713789343286389054078055559575,287759176754980183470485912,231610794776716212185749053979161455108435152436138423301056847926325331014041,231610794695811689414873901542923467093022770195531684104672053954575665639834,309522350283232149005578651,231607812750434443497033175101763036307015622260107286337671558265007026123164,22828642208920745747580304456017588584892655901550580295359555593076515350196858859937,4169449759243347583309938176418,226096285172231957805478307,231605383187432437619658393772309370373200816302873804496398919268809856430510,308310915688428879440490927,295012731564574960190140849,33832327020622881016240913838125490,167502525477800362327216089487285268916,14318407026049481629844376046253218470037205430,11330085328228370215993663021981919360278376890,204720583573412936331536860914469614014,5885348651620142766882847450981748320259569660510079857119,5885348651620142766882848830443103784013230186249052926458,760349157586196551000103959410635290011374733000356351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 367770654521586338119259085500883462682579233638645555525780514641806039391748195157033527492073982947058651911965422602251115428751733892937865574941045332465145246980509725288994544113755311951260482114394145814181571054040436706644956200472188901354658676114458172720359904363619195417102232181347052920871382188404747307218583787017326759017925247848479453306517796709252757929493291576506061119751743734972145995733580511571621510721372294507912750948231969199733347197058427998905981978261405307822795399855901416350910891179612835652236615633492454931925606602505755552198408446852024838275203794587280467329707095885654847744097118754024318956472015947352277636534587285866914757963294298369462221976133023985076705345745417537565809267068647056012975005447514377105151028576193796524122268345137115807160449853130179950555947102494140676525371615213652599186918785216784279672882346770347964437671954682220227374478354059172837401143741510956107637354727103305268599235088744136635676611877634258499048280135368726919699124333581006555463347210262746625314609167075714621858928578230388548306614875647828487146864954936616073585167388749173492674909968085917842767120567382251706202122035310117142458453430866558597472385199092477847848974636197797374291751225893093391880703320892572436013771623791069384728421198729492263366299857613002508402227363060510150511793377796386109334976174908720489304439686044734651920904866738935631717472238054499681157325901460329447152479808784538103188099829554753085691504206010136537268580098468187270817379421008332429987440627254094167922870654678440672541970428947878624217831467785231192333054795571824739826773083135247348869224080104073088476429962534386237123159645247353775343445595136558617634165152952785318770533997976198024895450153716421035563154652094341049272698075279593701204951297070024655533946275696493244359304271981798740150777925131774787157328282913871102354728521160488842537326242537696377094010998714624024382732372600312676933256400820841230219090557880015997915343518124362482037898629498940785906919646721493081007266425092245070250414413514496802626075110007723901867886635992854170634568930520007777901626467800508899568235701006409513072339124025541014035522268776919300264986703953377897674039435285725033796427824371374650155616447578541984715537546065379025955786609317231338230121926568444276121797712325765348991201097051987192425273757485964711999616088842329304624378786196253666696929573183827675712577556547796985731313917150091418806413872267480619986251298797002748716397671263916571020489821270907320819242988883478888003300901040732053207571401378061442413048403335889503627705346499050890847421446686631136257554856756951589981275469924757534283409477953953403482414406621499462982507597310824636593835909538692037924589730602915732083789794289708477708131879114238254910776415870703240884410348309754869112766599648832375321147151431255812205542841116408645184938235151316655654999459297154466857249588925675775278185651454533750112464)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421297379523948592735078493261089628450712646392667329563812868800,573441372788373220366231037942429072784213797833801759032606723971039540344998102860591022374643548730055,33502710378242754949832,236623192436021264718125644604373086923,766317930942236244042669322147335939077000998280213339,276871021986040802896425822,25962682755250377431154673724076895,1897311299071446528979638273458158932825446613155743007291671384075376874312610656,257528208872237526721672033,25962722369331634563323470496052066,24989077562166415892116873770611559,85080409535713575534448354480558093161,766317930942236244042669322164262671583160870233879488,304677644146900954252751809,30107896884559181427650,290170534095339431124186051,33650104151658129175492,275659882268902548737274821,217631442927400348351378374,34535439787401395221447,231605383187432437619584729216774318903291296124283489903067095095747232805832,5284570834499347517019793406920469363361445478563318382133393123881930,5351970701167224116506460944638018440045538339619669813336152149504971,5244130914498621557327792884289939917350989761929507523411737708508108,5459810487835826675685129004986096962740086917309832103260566590501837,646734717753042338490860219050775706213713025939608456860472062926,640152699523757514322240342320546304193782082477074137407077626831,659898754211611986828099972511234510253574912864677095767260935120,666480772440896810996719849241463912273505856327211415220655371217,673062790670181635165339725971693314293436799789745734674049807314,653316735982327162659480095781005108233643969402142776313866499027,304677644146900954252751828,28272141502372123732859466208819552686318328606534009378884211306205721557,127326405935049031396566592139144103702912133594022243106493617084267821149254601230398422,370025925398298037826508276871283672801427602383673920389876733550536162063319,231605383187432437619584729218235998946586445743463876853275366916415773881304,45169180346471928445618686141514120205048807900713951313313821747011433433,2099763938070932333387689931738,25317301313115603401948217611395718585113055051295504836486584419673947802708448785371,28272141502372123732859464015897949090158585695294453838066841438927631324,231605383187432437619584729218236534229812072122131496276500972921033499522013,231605383187432437619584741196338890660329316972574114685229100234934206772190,304684728561435151879812063,35422018535405177451488,645089213195721132448705249868221601221122942806747554807924306913,79750578122842671223081066379517225126177242358660006874362850,5500250407836552635377129527616628403809560122952621725155016095740899,151546921036939606610116493107076183012,127329077438297772014430432361548469799839509250412541215434548754305257176169585400787941,34978161645170424460262,34977837320018503054311,11240904201946077245576854656297662713785922536,167502525477800362327216087286110663657,2786699488393645721140173883791209544054339197815316582616480580855504611320837106,168830536261553556796081254883458495476,289508496070556144279834790855022458622700490117864344437660519254534067762175]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 53260198596303217303613106366371688972206741693166068650929440288946136480416828651818086764514219407471206848938690158499338357905695559285286489648140546200219452871888327817262938250143692087210968328543538430826418909719998145721132257967187273817310324907589039514576754511161695314598838377374192877376157167475629768855539375416493303893347061591481872308777415837639095688073709229877599800773749661619417969699058154673104646133513733544750279234359340017562382790705929418868541362539642847953278065258710330454669350787623277343119146061104091850399415491606237913102820621896833709427733261120627850670572146349958923845279342006559772825838711026676334344209815167717620135030660910050339025630678743891505903148159227243323831941020361144310540299820344349080904999101000013137059618905662637014254051310883136942533237754160663410353338678650523844438535954338471075300009606099890394578422550710522233152116674060276274830031820338466160220729697188941310996057109861231260132216755411106781909037688829715867602243325697659259110068647236219190062379461478172629260890053641902585771876507090705174683905210973859234048393740179291003963909893483194711259618331648165281084762646521336315373606424513555922402988111363698829133024724236871077663798155219733031193193540355584239907582297922004234373489082223918984054072213488306075724168585676172382711469573100222255238696920262245851090475058890783960652428238897745982182276992992078776407777570069245442596587261012129747539915846995346266338497787039707389233005639282096557992639887905239887316481575999741733297903604070303531039139175732661627196657696046048326085670078818318786722412083686491013772458238228172561045826042948003412369888354713978224366058260450999478406725732741839721052970755777049622275340805607663688804227777119185735493108158367544255437240438181857128460221177163564807289868118937368772830285325491892522999911166635544398737617198883692507586204463896301825611886157332197279500409400960494879121517031651177058105472376494189839043671734299449567623999755022000318123558131863381154255492723007755090940196740706858991749594592433999069803656001276250705597877015332588349671097078086497677299848380347867110155439711952236644244998990626937353521997497498796246123567821969641539661358218816277112707136206177081389835241102301078900544494976805156048900257573925502647009805385437848715213344094722531628153871535284925449653111142245144597365472921729357381021091085372801650375375441772881581904530907252566928068144697523724059874249351520371914277647388190751852640051903281785829425917926871202319348669765227492428993199295980641504228717649615456301828620182169602987710191446211388754178836190949641635527038500421629856741799689880855097016372380510074182267052751613783358987901835988919072508870798138883714365445796486561876772159164067725174966533652906931984341438523176002514085833564145490079580451983855748426515755851756292428065836117689053965297524755729608106493488301916087489180417651808188775207781101207677)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [289508496070556144279834790850637373869538597185892949009178114344033381692417,3763492480381300654498920674306,573441372788373224842140165630508852182654031155189319936712081147168997309173894899026495487443928527878,421300191665526045968060691686111000173278345157778358850974299292,2466273990020272877568820819101,19797454239743702809986264134235295,28272141502372123732859464015719521346511173782745758817199357732872926368,645089213195721132448705249868221357832200445431784779665860637857,653316735982327162659480095781008110357114124759952678982603682978,640152699523757514322240342320549306317252237834884040075814810787,666480772440896810996719849241466914396976011685021317889392555172,671417286112860429123184756789139290470096794669059467948929758373,651671231425005956617325126598451084410303964281456509588746450086,666480772440896810996719849241467238955148587072158728358883931303,646734717753042338490860219050779032895355756684555769998700623016,651671231425005956617325126598451327908174856520089665955330700457,5244130914498621557327792884289939917594457896871590063979230537233578,646734717753042338490860219053438705989978684298050944837396378795,28272141502372123732859464015897949088829357699509537965163034378646992044,3451189148238784635358821290981388878015718745165278104621003460752558,3451189148238784635358821291003167612489945079076968522138816608646319,28272141502372123732859464015898014432350106440409252551486658752830944432,28272141502372123732859465478068712238809731075746421520885209121615164593,78746241845180802300867340071804394680310940551765259956696242,43843343983961899962420928058474647062845837198351252774397612940610122931,51426725808363923957330305739554022782641885977770969667646645,231605383187432437619584747182649686305351590341192187085079459067103263241399,3451189148238784635358821290997720436163218493829808720805787756278969,506866830380739824907687838533404158802557413320002093158987904187,671417286112860429123184756789139209449409192777687382642794607804,340173277391802456193868882298731633795697031112755136466575709631048764404926,1897311299071446528980241561785752248379766625294067136946728126914887760464491711,2786652440789964359110431767999243081568387303572557214443872057054693481205511361,1897311299071446528979638273458158932825446611826190463236491807717569479427667139,290413120931959393459406970308674338815392694777422486120520134595305217635525,340173277391802456193868882298731633795688388210066029150286600167240093185223,28272963864676248741633647853536111757589578819251376721083425288283403465,11330085346173678434774481190378335247264560340,28272963864667208734244753773399556999903877167338237618665958199366956253,3451287879114874726158268876354236924506344565152147045273722942305505,34535439787402737399010,212688812456887237235283544189514462435,754358464604819034678066715283312307449660793821246712,51428270572849313762432267386885574725538449081324242476119354,1897355626061918480265956932850996310063840282408560292935077312365984741545915712,152215023827184312238058231641702217025,92816594765805975252260974586130755017479470101855,126291994953408136719734472779670140287,760343311579652689851447859013466491180826222916449676,1897365580478321884894882247526795802269371152636000786701336806775284491508168107,28272950358365802241785559766393842808400961571319424844856284875158631927,28272950358369819660461980975942743271989699180458845134624656973460583928,1143522737426969109172625160038117478679377092017927679]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 18044935579138367605068188402756954617200472081906185214444573321430733732709853928948083704411501739533774289243366604882894581790213037500553364186414391071858613941905493373641008490615923653040737282137324708285283934499383771179268492278422979964757863406241283842752815321596411415307641600820225639815167566204174785318815325449485323224562736174733264484065812560896423676347896951054895426752929291347560563020715501839405261898730367764496819994873210030440319220812974510546265516386757148106400041301187034691851842153709872028717584334319981725583295393452180377682282943586281881752327474626158745655506021512101537139818180669429473974832760617820881807097309896647472250280454707291433368127225545752162316327607566184283526365352140689381870690549975745753275566502358572175710816619315390876214618878765120119773850174905692589934176667309152825616536109812567743150423846873920383360257430379531152712777434827488103952998711644778178590768138388953236072062767450671097407773559030850823475494450720219641360001430704994889303503155819994656191643171648899598558937040110914527558756598602056014607923544978155847992400776955223239272119561928237400683401924368496347683074932662948497446462436781631880281573828190551170347246233893727186347156765098089885437446765850985191707588737846106957102363132792087198434981742012954192638848212172919482426673725316538574009506691837931377956190712510561857334265311259959058462113964511240055417129641591962633324226539997997905280267995073016814875119786546361617640300726794940917347339556700153918629186752711268838057405006511232952710371083406551947013924848461479306344948586358868581501658616263708404820973228188036818799439433460471838913766610152083555822742006402839887355828972334380493114450181767657043509620938580770516510591491200629875871557103649169979773680304216046262359428365498974854678212575965779502396771495613365698035098692607985434842213192427269463023347866635056729904361970618491868760812072928019252416802037492909167999532257135327216782501727229401241146677876213543618784127449852228576154823866764048791263873357644400276993886066011400261118098609966717710180464964990920777115263102857114915112827142252091374195340072112751914210417272380552401164706319298006019506962055082254649851150725369196163588730417514196500332348547627700531581594469657985449183431658546243678072761649976677927492829906429181387249118786860705744067695250415575888448521485766992063471899494103468530365156384420754509379115994395128210448634523034201755555283678282788391048491538444827088531230787477676732612311667945758743202547882277602447336559672409293320899722227451804956872705701372786858211075388796283579530570912719383407879159751010951849866134610221135601041277957150543999078695941852626103200328455320512286341333978611207749643065710392051653632659183797700234100977495313993205913866233080852107702194493992959086710343627741448196179812798746373)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897311299071446528980241561785752248379766625294067117131224279723723610964014638,51427510455061044281558521646760108172183374186719639409440361,3179184782133839126515875100266,30830530399284500837718460707812971,15543137322174362809323078079355198767590678699572599364896412543884560907736089278060,249913362270612562563849603344550377086,35340392586737810581034520367063430148463298276872712388824583463934801541,1747859068908331772090998267206645454911114,229722915021074664740665115,28272141502372123732859465478068712238809974464661665340930296488630597406,421299789931014981220491806201569927938595933103678485633847703402,231612230569114241369571842489122255225024891798079548885514122935055577692011,15543040979533970074032502689661231441733769181689696616754638318058423453261969143666,41634785255010804755175017713460077361098709659492104927132805556039759743,127330170152459990985642422047201722311717658603821418362966561060532712506970838854973325,127330170322939421469590813159291932676914320781115477529346451373119969833171319857788826,231610794695818271634166601328696705186368129559662276418598878062318472574875,127330170026478197895442401424950297224905632169183350290372152860765830800648647660713886,127330170322924039188225983541267444034128072529264407512766643520350285196137986276636578,1043088752856909397159464152473192834866498775554732864199653416382576504456265360859284289450,3451287879114874726158268876370591748525563385649822481073338703591417,315254232103614451966067037737766935993526241348637879856583150207178284854904265203678197789875241421827012438177791]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 20093544194071231429155474940417953598301002827220259240126249647201048727801016897932941805069209656768890291796859998620482547819820433901012099824227642766371507545723785177625799471992269703502516168550572229197144777142912439827686538289168658603841007532080294533725149073353179011464312202429082432506458518559612777042306085222788844921665960696889842017149221026036794243714858711525857314939961736281882396862362069966103394803164158723542622511161221494815849572336462787061829714334854470689458938659059101797960949448902509126681685346851986089254501520680184038347721305722263482223621849609100936235494315079982684970933146584407159718070605100247400021851436403503583760975413556957836105857855379865007879121577441433661961808165402017038002961489127781776653287944540428770133019619500267443805305827945129879599312182028239459832512725018852684002089599417216042282109373600714410015622448303095275587699595284859537622840695591409666152106752902083698355287210669428046305497152850546879157432284254988556173983559021301947138156599247814869284734630861430126293195642155478821010747489212384195994259641566238639841355941283391378268209034155497496093184129132737179120186131604846217052530181475056086090113520934988903107479986703069873368119590194548355493377032839013724441148708938043863777868912468719612526820808775593859122116573702094566477928950145886669199014028368610365939839543238181521039857239397702083925547433487126309555033726090659754125607589631227032270508854235643138288741932734713572703101142883806478161694570202365930678716011468429753359475001447177861493222973887528855827321329237507583741483081198241894662752378492976992818739781575439435219008204461897901489218349707286074900670458700256827959679622481484912455123014539082019454083623784612294062105768263685206344505607751882023748763149733228592746354233425607067155620534932957402087714778676905178714426334475304746526428968774459909663010743336256364457173571980142956189527510410846679025599936695840357694652759769761199407023882059027169206107921627577687197141018840042318369606158664750668615300201929892230827981458159211665388212430683282150100089771236388617656348221777201006578416989374242561502966306948298400738761181810300541236454938621523346285128915352596141775498826149445442378825889609263716925971981794629323859560666876669637587998010783790447951412812184209228275676321247035944274729499386214094328047030059922931710816182301620351000039956412785245490898195226549272271521141152358986429086732993718466921134340080831032716220337915075782144727366854901915227149074925844467276252410791173309034250480480956879571057225882341090671665454400504468541100780447911221228980230355498432818071847494932871854226657903983199303682787066877272312927358955061083192513935515430406651954063465334705344440922622929400864486336089812783914405668140634789426)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421299789931014981220491806197582000334544974436412006504552380488,421299789931014981220491806203563769932273306913034196224268220866,1897365576944587312126300229660188394933190866778656048452958013007909509519030757,231607812763914416629692187636063154772500039697030375060351061706274457434607,1897367386195981645191853428678769903951065330300445690593406525738062713786907126,84416120135610193864954806942788008441,315250323633251261198833855664882777918588733585267229982225688117078556228065862539869625039405222760064552685976063]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 637571766100278095988714721823127021939437851000910758413195258488235863440550090644313346047570518936488052456884379245267050010150474622557291697147426656856857051742957147921793784254256580590299602377929472693716016472108428890468472376070354492677450000212863727716278028187445041903857924315481687788946874047106499714460933111352604241533081620693145227616344994149905978657462441950130199398066532293224889372353667202842718888399905362297616281530202258126636944078164661698472178630844236925221085321349290843109190829516969023806530901215629782163696630523941479062842712323841765052007435413006427353340455957988878273718589718460193485537901647203380441962115057721364448510047737643189977757270378953859764589531905960594043074270424052231482880446474273496408095368887283205163579207315636725070276232330123381310578289685266939768312534540719273089830576996115093236407875234034343045860199989064208023096114881412934074331778857336701116611883566925087417562986841223058630920835820939657203884013290892009217479957797699163790835057708981721413210551089339964226490871849506448802905111546270860068770876253781664341624162953603345052563320232081277553677717463675238632273855374915478913191211512659170491561310143083007928556804630334173619279293304769945454389755773019684285577490283059251021236391278736450641448204566242132171313586958454367707348356250287416200209657237653866974574628884775990375006669530271230658595135089281466543931911685366745176723904733842767090124956347367115311790737877030405850813942643890250438798011888718580872786209189052414677006369187506519366055730521804245701378495385860391429985911836656156903219837505131093884410764797133626078457593157394290352292302693033962819870557366945506154489795218868411868263149377536562775741458585862263195467077994608204798006104169686837120143059320393458937734599284380234948070119086857607270590543383818738939294308095774887675666722096177393711725495987985654160996017576364675258009555587517081861575858040183509763054237651767809262015144165507013619259173384676256597375941395174664578019447769326035037737478794364877157468354675789465194991691346553105026898320603982911089975645478200681527518444285550007706750744680267487349961990132168031859070899119190365879392142957373786779186093592967140825359914953113454267708767264878987553108559577527786721446602342414693785273629975386671100106640102338716903351878297539786616021623114462880182919710940178779027746928927348216601787195393737814835751107269832582870230490044023920646483795000382464123898188945352899405369380345579357268163018391381561011719990514337358891044564610416173924323370174082725057662040525173874690565296637431457462795806221840056901834196516704948043771070819439969174377984651588522857302704545905654976514909)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676490278799311214165520805849774891180100826684111452,2416744296976998177245586831966,421300191665526045968060691686108809623455847589027387254579673695,231605383187432437619584729216774764978094269452453305541882613550600732555872,162184314865784846490311425783475124837,2535607095586705468466754140776,290413120931959393459406970308674606527767624165449375097301067161567372655344,1897311299071446528979638273458157470967166153752241280073460340045650643385236264,30586943388243852857990029369293611,290413120931959393459406970308674338891634554159653690758536699958863342648109,51427216215917198030897700225941063988919218999649060254563121,1257883702847407281449993222963,600660590148048569310521081939173218755839152446815533824939572020,421291755240793686269113971161212585599815727282439434142745541444,421294366515115607128311786741305900288646883319044206663096515399,85080409535653122159773765935213787976,6277676490278799311197547736662376758536657330728042675018,3050356800613450082207563692876,28272977366039534231688283147715116251226936281617814378364312190609963964,1043088755346280022035754715497723099390068838493672664691900849947549081066192247371422677972,295012731564574978445982677,766340220938704222168011626071150616962025873365449707,1897367392932719707524344663748895652593913969901724717826230760870031273248078833,2986041675769944876135577096691046160045801518382026155140644117692819006915908114663744960289852407869825080156597533693,1742414544708791609933802768630741971418111]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 23177194553721870979532125980040818687824158417944545947764190275942836656957920662251334825659448303875624802713010690792605613743417611265796157535272116276646902983775080050484531411121403976713531676614111470332959547000112723792692453581011277473412381074700065673800014807473959017869539206578877759455771802900530104582071764966729849816789527753367883606913861395111877123825722766853636741601728887496773927018263669730478509986212982043672631901122688430470462200557201945926929253663726410847809078352095109184666809785303210252559294125123197095749149319026240798936534954837013942718252360838870779256489519803155571587753503666804433489432257621291213980490931429340987514407854282862101007498999074442896434940231078824241266744122093327143982256695162021268674984842967873733008039999972175002013570753099849746973082647194484996693932062479867067261682430676736134450790366529033110439812079023454418489634201117047259520650466654760617125548722243825562174439306593199692381189152640135359297925846168295597916165793895337670168052989080334572703279095379333364725793625163621442789672504132776743420657321004006733229036826664319730128548567366798230102844600163104625626539827653521041989798373799648666313366377158503762590870650829754784044784614673857407544144030380830456614538872702641372780252771373123749465028272809375510348545511008874694553624944832629125577935849247419053650722031965386269156840952373338282735824381587075992423166171695340288593827751964585948947436710831903127532029394179551466693122958739251326120793707472662872707836250881041385979582812786725279676497174652873068386262586596813063047325003467540680976668841830572784305210343251774690026746952654951139920337388117483310473468617303524653051909846524547221015676964448348562770683151679956446070759448709771148707274852709804999251335945757151162042997635788164014823289219734865813187921323300737899380653185525032298600161797724755154214068666913676187699238376050931120859177022155427802777826051517136106973993493336739217688055386965404504028150707141683447524689294525939360720470262496891486119517000381802285205301482955063764286521926008453855683013229073447584053305135927824207295888487926996485987111686414108921088332961107873955516075655624570915628038977817185777165964452072735340379694032018607020749258327896714549370175515363278785094597157154770890327226904531459772731235734458909779356380036426657628021040806139912496505984141401165053947451830307845723735151353841325115473333030560828899822891547431085774785525607851465205906122196240656302374407370456441027530038742701859941840091657353748163957805172869050442118672486826679256328202430479289231672479170186718514374472173975568008164825746228888106640127706206739627368011616371664293237698210428288149687500302827470973933130049137927486710549968864452)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [35450820426264574396900264930258098007234997396223388275036177274946501728,9991561500733936640761636538510826897536597096,421300193161361421894443053301980005507884796377472307134626446589,28272977366032101554740329654787742947993242018762691306799404497857461511,1531978380609468585905267724275992927530431076651330563074803707807633650871903798960006806796,231612230582534975936432780532021100999737981335597442685200557271480888245546,28272977366032101554740329654787732055631509694201730379851491785866788156,421300191665526045968060555553223459052062209106981984149701573950,3451282949229895760882211158206308351035478451136305768418445617970496,2535592586705766480248910167361,2535592584787070889605378653510,33059411797997385596240,421299188530733868334984339508980154845378903611455010801426808155,1747775317402094981678620672753489199218012,3783299521305050683868794797405,24339891873029890508270741239020895,19797889998264751588655474400476512,36749175161640532426082,2436561008569273250905637698916,24339961177118580614623372737953125,421295371390864625918057422813976484036673540309238227551013223782,421295371390864625918057422813976483898024255909275636762311310695,421295371390864625918057422813977052033274125384557477866786176360,3451251682433963015520726407692095357634077834286312968576845226982763,34093528557769791257968,32322316867520503627121,37487819466751489391986,421297581347601070650452419471443339321982352119254725054528666995,276876482852898336198147444,301058836402119036642311541,309522350535453520957980022,6277676490278799311197547087347903171266402660536149785975,3451291182378069005411643726472383651855874400072076693608291185376632,1257893372483076767402978753913,2812710998254018736017188765050,3723878399419406489252126834043,3486192698523052831414101720444,9817855003816565987177447614856573,10385792173607021534202577307352446,30831778362528642248748757804825983,24421288964529243737228144368991616,3451189148238784635358821558693793052529092847477000900821155452992897,85080896313541645765783302704748051842,28272896474673568226098419785924522102212327099050119964556577934926593411,41525058275366510765853135046231888891075242701424075381143612990558092676,85080734004695224972493117330371526021,15542774161993289965401196535252933608559888670228780688163504828808614582043680882055,1677063053378625584836737272306649453739400,209388625302682169637381327665141402361436988990805246592253769682715697307546275210378637,156867727846904408840717657774124088719,141255341914541399662093959669026702014502026198036110840805942608931453844827049065332115,3451226995446253841534708295082519581663022996813725259676357338512800,3451189148238784635361015238588062172551650934099267404068013552352707,3451189148238784635361015238588062172551680644660210253194611131334084,15543226261354405083640756916014005849456092750569989017100823472551804843639394024914,1897341152050763815741327923015012287218616263664256212138510336479485869796638164,28272141502372123732877436834513405317542718724720964354762047776652967382,315254081650069404366770121124913189888399848701451328383102374390763669045609196732485701411543370570474166657400313,127329320205176867384420948752978062286920348305133427186188485637055676350561628365700604,15543226269497251510340643969450564204649113814367438708233127003022936781746405817854,15543189212409530064576143395430569535253607002239809818403546549484698761932745653759]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 264266928510859086355857850084057628500606290771836110141909187946765331940658605365035545888995640397109640702703712581386779864722563579887960169246381241776919376303231681448422252053027055430738504652147816224897775692771312309165030074014869418431779321847050783859038681026647421517916137796675400266835356104049792420039276134600309671710804260964136161986677126461501637574329349349670494184008183670114186672003587930336969055780647176754594662286360012007540286236121454334127194726908003275361841303525018157086971199941883103831066390827294836799904380526401386998275798821804193792372431135277620357154701501746651004127083321127854355881688472379420005412519556427831684998626807250880825081937284407871815104126106463111916911129056438251715624002550151351788618483896741501955977741952438662901435097459495119686881011259270425700595467891294114953109546173600184057814847234033059646383460177650798919334031851530305131209223285527854950283494386995526357854435056439736680314472790119544370665733554913175959664566670924764598876659021387758390085716354714791642710743414864558298985795226469634632021993113376140807372480836960770014558911454221863643160406142947728276649968031728641147860441123052239570918565806674000353229605682203522028882470384156516550849222190665771538466168719250464915435836532765335147076374574977924779774239907918148941656233236372331950277506519444057240675115117922845235079286284459025224257630038516855129858189269006887752423072052118916204723859641888828922189640593346692987026169675865849268819316782732826091105432949780843900026115077385686504536231259964140661396000644616562796296654661549172655813690076991706012789997255646402795668720670007929901687609927581042097644360823081335933027166424563607526020001743491860340202740111565452157061298298495875228181803902157487433375496542216767040624611363652447374607002943265973913511177358839825515524358478070642895688650453837566435894772958454657393325800876538823660471468001092384403295887660616826863393788018185475122958989111276461047151149955691946144552418132084916910287861735220366209897920768670987185977864694972419393283099379609707829957178449186945593434891596421549040783183691903621708739507589483409309627778400976888005066874575368045250406395212320673838836378642879587781982800073958007521834597442764724462943013988248134127429454337450143926694015779724619968689287430296833222548217326898550998199891524739437189127059987493535029649985738484690784329028412381442701053220529283594968157893985138057891729458728271675821360118433583093143614346686478383136703825165588249097662489341002118549773409793485339734390772129043939212933778061819105232585205878513538219211414932712123903317981362507493342607579305457934677881727076874240335769407040958947144856409510115816710943468419361232552048460979772226412892691571878500607498381567782362468947624991766579018218950654928600625710255197848484152179891571044610622602790717450421775993506508971081987787570927398206173321167784107443857399649035267322393475109393711489982786183886456262012702)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [766317930942236244042669322186023336336224195378593342,421287737822117265058717680491706808172802899022958869492519583296,231612230191651950965660388479194588078376826536705626442093355189619705953857,28272909926673324302431898342110703184996446063956535005158333618097929801,421287737822117265058717664151505920104569626722933641025820737165,2786699488393645721140173883791209178678761053133878958464169798297058721403944662,1662411352865334583864068791889645156428744217384784774680483930935393445166111885160916893400,51426725808363923957362996112244375007920879376082946524888836,377257187859946540027085209064094143450111124048679409507528440490416088596240,309521759861331986184191761,696981371100481597020858298937996603211538,73927781817140661808843170131221896592254237865013519802449683,2535607095586705483856695705364,33832178438796863478068328027963157,290413120931959393459406970306116131125230642317983683378642649409417502310179,3783299521305122719464814526245,15543129918717546635662741658995655990799838942523762453438606648414808554389929639720,252573928385564775880719306025218260777,51427657640486404531012868995846738742567664858514301278666540,37192960009647294955310,421295169984137736623449623060554203608163234807195850745500843824,305892030851352330064150325,51428123617904954418597552757220828170856756555633990078218039,6277841117842580806901937170665724774826053366303912017721,421300193161250674050157214027460397118817666750817738176538263354,51428074413420082928658382896714410303762117432357567723388813,3451243450491827053595129710953537749887232780444543103431699201802128,36454063258862667710353,421296174957978442650025095486662788931840680638548401967380479891,421299991999890700417128437279084223143743434776461837773724106646,28272882965085370880402850850809312531296735352665075351422725266378506145,28272963876193172797513667633350066538445227131979602771346500101870632920,3572614221135281890058437948894722815828954942674074570150806701785050,4120019211105230411889995202523,231612120114234144241853759118799687969532665640787848556396824661894036897757,15542774161993289965401196736022097451870189210184377692100655342536576931668857634797,85080409416816924345857096374038085615,290434365701039001280932354195839167866122232933062459796024306475416543416176455463680174923918480370106040931575504782716715007]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 951929495172785183943893595375275147544684068439858396530509883924747945250627789606167952445332286862305685304414135176129367442517556049947788848089489392362446178170793928525447891022533279248619604087149085217538686699653268937661715519003980986502277109440651762959855615546872850853110557927765351968841144248169814351016647850335202974192084390920320303753074467800414807872405888350137437100558972691186385648581204861166551033135451227420106964918592147190089622100957254314711262917290776877950021040658804451071866969851941078913291413551531444337174022362153015021188026831551675227261984827096435828806093605404592221510354298967392295188466144073402159614972147165093452363624780625581455959414728017457401846946081354089702542001422244220719153234976284141019656035162602728723748546463146133390519123216686196889502726320311064946833626488246056488716982521406670309549418742924878989986603255941015111265662706235179937534168372043294482232471781625979785948556879819685633897927595254949760117036089246780800271279126264803856443498217030179202976308830368717049563147355478945300122541328445796510392284396447867616108480674550315510081031364994478750055810567204221464380510397744276005131677382270187577799454151191114101427288814707598928448220389153427358783525793323727921112991434757122435646553012257485657119532080367510670134260323379006516839827029041479910670240935050872299462171229998390979041329240325258803889872845726565711859851480015608521120794510176689442655472368519785342677747154920642507373872707846057435375667022596839760528640090947657893281957569507586818734663602739714521475322293588903510796885688161452343854980264684539049489992060791036123087628665896271915157314532942167001587020008438569633362683453744833118155111740989251401563641505592861820965143449614878894843529301654855382200311568565235931857409456210565545098547312684414948945208246071654600119014420063929596723432736340341895840638415061976338592358003359815317529191978978081551199373404618107147280484930770545897382564818622594592602450686636677478968762217842143723659987486901048941944570252541040722500666591363514536518375396646802204715258506633698098509195349384436097247485129443987363057000272757320741341152762219680914378916848267956933251350491933378404300901793099414970345656385531074249749315557686317682523990265701703565626270868749553792525884804668335665625157719042307662192679473815829417819776362483361828260824393561474237929555290421227773668205334275615394494815287269365084597007432040517618062148730009578537608245634433330325548385888428373740852957546012393661528658169522978321374634228609293318190623119264059515124179270117599029361909986829029928049685566186837565611093859961937628834363208908570078523848123787065800181757877574843710504351932901048841575692529285928088184794253853119486718690670391297077900404992045425578435497890221698912)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51427902869701573468677073402774093475238491413550993624711426,6277841114919443716877244005946583281949695685949744136485,301056327482821820817916198,1344948128933344516610576950574570678960424,51427755732175102862551891538899266196799923237859176353808681,5621570167838730514453131095530005446823107059659527772905853325984043,3451282950234845111591137411993898472649470440078409218055727527936300,2416730997464690779610332053805,15543226269498135136131878360545471594319570012131685272326118428826137837640755364144,212686865177129276496447943445840838962,3451269786198582701378242521788327107239001875938238236713004850659635,3451251684643919731022140562777053703168948884524552480632278925361460,421299188530856596839076014210429209772607729168184905321981854006,154209028377282812233795473597656744404,1897368297558457323852358946598071795120624936752910306265946677084251589239030233,309522645683363088961094106,51426725808363923957346662559118838785737203441662467267903963,3451289535266647121909437458577746626615073719862275134860221987176938,1029098957329297623119851646569807378137582,289508496070556144279834790845887314973429644426853577813639787252934987497969,3050351964467305641938740986362,279557613226484630399142500656367599826661655741008653094985180000081486299647]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 445062956890383876936689290322887866935737426520867995754613434117799302738093322088622522817287626051487586830591995418080963026981436682496836664480600564816954676252385353828466269162920538283962949149987786404339960056456297619530421708770843906825611355727484186138694590890635938268128306680564788144283326577975122491846817399987165566109732501971593197826748181678404692872573879896618569972771868568087759128602071709477875423314025414776484161292081370654606872332930520859705773915013709221628850072627832051064890388175800062114431193152005712026572791152672094194108100738451063772704042538412834014868055789224379365977607142385462442051546393619860090064776395271293195202889770133051316383586770101840958339865947819146710302254280023352883959249138813798534504223574980187757649445476451366973661265101082707174734749078464098039092449888879453355789906310861675160399540366854665467597596545336134394416682010105658009335336950404791220665203965813686825065499458336676589251888482358754612664864800282865774872426783351406074287612829175613694852007521701832632545966719282687083462320616871397236145103560041495237650697609907614794791226434308309426436529705584428174194328998687312341845996071502678842076357788930283784236451294900020510407048938695044229884859430511956701092735893983073864222725052184404557700165510682685778155387141982156749242046704604570895287688071231061454978940258545216449392842642822795864885959605740754243303847314169817891581435246463987352726780031538066873573451108121545303093122483656237289097727623458658539878527262493697281446462068143103992463350967348503076230395411568365528682935128104899777810237606164190067360501676423336600091498111562041945087049168129893755142077192188960388490033428410214873559968248161080390404207424810295233382506838552568505186967157677100558927617905067670324861231878693887738726778248534071381114902484566061821072597311709674102190377686603013110964328605672240233020394879629283498142472223070577784728329959097384969011088098659642096921218530913206953552107231273158015568908282904668049374930403227617451698657544432545255429276921509591798397921752440777606691333136258666851476860813699008154217947123754833934192896078625250957448530997129312352635744799088957783529088204622832757594365491473387158719178077384696305148399179994595167786231274136551681889332480993428144862232492570503863593199123782398603971123626027500854671213769058940372017164524704251474231272461407392577452620519257510916508369293333784098915828841295672927768673838805184719271090781808288201695847448351539607164581913470049366462692185864695915962293964540739393713110395275491373742021742580770769435297976116858583801302345184405803333833769531600872960754300818317457093772963196561388194897128281690919051219640119486626608839710375066953885116868716301172461354762462784061588900)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421299992171395498407101662613533201672024082384950408982257484378,51428221532992006053988783303862504444381298375762287014986542,3451289533056739598935619370649317608549627022723972343144436235944751,2786652440789964359110431767999241619308502852530310385587628311742954595852927792,3451258267465642554905456814843485924140023244942241655335110096896817,3451289533056690559076484785159186512797003606789201189717956444996404,3451282950235041280007872698349518724134235956074901531892531099255605,3644650234838872560057064112952,12550178799409282474597879822870254491020370894975315003473994541589411007120154863211393638646653,15543241068264172142934929473820988175986249023678528069582957614281215447987366151066,2786652440789964359110431767999243081568452646428367409165145573346252088463508382,421299188334685194986829225583854865711218541874489276283088716704,3451282950837741126319244093155356717242358630600300183109984179897249,421299188261089483122634695429682812798890653543056271105573438370,3451289534462810363707493141261007271202336277467219337392775318389670,51426725808363923957346662557252857102202282924451435274748896,304684727138066730312483815,231610684213942018100837517532651534547285467390203463794072013448441739789288,231611678348552993829870688748916218360898664621861494193154030446648715297771,421294166408043714268924552526950655034686115563868904269900858348,3791480618622739912361560229512117610961880047,6277847101230150224255596724583347795539256969904213902322,6277820162831970941053008394264511169010638671755581768691,6277676490278799311199543769195905407983550996418374058996,3451289534462810363714435407853691947392115552250065473377183300764663,51428099094992280488505038648445280656862902527531224683594751]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 28819331139199298256110225752838107069583539762852411206606215977586127644503144088339207315306179308502185787945087660682258402809417835215542545769506178427294637152108439850890922325977713720996882869189732911552003231845332403596803689638884950013329777733340342095930426713971764753145428406809962297455586683864745174793610241630589684250279285167565299286281444682167673589847590318404439022497984743801367192991465306598726037300163479639133254438101087128335486297558613897626165497645542211146096837029846834351400387928622222485853924762611764706601665354309729895223344773692911277721974770469416934058074717971535750020570025426534028608002526694639434773704150619563030496740252727521788079923118448186327301038805156132269893502725031897215272702003249076122842491688044192577764387757010235903485689853272253441370827251543830838865165155667979532469625491206920383702677681082850712524518128742504839831742594878665278226822952311137955887414483262707671277960991820611362195050105926862927012883789601751035985512826767899092354064421838970549518623960234805960759701973041232438209537185042864086871795856546606280070867365523411535448311352722526928905713724378658255410958477568948153080574635780304590934800323504519574803633625615235977256658659876102207162076941795827905838006821125139774951063164752848408489713737267488898133907767010058069549751408299115574829352110939726830645922760408334034185082010854684862416157168649566922199642411122230662652733314921500703582358664692790026894108117521842424623507201736631276751784398684482696002134253877622356697727343592922363227796217859740299848233765013099735037449638452953016537136715563638914118126166945419181191425283947839257555995405886644732814381851953064404583422379380701125909407592998970581402627828450212224166874889434035580378232542837971399846758877671482333413656699455539465016877705320406355722567369355741115605430467472278517338586381255120951269856006893996015021246697852048248334467511050459754028166255691001755793685334823596970248250143603378515067422966743081439705736763126616295801980320341979478950354231530303270122938212460189884443842771886301561417326552779633500465061420583675497117387902119225737060673149682768495062989520528101621158306993586720190099547390860662151474172029562309154285282572863744067769829838681225878524259280632044893146728485748517201909825440668095139050964757387752814809040644924066246738693418245957059881080432623952985447632595461653448808241850839687889258959513946757024107725231753414701041866084174758275169669708935895671249132868957554920045999849710636317431816170406243659992977190306846107228976486219211908777328991168350901950462730782799717560476135976276655162514472645975300592293555466773413924798903357249659306554030624051708607884305689796356975503567422844297615710985434366969217995333461531977894069820554381712869780867991620429277578794547958319081)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421297581494720652073472207887599652489920640139377816965936497716,6277733361326726584066890441014926483529535266609989338166,309522645683349901532939319,28558900526093807769041019041924152,3451282953449015436259808860484938950284389807296382086093853460186172,421299188261113437499979773624125472474617713807505041760833160253,1140867475156832075394684963344079808816600576737124500513935993443724693521548709169858233410,28272990841075550347263360724979732797343798062524989277269157844345603140,28272734691963934294847304887229869151226874573659353128872126900786349127,421295371660634732424476585951173632665427932588618615398444483657,421291956108049218642898435684548207977428493230064533361595958347,3050424504739119251528302052429,1897311299071446528979638273452171159546866133040840055683138423878935206374982900,380875690648612671134071802346711766901983120487744392592142284166201550226933,2786699488393645721140173883791209544054339179206124641627658360202205767395853815,6277820162831970941053008394185272126163997802499465463289,20771683422316459934362984196916731,15543159554253839766168352444785525288648460382758665113987437472645505573402855785983]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 103910093055841728264343113650684062032185167993936144809288279451870712151117276286846516279171963616092381030845676725725445827577929017366938416090652036331951618873989692223550364458284789996087383936968365633030631388307283108400842912495385021363174293180541605007551070849983665182854963897592709038757812181388383038543874079492170622535499118736876082226626126213999462147827415554535764029267598793948887038899665077580794304716585001577585347020835652209113720076036137250322429090012636321331352134529426600236182902137042114129444458494263444463555328339022700865625305552183640676451916645421510538637980153939368340645581381278973501225860086198651462483401748500440472954111843615155434519163198903414400133844869339795204311188694995760921040023249275400270319040226660795628867083358835663513274770458501295744248348172569843641720226277720596700480798027526942551517179238098418947229317602500969140719426449395186029876801406977678014096972516481503119652131785570228052611641021219033546612300647162653899096695233844074352604804561889945545131719132859995249117243088847875356690327600356704694850814205716321356094799954200830933004056750593088542847919820718824610544862314750423081603339411002347372942760895436060337514283755723957522907043533359124383858543910199541815995297491819042090349879469252939852512331406486653570200055627198646685493735254655444599177327707104014646654015011138814876913721055884854589992284737920051594064297610513067791969440479518416749237519106299634413863005787096195256039973268312896865004528360421344952651913802310727189996819370790689179229715561893642117938442579133755092927508595915379095791493181566175692447130125170726042189423034483589967265245155812376289762013041306875991057888142392414001285116765117706431301564720651657660422788859063397146044639998915222425619832945867177283820206054510680375672983277121862824187377372354118356258609777554833224859327167925172928539132546718679699908078698135924019141322198548852997204735255486213143042316458055810689467924870690240707500442817600611126334961238234190786174292139374833023558961279850088273519843256573681735334547797604946257278716390659042862976006480455712185623562803675386267168881473828717070725090771837065138164279039394972011204906162357100454709146641939418940605949880416747717052934794870075290334239098350541469563634224683781135908163137829589771234175827824914813909537977808748671135412862247512836510365714432406640682578609370155219558500826546492874241143515996277019819058017262320165944708121250746564300151988221864460150266642231153330752407885501411281249021583645176614677926707627540336353273426828055409109213642149645618826479387439122751917544957422872793318158266749290484732573934024831545208522741944418095747962209817067947258868761275497851138193119188337776912008003113034865148815775974269952268364040642512)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [340167535111881979777647096787187115036855714691776006015720007316510971184676,189495695846290703951166037740674762169736429977889898345794649947624156674430685823288876,686226827128751283502579479436809284770314330772470205368119510628,33751197367694818747144025395971685,51428246052920659908210517035305607932331336613640821881620073,421300193136730745396302992310344628570419595438293492353893058158,28272963854800810671851019061555564288806295798000588312860772796617115250,51426725808363923957330326344779012294050228565409529689032311,1219687656266128356013880578235401487009404,2971255582984306988123725284989,28558900489821015503961362915051135,92082364671494876976240320940938712678578795759235,3397321908036597558812127498654412491495758012076034039277909734803093,696973397761173752458366480077894745867926,264782796915679820830590616,28272909954654535713513528281810250103930526250931303075166514917634131609,380881433764296431147468056715848476400360929570699397712560571550902780872507,380893470409925233890713342930072287532750004304746862866712774993149086844732,51426725808363923957341218039057603533127409042157256106231702,3451282950033364783011706340589685445602379688040388782859380360923031,43292821978331578217189451225487766074346522687227785688949771876956948377,20284826335856732030056890752550810,3451266495993059614882197117921667574591042009554241384135208018560923,281713662087026933195392924,421300393685355912046387913910030700901236790304202756055154739101,421300393685343939424974899153324776315087178513705734655762679710,421299991901715195330512974276746076345654177448926997951630198687,421297179612979258058597694719029203731152751089280640724258178976,421297179711058972674014581653963413468772538840879944544008718241,51428123552052613509926366181227149657163880136239937911441314,421294366931963374440822618130600894753710243134160529076448577443,421287737822117265059386789959948577388707598798866131227660699556,3451264843859073703462242887024679508330901711872284791137242388023205,11240729942145695721802961387562934192019785638,37486108081297681336231,51428270572849313762437713233740569977743509470368838879987624,11240593826535440930985218007192414953067562921,25679903520584933623722,33649041181183684429739,51428270683597158048271525288466342236457298032217066929309612,28272586392505585357729072690990207241999862835563377946825656412069087149,51428270572849313762432263398957851821455678041807060292519854,28272990796640298410424045724181641223320245135337602791440074634043508655,28272586390863093809240852255601857458299678039614018893021266749659465648,28272761658491815568159811671894487344561285032657379276117627089948952497,421299991901754106350105272236040331250640415768042317499654391731,3451289531248640030059355633008899930684769588918510975309029357569972,3451289531248639973188307705736032584012950567842964991038837742290869,20771683422307752566704254169958327,28272680770424291329634397460074380372882511596310432326232284462375159736,28272963881132700164955077006888907196391910476711419863940350271061673913,3451282953448108127062060631503958843430980754275184835355618273314749,231612120114222625308340608234492365169500438063838406383166684956975277459391,1267796896192209237516976703424,6277865060162269746390655855118882505530689728748528257015,295011108070923909943052280,1043086268305198437573670874330325172409943733928719910643311966707193949217193635649028016127]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 172088125425211526946139588871285957045499958592352076226137898596038992320578634391289915369872899186553546928835332194889632751906453944967337124874959413255466633850741830666919101034440671240275214666020827449601288704012770987456541065693606720979530584700136256720507159884928401575946283965334319381913310059810591618442958043919947336757310784317067578715497098315742716469763986518023186853524525172715983283042703861672696019604902650227946217221234538152237715060984790230258416507151237195102235277473308086211789133865666157834196673560850146356403023743393935379153508871973466503114844719097905011250082903211549789096814516960834724869535304370922185801656762401716635544673761642631029569904374060172302218067045065970600020312900178493181469615996632730499010048889208832044567644696254129010617355284127181501317342869529146226313495299095993070792741330509843513962995626916046611897479501101064568887688693267286248559342501995543545416175663798213530799965220413094169807382332776618346536931550276126402595061128618640692879343582280005330289019863892711321121818195589162597432128021563192516721095802324554286575088754825011603654388826511150928077640002746465561538587563548735040688803358936109087473931350984847417197007860473767346192317617740282471619566653262219834064878235845254765622055228705772317418774745639590858679379935284392933663780404820973791239422742954035765618857939232400218918259688296663189165379116851367438763000785723719598706900871426501915890151514789631555881656056033355852533636439789638751801057131579691285196779509858528752376284385698507027392960450433601509697438448046291982110776929056923336379194117482996214454438333606126694579101909778855150144337047398546347054120711071494650114284800822993695486803548303931408087710678804807202622215843512150655772957433982838346181789241676730515047280462072553436820388174875507911254490477852779089246816306028853090837822741179770867388371636464405610445247563168044239927641006958502582301740598582307547535114209612817295361816720600784665902853376192956956173778232796454867729884108445265787518949429649608193265310083143656081610857015113283845956528696389414265631528786329047113805578857220485228686462508405889621711267171073235498138399660690588540838873639428338438557009256201917145140598158169358624166860354393197622316207089208690779384735358934682896639127920963519067272149839772785954572002267500451900954392625413635659024935724483296213482944527245037177236812158497441232624733641303997118984913365283741985688228768638791461952911258145605758986089317707103012155502656068237895227495824533952120283769684257895094493700961031759944783931608858494969981297739888573227488992264072164252454051008079620303769900395944112471288320324663921827965669438445362338216697080577474645610529667707126805518925954142934426205131340309878082090844805725385055617414768984756330805957609943615625896668270711625711062032495015747795287946958606962916959317141496055722473971526470589157871428495503375789077071696051387254999968923916)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [696981373372111472629845386413493019756550,3451266495189517032966740417485485327763157493452326187765946788005898,51428197013063352199767050899862584378008660106526548646873231,6277847101230150224255598753091703209191941504007553337671,85080409416816924050583072811053500747,421300193161250674050157214027460397118832173860653113726634740220,1897361962638208712779454407954178903811294365921517178652202794907947286483880446,231608033781557193930637224309310303925138804252005334892549714991457657342463]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1874542628428546792887657640013768606315534026884966650918836327364291232544796267089191197465524109042248087533234823987921465627996642191635855478545014925436353906830269415014005754292296104306818407902529387364471361653948703403981023603173706583530856311223777316578019251772357230260996283438723783439072950755304561501679639588332726112277369954154788407222733081932326615919117452055461377625208249267894839785978985881412767122444089306291074497562635898796018241769027898677879970832264938180055667572496619359520342914651643144949993944987277202221450543936063858296419367052493821798885774467102379925004858880714185404524850629706859648074695162751054224567268680149139192890490383667065501730668618730416050699106790827791700931038215263712852642540187251950467801317865625573372767483156584214819079395612665174078458491283467771554618437446469860220346601242522635122625936025072699374350795029352755660485679539321868279716996451465745737742224634995802629388749055168682134130187724681503456601771050679672721475504261746592233673515903732443560512639227621847451547405198862158508976536107632918101370192958097264110324056130409577652241473588109938447905279185108094387438824618872030547795849592313247533662606463618275923205787890269814268238643769767198899887938825308672937636319639368866032409756291776236335587337181092180251612439895234231018349431422741837333549354821118828273553307679121935359335983188487181709073745435391955465753607541644192426476707286140453475433036112325730119123723123320772170744376287675217905373626870233344312985090879168113692568646202798489715326553308943743681229447963676972238181688066557325836786259797482889627725841379275295721784969086070816922246375494969084244513908431853565502473548194150682764421179141486631665313631087180100564276472078328075947747893310108549141827326915963738240724636621395319087418116214069255304245112209647270367879728387762261286985981638485082522640661977215769223498464524587373158288695828565287933596362624685518209959152959050709202597031809053191274730089992360844598309562241195204271847691308246393754086701614937336198845558099739990438701871455642458244110955308054487500345885168486816205557438997141653257804786713335269376246216877975303100686834997408264829050770088750477514782710051817652810740980360979956058227967372256925074957023530565810162784689672470744624277823821987232060507626851347423849469895976484121084809277812883837605655337135180974976879288123082587009118645795243793608676641603088052175954437606333349601614080291973788422393792577577691574952551787427049952978537964476519911905346744501570127781291122758585851671390979460456954165290988498904006448575504631333846296447401581778765956932904986678058584256904975096359379459630369558025272921951106083392294693514092074993537445186922196417852653244709157925849861611334792550733118336680784)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [35450820426264574396900264930258098009230462032191491935585454914553170433,6277862067006916492701479130286324249334529120055874996749,2416723743319369188481472023060,6277865067104536339075332044898157288376825713156510632762,10385792179645156513637660393425723,83311302999277451724913467408498850229857698335639,6277865067469911748408057774449078496555896468070493768670,1897363773436120004082780552030833669521495837784926377431895725910204231061523423,1043089252487465343684167835398453341017677487574806648945936189296490873540760441438654614499,15543241085457250974210151008416216135487547499814594416519105045030925091697786276862,50222846515959535113293792394290337503838056459430044669594623]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 63591282616089945862671000466818924658063303945379114551504970506424511120107729351208899071850503120660974432523357266681596473105317271236493545627115138303916600667460870779524981796454831082077839145409965425838127311767308167989463446731953789097611851203096042131893500723136423521253401278180260142742423049961474508876368866880828063913084683189822088388120711997766435451072057648956924861715648972109593367917545529024017208934584474504737486586130749624449131986306721678389994042845699689708310435249074265115455266275535691211317965838295898652897130475586404555907199711280848933376063992786476163857837348377018381384964266336673518456589358426994754061792202737843802536836758455217504100175746272027922166468393310738511447194251429322155676194998824694477903308551447203634968498641393590312064776260220718742990066857400453527752595186865487092977996119299652606973299166433093314996754107561337866919204335927229281511021013722331330600084875690328164746255444654739073730492271631113037661412887021041908310179847775561138155631636450064822642981179417972029261663334867771143342766162200113182436196669268035093878695049803282800316069056443166186920739721821691592881191845608920401222219138598363652572844519231952725585360630403212673186802493034799758392238516783379939353704662197512181991440124996768108494521382309036058110794563113968143134019610820924553039308224736573303941713687577164259793593482313924236325509651800743254399071465937654636104517900673133367028774900730205990098969444269677583251318461175684005550785297748223846836676513097167769599191466921404483619536384186126516841404006934425273952003219372160937332757888225247213061962479836850678316255737893352826312181924358433538603758154013613080643925262575669489647736933940504736162181316273629088198564365180298467639265963278253856855885004200173235833479295506887471758068765535778826378403152056894780196449750086602068307942950622580175519147669850676104051560783739569500024332024433498104475756964457845129058042150697564782706420359558764523021625402926097112395486687714033625672765233229800354443443998046018152491554782169389086929552035867554695622440378654158947631714841943542444897066867286515037879045950088193493009123096319200822814148402756725045792643655179867259729557559076408003099298930164488885481915337980121138262443404044750657456911224686889620638293661439521888218443591874592662932866359817019818303905874170027009394067126288301944460287464766676895212759703623992956974607676116961659524954910802910390912080092915313297006329075339756067956314210141928351292628246011749846347767673101048746157210746337939690328020980229794705497551117351962475087091839158134137598120312553784546270638578420272812190519244536587043908029416171063979664704175063293464169049544565455636377073540107410308538728093365165230572079787428531789947408484718)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [766340949726839568651203077561435101207740257582107759,232141651653569310000335986,7871663415818147412772513000766135304038082924648386710802,6277676490278799311197547087506359497328039075843519991088,1222348912206626700792463979637758607763319019089434241066233709411797279494680035411340971318,75733233012195195534226161148664318628335396293222331445071177,3451189148238784635358821290970483889509939484272556095283945239891416,4697515248491677906441851472543227234206984303397898081311526121915346302415275290280709485760604779866934783]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 34203814204923601234865881039789549684016812022879820478033711487693582000733425852267033922636783810933525073552908897355793493664450722365666975638484388746119112981260770094035374347943868657339705255494309887548732003753607035097952335931123397029085690385895702152398359714614012128608388872913662057117198062324084077084856297078555623232529325677594169767359499049062685514114843698023010768702646974764750970732377950988150694791060917691077775501911872351614513563855285931879843648990017597485667092935781829977486517398561928087643861708674103586666531557495779356966094276622428937200176951358674451017156400808537812143014784436565559994196112700675487688903755770919117639714058353225847540942679753329071409704282638289422200967323310458231437049086194068621321755867671880994695981153208687579258571821221203055044449357354487163304399763827537329377156143852407050588373931535464826585954459221541490933562293978286383086309746838585669092113723788226791312791191667423412863706975575654102295879110075951692339122119031083084589050100750334678808396805484175780788466420050411313772682775567745552888744667888657755374487070749658318906462147158224255686902970666065542648216793087962574690264180703595608554726263174456540587378168803573386903756953135802046639838449481531107249325449643149610942552516646235198811394282640672533662446645314609639324016471229493911905303629441540130462204454406688155134944571077276318952226622220540875004772904747739534125115595246144968291968557285334055855855605461506489723574765028165720572578958115935394053169985593947686078860433057633542743249383573059655787437947695760869487302293585913595420559772045160203162883580201595140506246809121549046219556183392956995140904775578188278100681513796414749608228977295525511745132733181125605009954525169176468352980325374679115723585340358006742918812230280013688623783528406452860356731282623825388596837878072229753070892973559294125156444849342028861629773068536076184805445139151541274067356484034742936669086636256892944669464255757530321630097329842348132502331919085751153806927477914540015104122809527928480596139733001442016060043901148799098531083338700697063492693952679359858336134781135827303303211172844371865852737073672809653331737604056459338204399138639491824054029086747617611394214179551192865312420191034465094264414862296343447775946994163974906520869730213777129626312371048163364663579427361151385689274196203198022950498304235470314554547714896558008960109940995604790649681559600414286452681931037205746165422910382620157140910258415221304906606160375414146997508727908080677929429826528279827374143875272388249218551102084816866744909580041791628235252603746707163220627765329135071842920391391205275732610514764999739754781237455343520261488322354317639948)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93544669304472197759114907488688469125610473442872]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 57 s31 19968 (Replay.Compact.unpack 57 19968 22587302925677465812267725822714760406826770626504990281874015216374595419177744690836667643299966564564381426290619668920470552596979267774820257683111369879275712767077674701479494351792787239182242648604953365274016400395675390915731597742175360047784898654864036455434187405921761167899760867169)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449657822850820930940372360239131800895488 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20024
  rw [show get s32 20024 = 115792089237316195430841143854647028449657822850820930940372360239131800895488 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449657822850820930940372360239131800895488 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449657822850820930940372360239131800895488 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449657822850820930940372360239131800895488 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449657822850820930940372360239131800895488 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
