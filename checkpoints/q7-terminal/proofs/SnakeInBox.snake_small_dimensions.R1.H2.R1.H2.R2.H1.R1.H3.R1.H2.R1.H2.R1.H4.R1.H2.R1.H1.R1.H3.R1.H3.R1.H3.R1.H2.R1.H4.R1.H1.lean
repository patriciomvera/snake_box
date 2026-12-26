import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 1138699))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 112709673787525) (leaf 7527046286980775231620)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875))) (.fork (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307817394325) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 50029859676187) (leaf 32437539397651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738707987) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 8043492070650799079562) (leaf 33537051025429)) (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 88521357582479) (leaf 122606218076311))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022470673) (leaf 35736342749213)) (.fork (leaf 53328528793629) (.fork (leaf 35736342749209) (leaf 53328528793625)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 8265006124671624773784) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56627600613411))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 100617059377319))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 105015240155307)))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458762415) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 35737416622121) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 97318524526737) (leaf 97318524493969))))) (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320616) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 101716973625493) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 101717107859607)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953443865)) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 68723570745373) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 48933166964745)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163))))) (.fork (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62127843385361))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 63228026183699)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173128) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 1843297) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005126304))))) (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 130307766132933))) (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (.fork (leaf 62129453998121) (leaf 132506789404901)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 68726792478765)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 132507192090799)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 9445818464107210014928)) (.fork (leaf 8892402629997261095088) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 7718330451) (leaf 7718330419)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (.fork (leaf 69826975260775) (leaf 69826975260759)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 136905775456473) (leaf 136905775456441))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3424517))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3211535))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3424531)) (.fork (leaf 3326231) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3326247) (leaf 3424553)) (.fork (leaf 3506473) (.fork (leaf 3522857) (leaf 3162411)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3457325))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3539287)) (.fork (leaf 3211609) (.fork (leaf 3277145) (leaf 3359067)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539291) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3457387)) (.fork (leaf 3285391) (leaf 3342703))) (.fork (.fork (leaf 3408241) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3539313)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14228185172))))) (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 13892714512)))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 123155503644696) (leaf 131951596797976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [44, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 1 2 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 2 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,81369497767950,310099059052559,362875617185808,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,59379265671192,332092513292313,340888606314522,464033908625436,340889143185437,464034445496350,393666775060511,464035519238176,85771840229409,94567933251618,94568470122531,367281180872740,376077273894949,499222576205862,376077810765863,499223113076776,499224186818601,27651248170,19596021803,23354118188,27649085485,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,178140481753145,195732667797562,230917039886395,195734815412284,230919187501117,195732665831486,459649822396479,477242008440896,512428528144450,459649820430403,512430675628100,477242006474821,512426378563654,398961164933269543421546568,55572861001,58794086474,63089053771,55033827404,58794152013,63089119310,63089512527,63086891088,34536232497912903700562,178141555494995,204530908565588,178141553659989,239714206650454,239718501879895,204529832726616,459650896138329,486040249208922,521224621297755,486039175204956,521223547293789,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,56109797482,59867893868,64162861166,55570829424,32174977212080062009457,208931102888050,477245766996083,490440443531380,543217001664629,477245765030006,490439906529399,472846644777080,490439904563321,543216462696570,490441517404283,486042933760124,486042931925117,490440980271230,490440978436223,481642737930368,34536448719079703908481,244119770468482,230925091967107,244119231500420,512434434576517,525629111111814,543221297156231,512434432610440,525628574109833,543222907768970,525628572143755,543220758188172,244120844341389,525630184984718,521231601340559,552018464051344,521231599505553,525629647851666,525629646016659,516831405510804,31947657365,33021399190,31410196631,31409672344,33021464729,31947067546,31946543259,33020809372,33020285085,26577834142,26576785567,66311590048,67385331873,65774129314,65773605027,65772556452,67385397413,66311000230,66310475943,66309427368,67384742057,67384217770,67383169195,60941766828,60940718253,56645750958,302267762492004626020765871,274909317206192,274909316681905,257312835670194,556419732115635,547622564827316,547622564303029,547622563254454,556418657849527,556418657325240,556418656276665,538822176313530,538822175264955,538817880297660,279307900653757,279307900129470,279307899080895,560817778692288,547623101763777,547623101239490,547623100190915,560817241297092,560817240772805,560817239724230,543220758712519,543216463745224,279309511921865,274910928015562,274910927491275,279308974526668,279308974002381,270504289997006,560818852565199,556420268658896,556420268134609,556420267086034,560818315170003,560818314645716,560818313597141,552017925607638,552013630640343,25962752060549764190503218990452953,33946116849130403926236,35421892403824187412703,295012731564574974149791969,218841106616742743149580516,309522645737434884140306661,295005647204103767823323368,25962752021863695240977312612389102,311907879299243541086212336,23909610725211147210993,2416152819,4026765557,6174249206,10469216503,36780085497,38390698235,40538181885,44833149183,3490025729,4026896643,7248122117,11543089415,37853958409,38390829323,41612054797,45907022095,402469848453392,411265941475601,398071264547090,398071264022803,411266478346516,402469311058197,402469310533910,411265404080407,411265403556120,391704363136410020340699417,391706724319651455163306266,31289353326164871090459,33650536567599693697308,394124871286943072905269533,33945864629959086248222,191337842970911,200133935993120,186939257491745,200133397025058,472847183614243,481643276636452,468448598135077,481643813507366,481642737668391,226526510551336,235322603573545,222127925072170,508035851194667,516831944216876,503637265715501,508035312226606,516831405248815,25962752060549764190503219527389489,2525699939344351588937154498866,37635807919851809476918,93181881081063554290827707446968378520659747344697,257527913381994995692802363,2079965361398734984301899256125,276870726549865660946780479,3179184782133857213496648732994,110876397892,114094936389,4209126706414113260082641113414,29856974723800339790458176694391111,461828554846805744978694473,473913975381508598435877194,2476177510334555939557612818763,494455678061052546466845005,23041778044314926414897535674814799,2060145022143449308805405741392,2476152119350389026210031046994,2476177510334592010144664064339,116243075412,301056917940763964056211798,291385511383846930658562392,36750364204313750999386,20771653705709708026163038458679643,461828554846805749273661789,295010370147117758516138335,19797493857452180194914308276293985,33650536567599694778722,31288614639056880046436,3268312835528038054057002471782,291386101679666085457367400,297423793991242605182685546,308311653576219430940381548,28042366043830084112750,229723062631056051436032367,102284431730,3773395991840173693419877044595,696981374102783336584288512231770890441076,15416443854579744614076152982016373,110337495414,478750269027835068952154487,102285480313,696981373615926277934134157719443315626362,37783490022612003590525,301050571450086497807700350,308304126367774272855937407,2525627403204806843238224007552,2198811231504886504404969623937,113022505346,27747218134252147839364,2535609513438380717716632736133,37783417958417406103943,309521760131528172886528392,470287788290532664729211274,105505984907,20771653705709708188292620749050254,67797605706495997883648211980384342418,309522645683378482124132755,2535602259293131225968621687188,102283776405,2416744297419774144189433155990,309522645683402684265075095,27009186215327559356824,309521760077484981921517978,309521760077451992008266139,170161387157184808187556202357419348384,309522645521242297663721893,111948763558,301056475002715806500065705,309522645683343297752043946,309522645665370692764242349,20771653702081897369456455469699509,37783526058004213338551,102286004665,37192671763905632932283,20284846164661272895010267336970684,111950074301,309522645737421677652578750,284130628156466261864092095,37634727005355653272000,301050276302176920407773633,114095002050,116242289091,295012731672674566863458756,2357267556681259363553881133509,1881880445346907620353327534534,309522645665377284733538760,302259054529800367040696779,2535609513438380752900200042957,297430878405763610013012430,309522645665335495506235858,2535609513438380695726400180691,2535609513438380695724521132500,2436495720376259463441191571927,2466273982050450724810612576728,36749283289814641971675,302259202175839138057359837,309522645611292299977789919,37634654943360616010210,2535609513438380711117683921379,309522645683349892941976036,309521760131528172617109990,696981374102783336584288512231770889916904,37192671561568915329514,302266581756288516842918379,37192960000856571285998,37487819638276377055728,309522645611314291016176113,304685908918637764114682355,25962752060549764298607202233389557,36602664210315653419511,29856974740725743986936144111047161,30830530399284500837764638853992954,37783526084399740719611,308312391481982579375968764,30550546517581829673469,301058836456188620449812991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23497622184524460688596019345977571827825651084818725912955604151886613694829117147694818514769756521478860667239191710725160981369579135987148220980841665938880573834950391011744859559607590809476764859025671860880062914983835801016015235378155261167917415700899541633963829962594554481905601517914341337938075399438226110960673582758934765607267980504706570922501178147021841616760759534337605152242982062784520530418059483369693995668185744207233529697397584669035158697166042317332972968754361497638988557108710009650250300674556379472672496652993264938757646133060359556408611808740334921731989389369082643421321130827706043014653907971471896314465633295064631507655060310444603759616665815203882571178279477086974605830321134511860128876880333411046396487598364736964559638787557276996227661311239731998395262548111394691949265364610153228148289906994775167587356294813329434715670260342645317600105185555963964204089731836151806039785121502636169489016158423274390464811314646091235992119293036205745065842129148161575391486378365377679514132549360101172913515183048046201889469088619068857986698921847300006369725282076934791166953054248108082910233884714486905878589773842715601943442433757013940147105343646577462534567253879765291841049848505381423554129354914724035247315770636320238211069948347027134893142900936049626289019532602050656439911474408683659162791555452203188684680008045441613667305721928967700753223684404026737567866227882541236201675848113821604317243208048451250911797486680552048457437627921099007161286036344146115474629432363480713138168924862784741165690341021142377455942323198426272406477576171107281418481599824656142858326561800750435544182819850209042263697531899568692595220405167071096392556859975428562274306110052870100276780441676795959217584574540651907880646303539249785382818137237431375507351530125678893952879778519438289696675166348435605243610679899820957233400848499669362309697718527613092692022821513053333004967655799295277652101019888024072457684794626946563412274721963731069230233104420018647736980209514767400702766610301782797965070781034164753310015381319662191494463127663520168506588773217456732802456197881621289479770152944256200380101905463145848822143332510307615947399990222459799752990546621552853248426186089502351582006510041343279108286454472759271226026148708543635211002968706097417165330121226811864254742523121846294975768654470362458489663412313135690358933367004606832960055915708723934288081145042460014972981820294458420100950732766960791661190061374508112156029844461075613548843315598336445080363870341444707110966856771725936322499621702363196230483918182512713013710023239580631335761087149186662494216767826777996454204057701082359961042172761578072391993450157574246996875704974839070368827677068935453362578780652276791000401163081629179395292136311325508793551839098189597567123747499704913226322991438983318030815185458552220185947017016568805485399938401262828804366137569867541064037996858339339927337599865901978449825401891949336549055192472948330637875498384052762549412766016143649592078063848708894763476210010166694763238929497003251280846648797566354429298722915727601470554599799716655439097233128113772352684916968002702536282038045988419685985306429130326517482176633180622253812724750666686736157853629583602484362173776535490771777480976854147216609263997188473135696498074103263248926877343069480672764881186311856184034690485767321841419318519437865556245688405413124460083472605366545893534629707062406188867630511843185962948140953869003313425243353872496764595771309428594087236281888119492995467003723681578025890228772134138208676754700891534050581083414972943110791327638047042027101159939530039668930767384521773890889911544017382992558834550110620348660769658299953236398791868798398499036101534476195589095118139518532713865849319393581466912331736472749148137401454890853790708315598861101662848755535249144034916717563252331778039646284831535602781938077670719819510608868629178186665408718415055819352354115970381639075001784040852625365337577377750478539344653510940781250987335239674815451908363690870492566891343898587419986332295017311596085858907325040997098221817762566143949151941365454406907650708821085039739187150652324751875276372750205025944796521478481895578577409720652190005170245669428188943367051974153464138694658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3773395991840173693417729036804,70456386216624323759461067773664432648,309521760131547963826409995,111946928652,86177124877,2535602259293131199580342620686,115170382351,94768239120,297423351269384840449135128,461828554846790351815905818,30830520495764186554687255288386076,479948568225676996370371102,479958604479581744309408289,400169500385016218778800674,70457359891139638563532955323616924197,110873776678,86177714727,115168023086,308312981777792938081489459,302259497341767518455140918,22716853402797709424417319644860984,3783299521304960605267365433914,114097164860,2535602259293131190784249074308,195868859424670205243167370,227305210955793596409877151,276871759909884336914338465,28558900523671824005096054492926627,3763492480676610742045980365476,3783299521305122734856098255526,2436495720376259463445486867111,3367345621852282965716307153580,25962752021863695313052498836361901,301050571432061101766021806,102821302959,301050276356220114594730676,3763492480381408725488492253877,31289353326164871647926,25962752021863695313034906650448567,25962752096817538850997489246409401,111947453114,3179160593728676871368181158588,309521760167611944681116350,113021063871,5575850602598093892719091464805437723013583556,3763492480381408776077034001098,36749337333016075899708,257527470516024240295744365,3179141250915274771736566305648,2476177510334501825987165655923,305885979580639835958940534,305885979562621034839184247,114094019448,309522350517430315079471993,113020539771,110873252732,295005647186089369313842045,302259497341767517918794622,305885979634683029876970369,109799773058,276871759963934130317857667,2535602258997712979467032630148,2416716485041508486718147040133,309522350535497504375313286,305886274800611405442913159,51428123498174355560497853289274422377373166533535866087707530,24015403004543193405155310282773387,6277721387243722707219086764707479934765730515272753648528,162184314905398927747515689559831188372,766323411528774744531551329778868350175621271467758508,2416686261748444168401519416259,51427093604300576417538758777133257436207000380838646488404969,25962128096456232362637552994128874,528258391023605313887305605470816326969384229417037966504146932735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 495678828508728737475333571356067536772884010299913562041663543616427093298365804203399616568574676785942482211119560914148851173429770982712494849345754778486946075446061384298868440873020613060906840663604964609366327602897851995300791405331777774202895500639815602442717380650824627086978951287665332922079431101736190179190906618039013409648854381102525082335189221540834572578454032684772018162539352831795441596099086761264701129644414117600279001399868154430519076149118691059752493520925728797185933544739287601515920001561550741626182208811669862934359788505044521477511245990440278770994991518538354386289610198045132165409631011830351771655064905366807099450451844942904569069621116551886331845510920542325382428254086716888397890586629985559583929106292163210245264773523621470139607674794661994446805954211617838866304199910814621973040877304029759380467811016480240976478778333002150120957177703180675573536883443435259273495571521182922703328667517407159573640623049332438449270142628513815058884568894630632045027746968429548467917842628948230623448561150157493390008060703306139904505008592978413961419367752557948902950971627660494206747312786509352287898277300323282063229567990944971060682401683269747925061316950194588280747201745937314577522526374158105220015714326392790315486559388818444091078651746025247849981583398009520818638654206632221910959319746006205387949616279008348736951881235081751772219209608409677258547521676005739289012113284858486239194289455204750286755463914820652249087146831093092538267367504893773940881733044128114367996754972956759858605736604852382143816283033050856447437368737500086197362018927494320791746893681431390493864821246113625117426255346202383777162975317634197730169999589261183137687432884850502476254576801718798342105666825084982345749836417700732277654596016600652805678377300035520507954650906904080145372688317394177817439933259210651296549444362652612813878854776309006014695029515278411521205435135732864632505198138983918672883959246556785651177527940697007870389858863178228557831433376702518670030739739157289265411118112245865753386578969629425848498852084142261685610247396946532888473360919980784515151622487655455562110104826320744680787200108186259091513077528775726377782134643379181540262946707496667963101304751149806341509369360170555681505197695988102290345193354684185013755851823840520147777710712193678460313238629551690483375685533558631851598515825762566194404954038619946307421452647828176353401569129645529541126158738039721966622374453900315187864709785133609071892883097385402388189774908520969765383010484850944899043379895617567446593602507904005373337163508185989020776845836090533785386197485103106194145679420086860812251625361388689439088137974727516618420042377052940359378813590754434649000998977312654234259926046813283762927416946479356320764379625717409075130282501884943727945875293064371672098874686952983814726241129106441441250189248431503398041946544928127570671910982870191310800851855808783280689459381643943300127394129629989127647984881297864621958321547367371442081337412950319283917991935562494650262132162862354785388530)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36749283289818937463817,309522350535497500080346124,28272869506508619188043894989731356994679312237275812246027653777615393807,34831632655246777521169,696981373615926283982748220930853237167123,111949288468,2466271563903663596975080739861,285340734711801393967174679,696981374102783355927101626065837685216281,32470161148251430589469,99063206942,696973397761173752458366480077895551161376,1377629194593440915545604265296652741776417,29856974723800339718409370964759586,37192743583977506772006,3783299521304906568672933286951,26043881735241000870702729293337646,85080896283817780883480220993607144495,696971400267890731298734947268478200386609,696981374102783361978372380764608531010611,116241962036,299849023175008303359235125,3763492480381300689685440238646,19959772940113096557003625862894650,23909826915584906826812,297423793991242611088888893,302267467254038449236808767,295011108088938300936131648,33649779844097590301762,35420667275173707650116,36601258895891119215686,20284846164662158320711406885868617,23909718829193849738315,166172485690399667443894345174160053326,696982703574168056086794574960264980993103,3367337156862788469287585190992,34684040540910610682962,33059484033738884518996,3773371812585659403318149387354,1361288325845743537990507529104133618472027,23909772878986988360796,32321614270791040504926,3763491271455481050852513191008,24339961183164980600127593654916193,696970071039894946381681397786508253992034,297431911243254763545629795,37191554706249824998502,3793203037191682791817545258089,3763492480676610709047746139242,32026394321216353145964,25962752021863695313034906650317933,37486702611429177889903,470287197922664710911759473,459410703171527897864082547,20365421132186129965482570888615030,25962752021863695313052498836493431,22717170333583424789525594193958008,680637185043761743939122031412482794525817,304684728561435151883965562,1897367392601570707298721334139988367653813889793293290478750206506088610652918912,25962752094399687247816819125556354,421299188261089481661043833321969467642398313296245868877300274307,421300192842632296295466566183147305086218030123206751529796015237,421297380676519947168488972195113202443666842920824451785823261830,51428123617904954240180699472587663322058216109051447817966728,51428270737476877365511101873902269751739843508007177443775625,51427657640486404352596015711213573893769124411931759018415242,421297380308646178977618884640770710788933988364361206758038738059,421294166408064674394611732180755011934430235774412374075769787532,421297581396640935996375266768477891383767221131048910947993162893,421299188334685194986650808730570232546369743334042693740828464270,421300192450265541501426786246622115035871958104964624461304075407,3451282953047354493963411872698887899270287062001327008387415252309136,3451289533659169627246710047771254006929606537195229951566026111718549,3451282953047354520897425502452273828172543514812028251173148200703126,421299188530832642096266301923065986929378645425480672800918115479,421297581396596029166271195502188565704915620057998631158571504794,391706724409732243803739291,421299188261089490795473689926526071933784858969781396763856245917,3763492480381408751883483223199,3644650234838908650420291540129,30108185147923100734626,32173968282603196322979,33945143970446965806244,34535439789602838221989,29517817271173190390950,31583672463447323907239,29517817253581004346537,309522645737445879256585386,31436639013189729227947,406215605132538870822868140,442485446296811935570007213,360275538129070279925765294,336094070185619924984599727,355439244482743809409619120,253902021312832249476519090,406213243949297436000261299,295005647186089374683272372,308303240906033340366492853,279289906697023172663088310,297423793973223807016080568,3763491271455481050856539722937,680645825512462633388560897749691210175674,493257378863210619048629435,4278463442890525758129441543356,4278468278593876283036271449277,4090301392622498481251604567231,4209143638755366494641562391745,115168220354,113023030467,4169464264581917168233097630917,4169481191609535217681524430023,104431195336,475112864947218479671547082,475123491568991181428036812,106578547917,106579530958,484794307758040261008233680,109799249105,109799904466,51427755732175102684135038254266309321927982735162817146426579,51427755732175102684135038254266230093765468470825223602476244,51427755732175102684135038254266091444481068508234434900563157,51427755732175102684135038254834226694350543790075539375428822,51427755732175102684135038254265962632224144162387986108224727,51427755732175102684135038254266170672643582772572028444513496,51427755732175102684135038254266190479684211338656426830501081,51427755732175102684135038255483263801667397243641851416581338,51427755732175102684135038254265962632224144162387986108093659,51427755732175102684135038254265962649151024224486049228690652,421296174958002392277311435502386331211375072505143354153958806750,421300192695449857146787360282412910007049589919974938359584691423,51427755732175102684135038256213430547398857378903952462877921,51428099059071858264658289039409625741651621526289678980781282,421299790960938792399218474791889824696591918740660408262989878499,421296174957978441188434233378949362576318790746408710696468223204,30255578934535570724069,34682797512225863111910,4863988756925355241,37783417951811477476590,32470161148247404025072,3451284597949457225024803398360980473742256239417599601668041854588148,2416677798529620899475105158390,295012731564541987458782455,421286934304043302346079750951755154060432683007602167409179268348,20528027078161834563482740957779198,291385954105665107338073343,51427657640486404352596015712106217793776712137513820320863491,295012731618624756815860996,35569448322215824233734,4288455219806740665758913664263,421291755142707983880552297323003220527108653465759305379032765705,2476148492572930182314990343434,3819512132756706572,2416735833167861145145346495757,2525695107773648276458404779282,2416739461273719756116578145555,421297581494720652073293791034315587450418190759930033328958117141,51427755690265081687410781752577307295232283497652216002417942,20447046011897116604632826269275416,308312981777792936201655577,459424427603199320989242650,231609027754347600564018596050082494857100572594122449466177176145259471475996,231610021363178727190768187981010170898043622528871035814120161598295329215773,183777976401605026627982622,167502525477800362327216208234809529633,302267467019820483630142755,302267467019816075650635045,99064255786,2416735833167915194939288753451,27156778182317086840109,80271873326,28272707685934903221529323110547003010624459422659699857777910745968579887,51428270749450960280163189482745049682664036005006033575384369,2476109802223759500195002422578,15543241090885557458686645149376828277422597393443000287509581444368926628123394348340,2436525944407211570107343934773,264782796933714012697236791,308303831273901288814613816,34978161647371867460921,295012731564508993519981882,696981374102476294813105850433238800831807,421299188261113437499801356770840839309768915267058459218572907841,411048357058066173695497540,166173297343346817027320409715485775173,160190797717480926928280161294508758345,696981374102783355927101626065837685740874,304675870953345364148524363,299834856075418936533095757,3763492480676610673863373526350,28883389355890008650011861386040656,31583672470044662273363,2416730997464582686614689027412,2436545287220307378776486647125,279289906678997778231399767,421294166408073653860671493248284455374042444617285140125313832281,392916535835196397548016986,6277664516926457055495536808305293358592799689746791961952,6277664516926457055495536808305293358592799689746791961955,32173968282603196487012,34535493832798366831973,36306615475246240863591,51427829339857761280817922616024322795755002625559817240876393,27585225980556892053241344731944298,37783490024808610927980,309522350535433726526887277,305890702469599640033039726,37783526057994817869168,2268127411667122595333709862257,309522645611320897482626420,421295974360472055560578766605162014804693310103405544545985664374,4107742508908418423,3451251684643919728024235150785185807570475522616736489980505036330361,295011108088942715088803194,421294166408064664894806466244801987168028210829976383128551200123,2535609513438380746312258524540,37045314008291889780094,295012731672674566862411136,32911838036754411623809,2228535091959916952035344520578,2337507670653596706381431477636,309522645467177110828193160,1388516896887678726222996641882120607733132,28272802062207502475720532109208340790232249085870720348811551965361116557,1350403942564537833399225782042702287705486,3451279660431228163693275730072271841805739745381016392882491036177808,28272492006361566016410962485780008472147266154499601888295768444875216273,421286934304043297961441034493836904069746657800592522673392620948,36455018197933184128406,256315592694814884812985751,6277841117842402390048652537500875976285606783761651766681,25962752096817538851017280992875931,2436495720228595419067758450076,297428959638095568348845471,2357267556533577324573147829664,309522645611320887280113057,302259202175839141010314659,23041728512206245164304390127392165,28272734687019184305202266371383704597069304212523062950727205245707785640,28042438110221288936874,231611126141420700544694368520839194806816614369494056672161192308400819443115,28272923426401752303192136891290045949600155911726783717907249830065771951,168822178809387606603971444087015478705,295009779833293012843763122,33208084954392925541812,3763492480381156550297638573493,231609579934491972599792092787016863832572066675507941887478013214921302382008,22067737067318784428360186361943481,285340734711810198651147706,259947093583189105867265468,2436561009897618968197820126654,276876482852898333780481471,275668145689535280325760448,290175255524937218701301185,304684728399065841694840260,301058541308287839143499206,28883300220580402643788181124978119,309522350427382521721099720,229723062631075845329589706,28272909954657348149219368747479826248381069779534196241346587894152598989,34093618750726335108559,51426627722661536198526880730970401778071280771729574425695696,421299992220591016235117341177248602937014236775559441081621714386,3892234614885201898028365321684,3451282953047575089508196610842111520736674477979400305312126152381911,4143813095423579608,20284687688992545070144558971295193,461828407020607583086941658,273244834714925284021343707,28272909951364129102447242089873469954292786082028302468485594807142356447,3451282953047182770649734943294380424123085516025387827930105987896800,421294166408064673298485504182577823281666611237200109333820380641,168167626213903181131345639724951934436,85080734004727866412416634278225384934,696981372966780223431342817348940668376552,309521760167550372834743786,3423140386208716268,309521759915285021760067054,1897362868810382405861343055045715412951075962134353488575625208616893372215236081,20040902584573217726409714872489462,421295371660634723289868312493332395209192588374636504969628259831,421299188530856596838897597357144576607758930627738322779721602553,309521759573011450078991866,222466703393909317098968572,3451282950837446800364392435972590391257613681897629135676428409279997,23204334450932379557535878146889215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 964462956253085904265524770476637091357231284590104665342345203936774026404345166334217551570029718428394497355921728055844321654783815493676777344563063966081930352850559522175706774807530905055302973466270526919217402837386421745781857612974263244065235437094421619743787865710611230882103418745981104232519220076426045603695946223641864118677361790090906724154958838175757592878591093854481431228553571138762393686737008118813911768346522585181958353687072459606052309149721568038070037040559970248077259349804154478642319632047990720390444454362840408556606722014713790609702228538652927231209218241164952818888783500426395939366378766388204884845448257699206300350184845190061327237451962989813436888007863161833131759727559404467495080326028591794586394142363059277554773758041267497514401602758371677772044070057093508893727234991484887007980129163480545466799924192460597080615282597678719042397185831167505771919870627946263790641726904233763388257443840905706319704296520936053135787215793608573931747533676232761046269567920486514555343378371993409260506640328753521886559911432431912194393745204781878341645349291531904380208602149431237652158627011322453280086285829964776459495993055967158812610272622667970215223039621795226575043823506913192886413604747553233328508398007056393957076220462894679448618255814694036001409621288886722648675858240204558548426192349638626269981725351832444895334402475649451367885343379149601466701845986193245569813629891909656995919174128615875646119147062197018055013297159809502188770896267577097733746344193640347305234872790263761404287100727396563919862962835675785149965823028359833213373839031874017302631622396644039564977800302688564068732842244798878466650989963348973405634548744988673584935211999192369665589916455871049274793058517443901906376656070875831392110481317056810564644870440687810692314105512228388690969079811975493084719417194648443342449952070541449179851346373476586686037722346785487715017824573527249618664653338012741631504367597715518629311665172296705181904490822014853555069175014734753059846587116059100865139250183199802127592375564242364440423507541237400445958133961304967092793934353594847404915268394905067661876719284100115087541387953999251940539940674939989238165105042232905595119559811253736798980160666677460988943572072270385190827992838078644127845176312911422196458180909738259334347513200294163693272320067252540952976786787751262755415396055531446256658484513903061686917160518001799585767399817922806981244561603344027509180074212065040201778003003568427289094084347086114033383360743118484743979878832693631897739596765065148117892123654529723828195892704599896154596571245440860201703558274349098275996612032221403821651748373716141128848592718699611425774389259962306492823357648220131590680819556489928553740944783930982263331653899788303255306885541169641202190851191857298816954174792516818431462130386690730419863569754328380103056143054296010273932901553417183003397676971323301406529957632133699448863970585372045520755050355800578291907451856317587135509875861119402363725166279382511608247585201174104956999786426249577815604364799597220678909145968254786114100464065734490484488439111972862537934947646062699676512338984506914177513167280453238162591746813110504388633900512105962232737081673589914427984163336884701027697279843678845890160175204107429984617781461652604002423840337024616634279294795415464226114743694890860155114936181430691272647254453819724589933121340162822081376950413115449418346067626038249500730384734823813763241945885252417199236646057933748471897976728767044174579931462481739503737669051703126985911317693077208061758241517116655201834611383691131748109090897359464829083064499717707168016337843973276063568470891127108727363328362120823242262460060746844391939756708098984678151669795936561710906907802405166479223923131818366394099206842777841404006965106326307563970574859457906728484262171550182629381958362016612486676319307715283442792481783473382318897920119421978662294598950493120016909557747288133545)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696982703330798934589699265315005591983618,276870726549892051369924100,274454203490631046900323847,3763492480381408725489834432009,6277853091925317042136261380360035062992368120211327325707,309521760167585557207356941,299849025120596328805864974,290175846811524091260212752,33059303711606328694290,28272802098412620474291408627038304463124768955900105028818049898715715098,3763491271455481086042254513699,696941492232277942986023552320022304396838,226096137382062596422374954,309522350535497504375313963,421299992220590999427803888595421131433584432208361700320537908782,421286934304043297961307224572146323614849906648895781824803804720,3763492480381156539303864473137,305885979526585640750290482,2387032521352242679496432883253,2416735833167915194939288622646,309521760131583148199024190,28272909954657347855064043116434748481719159801800291861340754114203522624,2476167837747515529981718926913,24015403015424706445376282373133890,2476177510334501924960393041481,262368634679266714182948430,34536394557122156009039,309521760131563356989199953,36306507388855183971923,25962742118343085810029934066701912,2436557382677474330519436203614,297423794045288006176937568,90473404001,579285906007988436431581652728403278976458865303760303301979674218,2476149696628070683185024570988,2476169039441184532649277724275,421299188604281680944204689090557083648213575224576020578724386428,302264220284781517201020541,391706724553847431879595646,3451251685447315190366672599662967475895100845412487075129294691669631,238184952586128548187149952,3451291182378069038345852328304125065055534268075851167992554799928964,25962742176372263129407868882032262,2357267556533595338971657311879,388084079850313365321619081,34979170576848733148810,2476164203737996141722784831115,2812866950717478447735753807502,2228552017807249618943145875087,2003805897119490486601946643012169627080338,272040631477986096472168086,37487819466748268156568,212694653870081251430629978591428777625,37488107906035924113052,2476106174708268757174098663069,25680714304861597832863,29856974740725743896811370441905825,29856974740725743968868964479964835,421299188334640288156546737464280906867518142260992413951406806693,302267762492004611255801510,305893063778893483495560874,4413800345921787567,256318840042486368486102704,1897368295681047502979234705963355256041768156966317000500107545452171045005858484,231609579934491972599767501021172896064162449861409058976529231194020169815734,36749301299813494134460,257528356446190115056555709,37783490022612004640448,3367337155682124784364033808066,22717170344465970757331703403484868,421299991999890700416950020425799590107640400321694803820972775110,24015373314535170207209913720805065,20609018027401473641902322694624974,34978125583382422361808,231611125979656081617270117084847470151969839806594480567832011091490087278289,149555675508627120747522684244203804372,217629079942488143663765206,3169263123504034417097611056856,2535602259293131190783443769049,308312833285020260097529562,33060384707474399074012,3644650234838800546445638768351,309522645232906367321216737,243021246520722781740603109,4090301392622498481252409874150,34481304688683962324103680413308647,1034583358044311657611519524814524665927400,2476177510334736138526879454953,10142324010852117916111627854059247,1372183347169914163839232727945220235106037,33797822254624552359671,276871759909884328860096248,273244834714931881091110649,299847400960540079474611963,20284826335851861729320266833139452,37634654943364911503101,299849023337181875510744830,362693684952237913229596416,32616690140372225660674,5709682301696517132684382637595283649372755720,37192960029470452225802,35422018535405181605644,3451282950636775704261249485369057852808625298339818804521377140217614,299846662153929443692812049,51427902914597442176620313306992453169593302950083430240392978,28272869504863314492538417278495229773855107507040566415762573353041172243,33945143977044304172834,170161873984468820345710939664747960121,304682366351142062699190093,37634745028553745438544,6277865077700244792871760373426030626260515641335286241140,4017553956854798247,766340949548422715366569863195034989345946719356884913,307104351286022945397315507,766316469351374151615689803270083096126707603327588277,766316469351374151615689803270083096126707603327588278,6277853091925317042136261380191675217649556402825046431671,4594082886394812344,51427731248169062949278900072971755727441487114046145393760186,35421856179289668884411,421286934304043304903707616285488938106004365638991752942299551678,37783417916627104864191,37783417958408547637184,31436639006588096059331,309522349994931395518699460,51427927422568455054233208534093087356008975650420488995248071,421286934304043297961307175568162417010248878240692793999480494024,47815762257045511870409,37634745028553745962954,3451278015931227928228013365469493538091131605203919843544033047517131,276876482798848542256011212,302264220284781502705276877,295004614078322860752017358,421298786673733906700839322509282626088681107056047758715030247375,276871021877967608932833232,51428221658704165515234412607151735586711942090666763606726612,2535609513881102575493447620565,272040041236183747312162774,309522645611327484350404567,309522645521233511772428248,459410555597559907776632793,308312390563164690628417498,279289021235282238562310107,2436495720228649453464509323228,3525804362961725590651708676061,3525793483957514632296224036830,51428123608940468572202273698055999646270686515038656249370591,2535609513437822187798076266464,2971186667866548685143282325473,1328587323064012395982484063989364600608738,1049896472307865294177635112931,3451202312476134992450675261115848497022941158229326269969298805921766,28272909938199289199453215316043976965703717005550710824497656987240011751,2812711000024906160493820418024,19797890003100454939208970683389929,10304553583165017636569135665092586,20608176124192823071773857920718827,231611678213733514238366196395862285223295270873607345128984480872026847746028,20284846158609854566378692655388653,3451269777761226121925535998179570370479704826082322636249512331352048,166172891338591740477356867314714220529,85080734143368688331677951454622816242,169496691514600756586147933799960254451,83085512698250258351621328679371315188,166173297363152648434486575964558792694,28272990839433863224068500243497272584369664450667210361485041482635057143,70456386216586847059251190246918002680,4639055953435535388672993800360205927404050425,128617809089700860333219428829049656055407378110462,305890702577699229794441215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4152217130830355552384835187432439716536500277298767380678831068411850016762155412786407941647483329727677417068666500884373466488005216978481935888553960203495345310661059611396726926051912778942975923242292015625105501609979345012127070421544410454829164930968951798694552844352290128408207049227969749146592598666422692471788229414689155208817955000143758169412804416419152802888261802869162431747761017390772436175779535196115878403065703226493107350694282425206530967528158818744123146568715808356277049904966073040142958272799417430198614900004727228623811822863690871368435956902810820147384711685315294872230308138448591029689935539408685557804447501745313784808867025881441615259488336471480048143673757473436334827630028371430437628466283892618563635193575357188344209654413604864256291603058384676222296847689816891701472363303263787154101921789339794546027454471768172678197947236454631240123150567935828996157588390070612552084919960577599414996259088379340753006687293977769872853107151678492673274127010227631892624063974274511299913144434412941665631902717774502701379455497627954204033675817729799645632288040980893084717269615392312622705463931814280592450869403243434194248344502582791960138058314316147084119240598511941492895964855553145549248300441073965317299918466318286813848752777204289937382711293026647603109660890933327638659846432473546620758639096959175701778985877550861370898335767286505444605058510172531366860136179713453779677098522151056570042960218686914954038321903819305611234554330950385663792083641464920790270235701661601439144170280549446429682942316852352825310025894397096776638649289288050982464108197809763470204466923570256581839531122658229799459609090298860096637784483161593405149017886337324681095516019554994659685918720397814975933579037209756617478636515587465945316162654965171330593558124382760368178684552767508466599549489117190897645323229693451384304027937222214328534556222116423079867161025236252623297194317994438840438897012303465551927499578615571118506013657203427629911337072366162307658038280083152637294556624558491615734716607567736182409044026578377123156864709977092206854077511306414035181010624202538311951061366618531762568803921568894617185055612266842706439244140230140811346273020747810951465391986552660518363250297466585633576389446176214134150782560756050922877915204529032368152740018424277099873525450141418678093832894509210580578418052702467297635953499096628777733871703331950627023528500181238137579342479558043794670595844552777424048190672688817886900428913554757805088784682083194966349100728501758452336529390691791961227812155607987685667235560363441268800901950858837812962227022452223564923549183003276237656664407035761166737081944297763450790574986100237820143427846695967896036213174257424551595838742173824479972712481009966682845030451633148319473173754890247366040163890992462836436104824583289830494994318280799863610656986235082421406382144602481576166077413010839751469721498659141200622659395717337737499085008762755752433081435827848655482296696171390441138578262769831226874575242217099195573057739760610163264381114393168493575908608191258443978712970379247493298386908772898904814894062261515484454522980158003674771962760075566820260034858086094295699598016982570268877405222916978822970810931185648474442655655742948573436711972709008346788546550694566284325418922979871013985645523066512534292016777175986137499302685567109379948984378790714464163346539016111468956599018230607260845873711987116290382898925364015313740342212887481168949678872710269319247187882558626568692896256910)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51428246040947307565894910038999272480375532665995156542888030,37045548195469024041056,305886274800611405442390114,276871612173769171545462883,168167138980461187320175119839312746598,19797493857452180447151076344535146,2416744297419774144188359546987,1897362868810382405861342858823420785269118015002819996471969098364916554324154479,421299991901787040558707103977453531276949551503365794795982067825,29856974723800044516414816594991218,20527680415060857978788814895454323,2436534410725430145565474986100,2416735833167915199338140571765,309522350283243140362934390,51428221703602226609481685504249254727138333473552567792212090,2535607095586705494857716996221,308312981777799533271423229,2525699945690716108436011981054,696982703574187846202461666431055875578113,691534862065506381993547226121776928299267,307103760846097398615808261,37488324114002409986314,1355809912417677567120945262318705010546956,461847149182795861154797838,696982703574088819461061451322748981090575,2416730997464690779602815686928,231611677917101690261854954087976999509184465808185946684431388486287276022033,421295170842410073142282087427130634122475797477804881985630279954,3451208894092605234304435826263973322127081238444474129503664999405843,2535592584787124932802786138388,307104350925728376260303126,421294366417029904740329888726765877987264924704915125890894797079,3451289536070140651994234152932568057851921035499239710745825068882200,430393531643407235837729050,19797890041790804217986280237177117,2476177510334213595615309437214,2476177510334213606610425714975,34536502762275232356640,1065605694123323202886403400936096342299163153603369252,3451289532052280712640784427687685500598656954388589941737340068075814,2535607095586795531661597350183,51427731209247447425487012630191721402105899196205253438380328,2525695107773648283055474546985,2525695110135119790055116445994,308311653576219420471171372,309522645611314299606604077,960849276335010646989219394831348487276977704111642933,37340209683300512241975,37783489987422799665466,2535609513438380704520614156603,231612340781377869016019861567792389653521529816426690664227174680785375369532,285340734711847580704872765,299849025319003227543574846,231610684200453814030280717071477332199618783499001672966565491096352220682561,3763488851832612035582506211651,309522350535486500937537861,3763492480381246611295070230854,276871169560024181851691335,302263925118853128749947208,309522645737445878182713674,28272909938199691007524066025175527657427459599416182188945580550261741899,295005647258153567937763660,3451225351548659087510928061421129339699115609434617308325590682474831,37634727007558166059344,25962752096817538851017276697385297,309522645737434879845341522,163513705120849009428325977458597370195,32322569069099636365652,307103760557867022464096598,3179155757435102593695609919832,3451182565818722732819085409054213500462978124217510595812163750631770,307100807313368986607196507,37486918810581583501662,270825949751560991858006368,23319422911065019685218,163512407106055497606972960848680130915,20203696714369596246749858442811750,308312981777786339131890023,291385954105731089848113514,309522645665377289028508011,3451282953449383160358905742392811884704798220493101484786334292679022,309521760077484977357625711,2535609513438380717723344640368,3451282953047354520907290683122081373543869716750541688009273631480178,85080734143406172115689785660422920565,85080896432393562271902303833058974072,252572792570510914065176166085881141625,85080896283817784868445319669868370299,3496097430124663032834954893692,1053714924651991962367140609291533174364189976364358015,2535609513438434796092506741121,20771713132869729046109493878724999,2436547711122496689609221282184,28272963879483378345048247834808021073606455742149056294989345496436218256,301050276284162521898817937,2416716485631804297076852038042,421300393709887812590859730245288462418428395961215866298428201375,2525699947904541684425098729893,2525699947904559663630645041574,309521760077504764539869608,309521760167611957567560106,309522350535468914121021868,3773371812585605353525551176109,309522350535444721643166126,309522350535468915193944496,5709671400030513217504365684399099992296790451,51428221521018653711667731787576103051550700035147888016595436,730398604710616943667689444647996678985309434407131638,421299188530721894982642089223570875165183719378801169613408082424,3142365745221877660410953408067952324491341134598583243905416649011774062527355391]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1671099396512098802519715636596023896400509469743846545514330227732902752570316550026931385822793427764971465442419386108647881995794177292700156044677017448202546574685323704345039965014806025216052296291927552957815273534059889058716080007469788181939743570985798214188351535907735982632275999856405180033914657440791858335682444198073938058041846301643689847689660875387475620388901896165383926842873158397327672275775388000447496014796933186873811481240222059972030028025061365364550873990353961765823194462942315321296268208610250895347136226178072804451941263660748020825106909643727069285449353461206840051520085149219697861152174122153433943377009055968630233773913997849733336016915360628086402265755605432916171477928247227617794196969112901305548114999842647142210429764637416696769916537225913404757454260914264186648758798516194981777568848842994313750298313233963498095033012763194174787512803452210049514102159895549728776184430582804199593876376914818108980214419422997067836737686617255877303005558898907087251395861820379230017189310328334923040178764673072909599815507852582060044827210155079018248738611484117925958504715882891726541897570292659085479710583345977687547803283181203238316640602910284973921030232046218534576593454342883272933594352666130523563455002343140883078596184187901691278598895620969373634171271931188799212134739607736267769760464996705273245004510380453926363642222730381109532110889167758529887975697309731124295307603111391120543755851832619537638042472285633931263494080758198702294606861348209630925977639392263608308553658390853910051460573759645273129349325228780225652066766543179170027854852309841411822379137070842725655914824567421626058146812968683460668746925435454446559969274828322707751622905443457012091939308244479209191636219069389918706541869708968949947995880401818374864704360760396900343514264191446927605251115732312397437485004116878780586195158983044596444639673053929622982161275571678933754600704484680942054775171877556317654865401811763843461226917619546774744628918016876076280943612392138709078462972471147124258128341351835920981717731292854795178382914934327363580909165701775625192310696476016452318013685153996239904682700601970149064370625086184431749700245182813167291178904075487636697899590611233034338070067489845635036538039267491142028730892338042190231629509733090431107532490610661922062058124452134747428796117354044686543877884251828556781267828142271563802402184286799739884930759949384783891337266337663401853872004213815018250076304336899107676068455983220415032221353953214881985591833640517259366405719484340197405256812737735352561360484464496602606887727877995118228623297112247173500908032138011271574712361169701069497386702163856256235720654812592518551549379264065282249440051204188618417925897394265303548485184343321012861814434459792006465805635094022134256223030965340540848434242855180085362865339171310635254445536881745529559939426611221490181987870601010235623957392426000944655356622540555528879232105521162855650423569930255965686520445529151434977995625515455985559273144474398524737416623165921106294036749779782501080354583325206221811215711483792668636910264836307105352759657537108306922096591803048428721390757435517507893592798)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451282953047182770649734898682000991320369202123123295195566393170456,22067737067318341706502417332705901,7061745375082158722,421299991828203307527441362599214324168054917087962240697785817732,10973219025011673613057445697631738572217096838,461828554846766162560096914,1747775317402283200554601264791981019765402,309521759915375181712628380,494463352555136346871110301,253902021709162212166834846,299836036667092439093516959,299849025048558530004556448,301050571432061099081243297,29856974723800339592247008747100835,284129004662733820374686372,309522645737417289002293926,29856974723799454220597860818655912,34683914569881133914793,673062790572095932776510258060213120014827483709566438995424123564,3783299521305122741461758974638,421299992196062091307889905784188681994291236960821581813885344432,270822702007711306288634545,421299992171521222625111082199687250834657354863720001397968509618,1339503611224640976504080513083081382501046,421299992171521224086969531453766659008606759072365394837996739256,231604941448699708913823735092134491059363107756860747384585966594440594332348,646734717654956636102030751126002177222625682307161527097361570493,671417286014774726734355288891614691964075738090331535188727601854,651671231326920254228495658700926485904282907702728576828544293567,640152699425671811933410874423025032369403756643293517785104030400,646734717654956636102030751153254434389334700105827837238498466497,673062790572095932776510258046919785302349456157298804910939314882,653316735884241460270650627856231579242556625769695846550756006595,646734717654956636102030778385149682257676044558915076072244419268,231604941448699708913823747066217405733228788082590643490748721511129084467909,231604941448699708913823747070602445917560082208858596969372219082736325040838,231604941448699708913946388620604825682874454106076468814181450127935208102599,1450496941313240705917406558026458482692168545569468496197076960895419881829486454404062255816,1307904422969826679878615454204199373568327540851896048395641732935457326912133454131049470665,295009779797226828402891467,166171430985292026674336877205701434060,1897307680347748015423450550097041405586138885143832544156188100781186604012346064,56377825827973983312593,28272707659606629338991917703103009757376092505278049380998007550001027795,24015492194255641885658020816919252,3367337155829698736953710189270,3451292814825028615815143357573953026861875777256481437553119936289496,217629080518937895750245081,308312980876996044913449690,28558900526089675608296524681812700,297423351251339651318586080,2416686261453242200233012402913,297429254335577019732663013,1257883702847407272653900192486,2466273990020326920764349258471,1897307680347748015423450623683770150011448800702338226196695923215598481939045096,19960198792695831695346800077249257,2466271563903627561578576091882,31732093114755835894507,28272963881133504222509386337724199383408628744344442476980987561459489516,411052931922660649335397101,309522645683327902709422830,309522645737393088470424304,51427534963016345793524534093143931542145657835716145369225973,22433835009961551108860,51426627722661535975503095192538624238218886091459719997594367,51428098921375384440597176741672281499521176332662085235153665,257528946742000473761553154,421295371660634732424298169097888999500579134048172032856184232707,31436566948994058132231,309521760167576760308505352,696981374102545643634264981916586035649290,3179184781838457049551477840652,579274657343784501690655370805927760746330578144090486994442525455,252580904543996712395385896879654738707,308312833789489389597858581,37635645818847963880214,304685907207250112625548055,22717774497895048345574445624793880,7789277281442849524710684846332698,3763492480381408787072150280987,22717170333583424789534391629159196,3451251684643919731022140384360200418535784035726012034049736665111325,696967412583883564673603673563082477542174,270825949157147413696125729,231605162318069366988115447733064641547594921030434191685549948589010848750374,304671740017608549830269735,1604554069186609381551642024744,3451185857028802737419480281302424993242644529759782688822690411617065,2466273986773393745404817808170,24015492136224988880823779756383020,85080734143402544896157597950016789293,3525793483219698919139366247215,28272734691963934196767588810222120113895825984784254645820043551279323955,36749301304219057396532,307089591692866605198646069,20122260003954167528436735651093303,28558900523671824005078462306884408,301050276284162521898294073,31436548934595548846907,30992789678531565876379096182627136,2822658041669001642295201635139,28272909953011240597812707122259248931476293501443322170798573682483436359,252571494337902819915676777259990653769,421286934304043299057701066957224318407603318094711500734538357578,33650104057087244507979,252573441607734288093055238079165406037,19960089891453502785036124590611287,28272802098412620302651899646379714393201912097576254459785565763699383128,252573928583635181723568270829062888281,1393958760278249887178221021078019966638939,231610794790196187728864172759254249179309936499427693274987453094161957165917,257528799204034895367740257,257528356446190115055901538,257528208872217734170647395,297423793973223808626891623,20122586822542685313593388487678825,162183666145628870042725544627421125483,37783526016212301486957,6277847100499354804099750232743576512471417068428890905454,3451282953449089046937084267457352327575791211979472416221893114108784,3451279661435736203584591098938506662890145702316168252996390797351793,37340155633507915406197,309522350517430324744297334,27747164064665387047799,33208012896797813873529,34831578539479455079290,309522645052762382226627451,309522350517419321306487676,308310325320560923475385213,421299188604413393665440757217050948918912475704748908584060754814,421292157171467173768423835622696452599972765339035483329704926079,285340291827831633759869824,6277856098234185031803564125220893716615143046074252303233,1257880076069948437562737531778,51428270716539039533699254608791445924137424982279589374892931,170161874024146974818928713785924262788,3169280050826692272139925953413,231611678213733514238169974101234603265348139340115241472874228895208956664710,10304702158946406058651975116921735,10142413171556249846133802480868232,20203696703488673520364641367890825,84416120105873029470470410794578516874,85080896432375420562882314982115384203,51428123599955156505891882558968015965657088401715305682738061,421299188408250972739551121301010444661462276496732500709371452303,421294366735791971857646528655731391051752793886680755880003017617,1372183347169002958964171846193538067635091,421299992196014200822237846773980577114665246115855720426345765781,11062498205793928354104929185496533327255214998,2466237717670549623838492695448,3451282953047575200255310190447877430144453159334469349606742639418268,3763488853160777663870545042333,37488107697127642143649,37488107906035926080418,307093723817714255209831331,3525783811222792113367361428388,1897355625620179749187979037990594995249796826321136011821014265342450493459176358,20122259995491243817070573943298985,36602447800010035338154,301058835699517911549025195,309522645611318701143825325,2476177510334555939558418127790,308312391463996776758844335,28558900523671824005096063351298992,309522645665335493895429041,264781763735840319162915764,85080734004733911041550745019358288824,29856974740725743986942751649831865,421296174614657535859529577472830968660822093350641137645819698107,309522350535431527503633340,309522350427358332196887486,696982702600533162113296851814684260572096,28272990841076554683535035552355395705029206831179015029822320358623976385,217632033277260507711708098,1285060426521840917223159052494453521685447,127329077438297772014430432361548371714137121491532869691194695401132346622064946970532811,51427829291961064246800239456140567016508210943119716229487564,307100955878227854523046862,22068380863840977474162800867187667,276871759909884330202274772,252573441568004149662002061321442335703,167502200929530090801243688399400016856,276875449258699078823484377,8632032662754470944419705973442572006786995300586167901148,1897358345350531863774394362706163648004457887628983347653614100245350089801767901,259947093583189105867463646,166173459780896683451999504693614681055,18580479933617009446426314949303265,309521760131525973862292453,30911660040108546434440618560199654,2069085621009077348776968584234575009324008,127330170115426424305480331337149944046870933045983064748351569429754803127137863528782829,68698918435169614871653439395715595484562011757567]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11182217939509464783437774224417754142875814025946808735984280144558626514533698672893015497631963151388631783902805681892341157113484184662072193986334679860485266737749341173209566190031891560641521329752395461603448222083990543845545109504134413655974059231808881220764596880492358713740725605584290823265585427436113335602784302599243179600812582645789824301116638007966848125393920021647465784734820206998475678850746804424226726685241003953805490323073576836545788423985587101185622285701845779797550972166055825706892371095222501474335505610593291065202514462877219785172469669743550643534078147458620999342958796024925212996520449778854612047098864061885996798741370521283687136083704053049825507974341386359451866003702860949131873859501563341448409024201087997683378393006108321948269281446623515352089350801951383780648725952662288108260807134242018374748818159377260660212840112044773549035561570635450203921450956194881946139559995034171364805782226586053909825759506275419067794368225514487047455786034763958116940244660528241793456049802312531606537016078201657531738768383528087005751500770612588093661352213175529135837206048040223206297302231658601848667617101141871297715693836915387243183778519126643205100337549793303738577005723152991401763294063490466931313696765327695928634619561255220580162224984187111637419825339794873023981064203207483326554832266598147788387213887205182884148506097742727706586573596890022414431636893245069472136631750862230367814094753096877618722175874401499594265616883201403214286217444794110204510032655593333196560890447685712923507081259380512445607882085291011005162060047283273512782146145403192899697791668030605160392035310317335887118142700753755136659057227995401978971913473207042636633343967361548699568617962102920477603309016290625835216621052084534294921785734627303913661353968642906320990814264162748162512864475852281318901547439869730614753855486873369828282357861025362740277392224335882714969718194877653392271772348496527721817557815032445224731693408569036412286453200065745656771563079709850796214064454393606151322955006862345208708092750944052614300055344099130650015233782763064520973659260327385705444502270334118252920164223532645129426807873315908224221363404052208408317037369035116047645267772318281536402771494790529371908302376387900724063576721452116538861180600708223796839393849835348121068687894632952096208475713029644177726862692248663851500585989329224411067512160081706397500360791667190127638148891553891086845390006115687216053429397561815458957736241319825021908479429964086637125133373550262716267582965773293228009808573649189679261274510394741450767528572838218220287934628845480218265729983351126605541577597172707303796721420288013540990907452843167517856411503712006060018865924245044254026082952840109888490823516045418257891175661030822140797513458672068072699712780107015289535969291738768691702907986902074665711562991929945455159428297447347701388186345797486749927687621285292091082259324533888987670503860327601601789382825301355368107229520495164893979824788118183268220444589350776256500625627097867890991993679032152246332036056159575727022746383496577741530656701173051044088543248475193262403867900584181270908571163368480313455572976194711082259764766632437371347908842950697927118254733713821906146297969188946138129531457959180477701328325435332005399760355577961007256329253638363457833619691515345040834033986263292213060228710644139248933592361925939403328536394958229959863872220420972047444363096016306592745290270271023261233506904080984139014102617020449299116170725733403683512491954003081544294976050759924195622072471463622699897600248186458057291227562614614126250843160580211148473620)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766316469351374138323409726512188495021705288188075036,28272842526811075677096618726289694510978578031648121850176724651779988509,231611788816909776696915387305590616564226510169579083171277511527953096154144,151546921076557315087465407751392009250,307098446130153936842038307,252573928226992393530623672071119346725,8544942330641325450148733533926872026705482458011885008588967857774129980784071952944187812256809,299844891194440768168041515,165504139699423531142567377492162386988,37488107697127641095213,273244834823031467629714478,299847252377682207286139951,24340010752750362258767647353642034,301050276302181319259102265,3451282951440391968696287095875802236599909088662846786683779872103485,165507384894864844945265952432606911552,257528356446190116398079041,15543189207887064348615412691465580201201461579157173823484138244259658141559256161350,256321348637542010306763847,290164629966060217620012104,295005647258153567938288713,29856974723800339592255804840254538,1043055928005529553087166356446096460687305429388402493020937262531618372806707786171625446489,3783299521305122776650426031198,24339961177118580614634365438303327,22432411854889262750816,309522350517465499452087393,421286934304043297961307175570156096625740686226622308762291543138,37634672962157171809380,2387028896198043255503705381990,20447154954256502023191889649474664,391731199769487925630692184225607409185175691158367045616219765497704607554667,307093872112330767941442669,252573441607618231214372233678394137710,31288920815652421901423,3451292826476653656530223245071064062616206291243901116354913519967344,35340392586737007062960555827414513346119560504529790340848884166178020466,309522350535479910310222963,290168910637725959495097461,305885979634685230510120054,304675871025422751275326583,301058836564314606005329016,23041778053987071111786897221491834,307102579173612755871210620,2535609513290716609567498673277,1043079802374535348342214101907454787345452717017153604516221342080229368739876157425451965566,252573928345834637301749856926650244223,37488324114027913452673,3451292825471311939059196379959072268522923233470327447212346638769285,4090301392622498481245430324359,302259497341767516307954824,304682957223349409549294730,421299188530721894982642089223570875165183719378801169613408083084,2466271563903735654562407259277,3451291182176000180584126398635603273074897719474163679501347869072527,6277859073120767818856456157329726124261914089828282965139,24340010744287881575528233358892181,20528274684314352480884928457841815,29856974723799011120373950611496088,3763492480381246631096749005977,301049243176385011509763227,2486009695022209477409674763423,1350403942564537838235371818387785034734752,168167626293144642125350187736642231457,5709682307680071572573655565394289879665319074,276877220794718876200475811,297423793991242609478180004,6277865058700678889745406500291798708480404462518095748262,231612340713977999736476573410952780714667035600233346093890291587039059942573,37783526051396674100399,23319422840687685442737,51428270560875961420181990617588025588632418830904133367536818,421300392434695875953283335369249716654259804621116912509138148535,276871612317917347922943166,231612340687003243528089360409404738760958722903844486293827468834939528453318,309522645521136743473454279,308310325320554328553397449,355440572648317116497337564,19797969280834093634738913020615909,1434214584138868700604196887998333646252544771742638005769999625795064638181883535463553998057,11374757677786755202008910901901701267931208985,2223461435720159748613730931038014427818920468385000275558492071695301717340757279,421300392434695875954130867141275191044349966787965925160293145989,51428197007076676117850355107292721685580758122513995108621739,28272990806517544138359957021088295715875557086476407610468195141780676015,231612341010524249239934615894788158941587248289553442343365204496605290339766,28272990785125984893184278473073696342630000521700841357231656918248758765,573444381059212727131522318003258313823353182906909825201783084474721893966294131791152107282136843591167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 127523430036929369059716246421244281191287952609594948706742265660731230858725615842583475647608271073817613479778317473154845442079386616079901127709968363920938077656516409047177501077562078729628302902834282644447497572305618769827082926487387231518994971278026247023857206471276890737982478945537778973524844797110796547491465778035937341353073454470239120329836915173046721122355579243741999858799734631278219559724077151920031205382034590252630802443838206610602951494220293097469993556259241106411766697408622761693772334443256805254399879313391508725771172961550796838709516122117003136381312381444791262658908770490725275825143515228688217148772475924292018983773807736820469221982468027033807923812023396303694186876372905762461315670399298995928326483363657328512080490814821229743719137220397314481563141246905244079392785022098536502809675811295353904508366338024976285028618071949001092484523260686609098749419318526291461104806948889328667345576512033039824841493869686677892975355721192051355377111407666595556612290791308407754293733555092960635130589091543085737726822468905809589002871844410516069497820155857546200531306581994381170742305942478537767449732392694976476350837808210202974881464397959276078625838732757654310004137371906488345221574549023852009119637564341264341916956238194809179828497896691428452966910079614044855499763755065492720550636129070761152166283348347024604743665068986842338347326556515964375411965121375274188568043618249647349337710737271614570962040764523506974783369852237208834689598061240115436984129399091538145115866606414532369422865196718300745482983281082107322633809241188027148743075374261824671064222535002847373494972776331067450955674318329431826304987112454413423466462016898378845346136526769650489924646490269443454586019191205877664525466961863636729615863114132231469133089791154198151273725147047161495955601000637931588489585170394359235523445585503665507833981576672368930395952035883896416105677519817948226790659629126900926104491935704486094028171613568457679712507035783052089155509664480607408319606599524039718718094083714949237269447850670981201805792577673414570123822104173360906637258088380534577758292815927941484790042651897565395911886128700199120109041574443610902640357344380172283101796097596136963253080833330221928358099022527802285405004609600491844055602899465039281641240384077774323438223519290958441301713200821543719823749810941329230222996292968201851898965536551625655645700650051466724437780248688444390794530557321890135000896333289096953894839663471918890896093398033122000173553400094130184149931133361170457229669314693223956158804393744028801999103729616611346453427493827419203128617081329468836031007663423348280711836643265803538167128282774614032311423951952516297852347182175043408712962468414587844959847955926870492087053575710534751316880415163880033339603707390394547633545541408134384608300301635877270991415331309689203779772479235978649360909259635449912136654210035468005391425335757865548811365289454697141684405853627886089427046075003389978111217191293451755680071631961220805465807420680130502563524070487529153033906794146793786736)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3525789855851890149130914537052,29856974723799454148540266781777554,11240904201946077245576854656297719891614703280,1350399957476322504020524118605972898750132,51428270560875961420181990617831444214437181725118097961951002,6277865058700678884299559401560998377193506936549524021086,421297581494720652073293791034316236487525507613383599640999272290,3451292825472219293152447763057106268339292677407958781589434347200355,231612340848777733272974428273392369462071022912444278406326071182301697318892,231612340848792545827538602516750290599422993164159869513310664119042509283322,4697656368816718127459820060630885223648977407483229966214193517110595223926654133528078538571776140661137407]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16106342797219184998112468947486094421832102052333806736606677662208848059082978415209026047030483636780809176343506440989182699913486785242828345948695245864625278992113399296261564404637318029695575715913842532922592718993059897610384562229776189222961632268094926211445204448191095894909424275442340613780203744867626299195769031502296938889194387505561520973234137087037643737719680294563596428285053343463535350896000920237261622256336146788514513434053838434295861267534951980895260921460952435233348920694921362790956741872937272866724426911936213621451375979432638162465752891208734919582594866738423366358991223739088475210405847554180497141892574890255957660118984678176589669042053882085044472091569680574379370946727170125647229704895933473731204295981947721710728903433359255711481252083666847543934601431954406528657147635892601404282800573480589088997206840423447751606276675586632269715832445153770028186671739051767014301241335146425833130281284482806452477638443171672955410876635545815782695608598302952862925652143688058376622571081317784273658106010052665022405615823251524133704037718071314625176962846845216401469567900653887168841870888103236959422542487482603005529116950482164213196933393177040210119279830310353988376180874034077332805196866844625837628787231384320347243059322400849434346365538769358538482043456601151391529803992313461575671316529698826930544849189984530962168978324777395411945498878518462270512953472407842433016752125661538269692815796067336067509242429386903973439432716412533971830888539614642421402761022527633025576883645963111243225446274534492272487326431577748092487706723768157331341170453786448358901980629358825473643894072914459853707961567006922933996335799107529939829403104763411809950475763435904916876842876807408950038754512695683258867340357961182466555374782982794167101184140216636921510283875527860016202342509711391260547562821749750929664373777626548225797781052922712768583752796326403596579355433263371876729633665435855462475230858345258240837344280481771440490760593101374562312777359384289821415994571623372958691821614904821438841629970120181887833714556554832343697292735367060220198430515806742534039309996407243359007537672084222995421893675996947130959304978386932051894119737627889548033324354966447320248477166979988235296967414440050139247782056758865866023446231571521689461273183174531868219009431604305903574093508048845215654258758413548146624658840625674706683256124221088407287319491292229068869380785215855010314964708360351295659286885491946280895475081838042955969892493954857331471768017449587922562677532253954873788070690291848215697922889133546775437198136162175215593879657341314220356220449612404663454534757399869790433622148513376707871982515297459270417400500524367937350038734748546602452660801976390275879383844836099159289882200005841135533831630876162655400)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421300393734377810421932233752042101380087321284202046116588331026,1361292981389320393919099802024787689316408,11151712103540825691087999020226725076443996220,31140950614475461435453,10973240797101630572086985925557503430237102166,51428270719528541311271024627934797074533551429602190151295096,309522645521136743473455226,299846662568260596524949630,252571494337839955330280902384207962239,28272869493342975448028257273459076317045210155579767215447236511636824192,421298585929084018887468901733894471323533626033607615615802974337,231609469115631197277062690897671292783144527374499928796475481527799119782019,28558900509164714061609924083753093,2971186667128732985183248457863,279289906697023172663287945,2416686261453242204630790316170,1862087915222774184018051178639,301050276248127125394170000,309522645665370679878852753,37783526022810445783187,2495990595001978371718526410901,3451282953449015445247313134649835381911987394705571047924044412133526,6277847099768559362164499216607559325800854271826353627287,37783417923224175550617,691536856232048340511687632346929394360474,766335836433808616182557345210467535183934344572706975,287759176754980183470481568,28272802096767115745330693604224745210644561592593518594151985900350775457,28272802086891075368026597847848037689231917276113203750843295229971177634,1307904422969826679878615467695691640902039513205901896036892301828798969502269367705097412779,2466271567593102496904482955436,51428270755431424935497974426505962584701149252516641537695917,1017791214406333026447228085247235521181757004785000625,305890997725597805096968370,27585225986601521151314490605478067,1377625205448634740013510307810306161189045,20527660606810860853213220138918070,1355848463355920025909220346250006740279480,11151728410507038413374810112791394105375334585,226096285172231957805473978,305892915628477941418533051,167502525477800362327216089487285264573,1043086267698040302720092565282161282278925066664469616035343990182364305992771851065253339326,19960000754931576289883107172819138,28272909951364128195206887645743155405811991673007268149203813601475731652,51427902761946153606855980626617195333838953724784021695537420,33502710378242754945293,2693854246192123169167184011537,276871021986040802896421144,37634745028553745441051,257528208872237526721667361,2080058390325826637983610346104371633103226,766316469351374136326646838070920878619103174880108943,459410260233473144847770000,766316469351374136326646521147390489185221138131952046,766316469351374136327133843682375747219248490349830581,766316469351374148957233692791514740256289233167426039,60869056273422543956953843634607809046197053534671608517730815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 71163224980838382859596541316652268156375281982384047917758230338311486049244529406605400019414590552497707543835554996709874679327834560604868482885722812629200653563844988237369643289411002370073631486920229146853998001045681048069375837257844776077249524181052309413655138200270510298407000799544002013841000494946058760484098989538252777607027026109748532005230364696307942218711189314737613181853255683548739965642401137276956642932051832158074409470006120486598283912379787248578871900251605774735705164664526877659654934883815846927440754303803971103738812645838757226147131716423202182654833451017834109830546647897444494042113518839761331343060318520713425733026813092394077837100609870119172947190405004108291638366866206211225473277880881295104658908308129286328892271706754720258331756196579049912993284844325984177954471391868610762298690880357439547116828107854916475603209261227495336548625497480177783627752883932791681025351335732800658811329372703005950597048163670022659463694156693391642241474191817591230212092123482425977811862793981719099641016916136594678885476225301880369564765750385108391900346217091417473600348747347789608992660370735307443737812449257530227600853385157309531691389013062761433547905243912266576244987717677666749842278021225482518706526939508679381380883214111970110330569476474016231215855442505040400272644322248268902875636116816770207443886306305823296024397815684354168292170301823410497155626506142118887713518026683911928796828207752653179293085482143030160495011915048388557410048500969820845825765043625249892218281299948332927707923138578452744054455819020471427762144832890448959081038993647445757168495222154263428284140272649995219057060373785409002494624103980462934010221190524745683139629559455990433489233593435969636512030240742762099079075532507587732328993169325374432050483329634376616177045262320146484286696628019809405192246679652462370571647440938450219441011217898141927987448841029202578506744795271551316847343617637160450888455779191608094165577458250158758464392958240216688651281869744411015497462897037092334035662516478484898743587730439503024549680138523474662008494716701252297782408613387689479518076559707060525159276442200145129253102160113361310661592559193791723974071726311110035999209929366460801884985685192028843196247712502273527671807696495518458893902024704586401725450842297005733892059620693733181194383991012064034871209186697945253651396637365806774692763064766452091094853571158228435272088149984951562094633577815965719322671088944610814160501052239945101438517629173712335159488472848592273247794320601234404135094595512489892458605091150533091358442319521044080423182925164924487974807597352754032291228410511744479960074926857368392310478788276409216957905089742324788266255516859949034731283052199940386251696776515362964754402584756807071823183815005828563337374210542672950790290642843982304111121295995607398884303075474104816371959098068501662267837546129807481128329343316369808719883883034493675554769065890375641162606695693601261083387146676784863623675118676)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544490887618913125811342912909393654420227727893,309522350517454505678578206,290177175950145438522712607,30107896884559181423136,290170534095339431124181537,275659882268902548737270306,34535439787401395216931,275661653156333624854225444,19797890003100454867122787192316454,78947109088739823742923675674560812649246299109760928600695340,82160985177257804294007599859243137854290705097326514271298093,79750578110869318880694656720731393950507400606652325018346030,304684728561435151879807539,35422018535405177446964,1361294976367178526699416910607175887790651,82160985177257804294007599860865859376809995570015434447692348,151546921036939606610116493107076178493,34978161645170424455742,34977837320018503049791,2495990595001978371716375028288,165507384894864844945265943636241457729,217631442927400352914776642,11240904201946077245576854656297662713785918019,10973240797101630572086985925539460442811179588,1355848463355920025909220346241205811978821,167502525477800362327216087286110659142,93544490887618913125811359839789455752483348325146,299844891104318197011882779,3451289536069748333135772440772457528435615759642962700629265309672220,15254224201504965827221298238595964,51428246040947307565960244256125974916692382657684360540365715,2466273990020272877568820814740,295009336624980509334479767,25962752094399687247816815367070616,3451182565818722678926940785231206169907755549912426585676851194241945,78746241833207449958480930416020300697606695810468548916978586,79750578110869318880694656723733527324183072681582794439041947,78143640066610328605152694631392364721660869687800001603740572,80554047132998814018465637769904108625444174178474190856692638,81960117921725430509564854601027184075226488935444604078957471,79549710855336945096251911462515440171443184444770414826005408,78143640066610328605152694631716922894236256825210471095116705,78947109088739823742923675677887504195497358322101867512767394,78947109088739823742923679002093467072468301587484447343551395,3451182565818722678926940963658948488091672313691574549353496968307620,421286934304043295767448848102898092807976180149591107037498352549,3451182565818722678926940963724292008840423116926475138005671835771814,3451182565818722678928768465229940797133363092232187062014231591166887,177062614906401453359058417727839170250508855660335508460129662524120616437025974511608744,28272087579186976185790457577959320032389879129068062399846528026709762986,19489294632819692490676275904412443055242888826219764728190978302273267060707494241196,20771683422316460042462569393333166,34535439787402737394607,212688812456887237235283544189514458032,51428270560875961464794374038318147883087064969273818397713336,1897365583129077818695327925001485354043685173883078674101231509727560012584100801,3451292826074600365425907662121299214729565246395970203582939383374829,421300393047709059904397378107272140409050416279202472361567626234,309522645232906367321220091,92451130218840630637493399833571052298086536094716,15543241092695250402998244888474532160166854641804148303392521970003004682271988818943]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2807726079878870731641772665688235352864285004002541728827875746512987386858056726358368924147014070358094530403884011718966048007420276929703815856201151443186054818786609282015129349659708262489275909184185368924624592752904825361633311486278932061877636033199405345057358224574739961548845408522898432835273055212428645414628277896258043841573797763442694275474201051801416396394522524949951692273306204286461319200553578151861621820963042492817698658276387583097500553982650100581726925393389458691955257143043639089369437813882027105679790670562167437494366080673965699895547749214719307927734282111875306253324489152413166832265705828442745235916653747013352479617843212838653498577304904020580807097284293471983610589073261617166899899708506919849533120371428272886706043401933621763046408398601225882392852315053158129247978159518662186879145216269691802619530147761290183759618707548440538019438283420699272700931166436354033491023409035607552297996525313116711733423811774734500470465603433927874586444921039991319796640095627272237969866784381059950008233244020764765140649895322839993769475308749452701627320622751176667935114042891660180843617526531654787651325691972930844318022572084611374781146136457454170041156006862490703433630438427229379760629758812577415505039544947657796475724368894811891985442129041708233209327504851795826104860543634063706658920075831529491693017243954733954119496641894726552212302363581638164149485078922857764822385524251460069342215681043665249530164101424257705751379487262776193961620943550684391719000889261619695914317468150795697468058235758484061052490836109336041883901810539009655629920729851725754354433941302392552600431672305100003457680962893708439304993050023168745476876408145913780599806201376930989145342721448073803288786331175741139381835534136731914121724794509050292526881882221773563252062312374336327197439347577282447423492301590655693147320159318750149677940260517965473490694237686224724507314533466600836325191222014040957608781145411765959055418456177983363807443763629152849248285522527860951385862742771955042038255303720335417061236240398233070879487229837897991579488540310635979586633760959575642163303960925925018433379161392720062408752336319128406364074968196962701749276598061844937574135729056233758460581601564220303851999141409238603454530346476655197147722440377502032088016648046884977803471425218680677193326762932424024280501535421710509105786301615349645982092669732962002454041462984369021361665257558863042922518789811542519094162199373273196064376001075683821438991335784705900699289339746475190721070362457821301276158574335437288891320284732993533207422379429764031546670039507838504170694217729410156468048098532212236069822007728621741577962193321767043021755027624452855901002170979789887496327539422122787897819427939693180139583690260075600267031852625554837753628529662134534801355928336172985079965170762219561815375700085658470612479249773237463269360349496259095798232482655740335132623234179389714711711732783306416591139480966534631052848993411184089853202316)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428270572848948387022934661156023803121344172940300808791060,231610794143088348289548222410595927710853629365912074365493039511364814414874,152215023827184312238058231641702212635,421298987246639548480302717961510418670227625668480997922150720726,231611125979636335361837606723237097187701893206063494698922081136525347562711,1897355630148237647622445956523086523586943612033096573757551831945933019004445912,252573928623278292400632431446867748069,4314012766935669807490301779011297691969303808406076979948572141069548,5136291140283764321227645739165396427515236713293564440622232253670653,231612230569147158691914945846767740325771720790966606485488065672337668613374,3451287890363514598751779312043313844099745311201859462971668615308576,3451287890363514598751779312043309856172141260243192196492539319985597,28272950397861929036167932832308749964189629886110845550726549938084160961,2003751408508477739258077703580684975646148,257528799204083276832155077,453161554441166348604585672578204140598823141330010229562707958676659699008386952188728743397167205311123081288132047,173312846951767642830859184461601856185317085052934154999197834302833371535015516887598020422135775767524325474798148120419935743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 33436313479850369094481263651290962669487341902374821436305290056474359719663587131885372210104223323487556491693147650681743964762134839459651591609532000348673226555400602590198391853851401500350345451408715386269304914680984853064416172327275226794826286631328154321207014458747627428003789456916149889310888651303125205974629644354019609514832218120782815585479569734953546542324022077571902724990735367015507555296998381208078429839012726952433380122948042821979789276387926740336561180409508993843170849695005530083884256905570065159664890629879555745219625845322950857426247781112501037283812408827789857655886048701934453097372006230247644566980973835967070619666998017064443921478123435793064372510181868225054587699574074883151840621713063652356620369692352865730585952047779774399935872847405445984896602710414124679103279706571733570291526097507701926405956501638178190492698470687680021371984059797718329012110129689051388099816398714806362673467566693534220320913957697897959140871790046980987955603529896909749859534729293946292159991069973726844145926253037994518718168768757712092312183648510342420284978136779680989961536099083901205873478465101722503142839404509718880483169417349240290540985852992273213099101915830207874070981798522228441775620262017697592779763415977512945086288096744592125325509155121046003173599237545617231260613683573200731678956130125374025945500319004359177505338689907971126975707744698579676179785991164072274625023498441937144210067321402655337423506427206317543977253118380768824951450562367214442770024423781101802894285276361187015163072497033280960858038781061026998725007858608389072130998394334802973742722807658381037822391394539255952478032829772744780755504228197702930820426014294103307538651031574049862003331727620214244013315973727901214315348351822391272074465443241033662526751537056565105054552198386631196751189913940438263997154631538878045708206994284703544422236495891988545518830598549563288467438994983219731455481052802907977191860066204280795456069846925174006354173130834188228948353375175712949311617617205123398404153988435490793703902937673147899192158613434566418271277932546387492209667326236654692861109330470927481993502903700452115720154961818188347204016162958431191971596199353177535319219389034571407140250111468625424388450553645846005867089056833496202489783919117271806108929605974487989287838664266114510375932768752893919904709485906492850164186190591158330908923795343453733063757900983185167337234011698999309275671715684654462276640403525472176015901981416997532641294335579799386282828630922914019672366255773279939568596923985021896384842828766584436378341161404945285749112625123441497532861607334947433471210062998882108862955010442323341104576184387729040733081916127114372576927039220675020537660673842478411208646869547487527646306633267921707765746)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4314012766937165526132804811880181259605260142197417652499026839250614,6277676489913423901881439791254927357786271716885016782519,67698542778926891814129941028172674431590878153281378753586872,231611567138679188631162971821916786137859230660919602121219499875648855254769,51428246040947307565960244253935415191883277887347002960520946,162184314865784846490311425783475119862,2535607095586705468466754135816,1257883702847407281449993217808,6277736353020488975648351224344449204449904237192055531313,1257898209957242648199701636922,301050276248127121098680124,421299188310153294076758981572856728683529083518988617049743206231,301057655846588688633407355,51428197111837113481729475619762558430119865621985450840205232,3451287885542602383265576079715215984842515141816209376732685464807423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 560215112925980928466938216861340734283688720929754154770304563473335751967788758289153254516273194399593327280189148250741360426823415363248340462811507459872164753843397393470705734097908879375735222790495262781668813214827140198308667164447219905309737781207958960323208448820789267645689418437964044892827378667800778308276923225045213078045143661994148385865530935048303988296951799111782362134231979253859062854624578833059082897282472825701826563535421050376530860886070855874969367852900555810611503072960073529234740837855451701002994182575372046133215115324115906706487275974138899743410081021911481718088552992258717838581441269891728634625567393920803309632151438031068474102005866495129353499153681698998089385454059401953815703476316102981907431371395602045766707493245326513425222785410243889527659203903453846944377058487684343695778036555011880366421284145357545205814740303441184318825431095804641266386465702083217200859243787426508512535224247722608784042613492875857772301631250543864213406355114742666916961448141973284851002659363606425673491488138868910422496076956591907572455128248752611363820763362406812012675866434225089318212430408692290225479700803443681807505906676016385543148987995190497552392382204766377435549929999857599484478903915484728463498582775196129554873232440673186906310539483513757496073436526580007930562503777837751797267871101685888740542599098845183054510035980261366495631586639445723646287218961200708919928649553846328671012729359874670907757653416223679743031561074144452363571713467301778856809474405591937188241233823624647087659140700812826965647244448905218447879536108873462515122425815915218558214843121080956886280358267399114091581608676430266395738350496062903313283447208136469459579442218393545333596851395759132187325539973171269722147773563767053316628475979744538940483731072446106475201839010953268616154779043023949331522037828549655068349538212228408884275873579696545581793583673241515008828384202325791367370919784471846429417407291303645387935088166752815900798844285636381066452596992778616718698532405766314500132736721630002448385838371405933293096641885146121456728271611073380550214759810212712842995105397853787909504479319325216926199260543915462405063672001014716230115550643569946604961911971184102862658427512366716555125736410660877782781932641365561850856914603227373437236273802402220007931986974339048570071638419828406243158239037831064818335264780325787736359790226755526308985829382310201310462906623199908507528481004349074077948239980231569573843328397906633860108470817506112063653653021728997178978464363650953739914307860700778833937130054940457243833791963919862294987829886799009492776730412593496977612740442698916947682811831516220749298062979863858665207668312776201682602064475282567035295532911203395681269555307716885279116876542274572)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277856079234619123231364046049279076707275134345757501444,1383048447557819633495620414372115571845125,2505880815361123995161929885712,65288135712538406400816997892663063901483245737537658921330705,295012731564574978445977631,51428246235517751517682152245393612058085270141268233561221154,309522350427393520863946787,3451291182377455917398809628630073953359054367191482107850355985262763,421299188138403036520974541483834036135476405858139616740861978797,421299188530832651596071567843732727623626593018122081765604370611,33059411797997385590973,51428123599941637571123297919490191725631768756861568300263624,3783299521305050683868794792137,19797889998264751588655474400471242,36749175161640532420812,2436561008569273250905637693646,309521760167592153471822032,51427657640486404352596015711213702639533210091480348527339729,51427657640486404352596015711213563990248810128889559825426642,51427657640486404352596015711781699240118285410730664300292307,51427657640486404352596015711213603604330067261058356597401812,51427657640486404352596015711213663025451952959311551755364565,51427657640486404352596015713160903093166598999559077387741399,34683752310534458976472,34093528557769791252698,32322316867520503621851,36749301304219056384220,305885979634685230510647517,421299188408250972739551121301009795396573992414768963815891445982,51427927410595833641218451828168501206397185153399089603193055,309522645737445873887750368,37783489987423336540385,302267762221753456221333730,276876482852898336198142179,499300237109910068563388644,301053965723062451301034213,301058836402119036642306278,280504588657459513487665383,309522350535453520957974760,3486192698523052831414101715178,20122259991862400286769258042108139,30831778362528642248748757804820716,20203538195173783657722684865161453,3451282953047378930078965732439537306858024018630758874836964312262894,85080896313541645765783302704748046575,168167139336991545411805400321502030064,165507384894864844945265943631678056689,10973240797101630611707111811769702385456687346,1897307680347748015423651589019021158832957416304087218650898632650667005634849013,175075022477889245679223252929484087677312594206864990938720657445686601340561954207213814,156867727846904408840717657774124083448,3451253328741695104744447315862749347601243833924692956233009994836218,3451231936579848162468777947935140317416743082412613597026239149680892,421290148204663724890990455437161974465878393341556972977044498685,3451253328741695104744447717308830692990868366518042278120496990955775,29856974740725743986933940524132609,421287737797597336404863458757973255738396743159221414509897754882,28272963879486592221136765815359105009755407191872009571563539841952950537,231604941448699708913995428479374437242423271234253995862926083241795891669258,109625290238385477457649492281969434623558860056846,3451282950033266697309684046354992554596986237337204996705961265506603,1361294971985722462570167250096600892844375,6277847099768559362164500514681773959507761404450435934610,213351479175094277214083173126054521238,421287737797597336404863442417772367620579377187110549725213796794,28272909865788852163473309876549706805703504082623345065218821483798637050,296214573077755000020347387,15543196609532530686956274672506067938596434205787221334753795722521352278346400967167]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 203284484714487445690960589423963369799219489091586951201802866865042216558578524027244490967526457443815531748086226349058217820953662036378505316884465245150535841116277874883993124024779985982414245152894988952178954992540676838988362144904003745499603124888306717614457561691948097551732701956524075960892111019416926643376838690312294953986934796810956187002521208563684962464455214034446939300626716899544201126016080423799329362464195470577467511822423955552318709572850740200122561090248691509789404295926665403020786829368394818571794888824217029845104959527302886610430566297998177927040811955949317833407855633664294741691943213534676401984921863393528774799620923791038468448784365318950156904110979465283926257416474674478049877314075613344884789755530217739386964031122442221550764217477745463774664599694158593985957342654932027648798907038542554565171064504499698674504363610994130985654299095106985404997609880448061023233753821978080679077195230294893579455370783305413360742482445407686586358360459281145477397394882997971779817582063342555317736794857917418056403282580696219957112285474854672465345690967463898051131661102881290665693648037638279043711449312798379506639327243611764361652175973886312090526083734231292993863319410485109362641425575392838649470266523158404988772502841708229610291423087012850730677398490022180520086013558698293407898037102647630794845203560819536927218094495162055847769671581278931580984258345210606539716795136496879784083724282274780119752875718407714329717596864716034767844390432977203501197203603353281774927503558082719044682490987938027426778278580036695076267431077055627418380865809323284436604201938869291679559374621642004602429771560377052806428694940492525703981797635017800133863009055692328871390417154068340648004441558502640184275767230329815344717922868216086467505667732818330060150186537324657613220294260441875977639398132483528156838942057254557058092481196745658170126923667257514912459800456974187405565193203979856474302771902058366634478657691318554617950243077654079853158274999146400490870812777836732887257043874461730232614348513756490576941365484054292032528432273757449388954885402913719951878846979639536835687971288830695110810096603575114079695878636750982623872227734244897921218681200072189067206464032950001139485398906372747494660643508843886929787468513293146015287813921363836736684972816188486435426250229985876555403802485278073519906845297080557194055761030841864335180647080414517402472760680837217809715583297276579180892877392309785962007302312127781309902721183582186255065473775905336020743826308263531236986126573562016287113356959697037935657866144760762296818585233329415648195542300163451268864919743660666077725834085058273239840690427659097491208619720001921983572225882993486984696539156200089648598311571497762005523391519240394636529958932159902205790755335249489521280943737057322384886894661064059693674489487523521884503066859061912702478696038499346342277166837343281761204962754256087143348000809509805684651219587727568735857816453687319712391241019525996756973490859515689042909)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1238076662218841188254977272466,51426725805370768604109306935763228469309005914198568992680608,51426725805370768604109306935763228469309005914198568992680609,28272087579186976185790457577736377920600547698869811613075765486611770019,309522350427382513131170468,13203641920893782702312004390577990345501223593,3783299521305122719464814521003,18600585601120942587113599606697196462533651124,28272963881130691713100072740921292332087678494487784370766752406708333237,28272963881129687278727730479815923224963349797554405504175057592195656374,1206052624153102375565193075412395384049029044174189354483278951751473145575884983089011763897,252573928385564775880719306025218255546,51427657640486404531007424477976003725943325027166365303089855,37192960009647294950088,2466275196732194972976966970064,421295169984134743468096369371377722461624622933733966367968635603,51428123617904954418592108239350093154232416724286054102641366,2379064286232872618490756335966892406604485731505324769727585358110361761912629996,6277841117842580801457419299930708150486222018367936441070,6277862065545325630593763594758273985954326182254688873200,421299991999890700417128431834566352408726810436630489837748529909,24339961197672090489566136931363574,309521760077504773130824442,23041778044314926414897535674624763,459426790461786418826849020,6277841114919399115386846944700299001587312760199047981821,231604941448699708913823768024151955570383374030614833878141414033336650214142,51427755732175102862546447021028531180175583406511240378231551,2416730997464690779610332048129,421299992073462461557731977121553041154539720294322273499835443973,212686865177129276496447943445840833303,93547390327502673548767932423961468300124003937050,421299991680996924964641818622752097889007836146324516865965992798,309522350283216752083872617,20771713123198322489190257431292784,231612120100673533752243646463355748686062366083745028514705663725271100861304,213351479175094277213506707967919958905,421299188530856596839076008765911339037591104828353557386006276988,421299991901787040558885515386220293498807799104037143219213871997,84416120086082913803342902408424958847,51426725805370768604092973382637682344813793960412328550476672,15543100273229708497855277387884334691997845934711773930447128769133028652735116782466,28272909951365736212241750232254424965309573073650860937796711961534049156,23041659202071155018391145358699397,20284846164660239679069400882588550,1897362868810382410797856727009333539594394918573167433356007006132867568545737613,51428221706615114286644031027101342555106375182041733093829565,51428221532991640678579450578132943619652657448012584162438088,3451258267465642554905456814838041406269288228317901823987174121319369,421296175080628973944940238782409186270761413653344734122555124682,3451282950235041280007872698344074206263500939450561700544595123678155,28272909951363928357902110695049641516731780883768409029928543650057202636,3644650234838872560057064106968,421299188261089490795652101335292834363617033170396631370140920794,65288135712538406400816997892987622074058632874948128412707803,231611678119342428883852152051062866696896425673092410288574963882141070306273,36749301304219056876514,3451282950034223064332441246935463686096173502820983055218741911399395,28272909956299839182863918162816314495587323871279544540369705235039300582,67698542778926891814129941031174807805266550228211848174283751,421299188334685194986829220139336994976201917534657928347113139177,3451282950837741126319244093149912199371623613975960351762048204319722,93547211807222160429748622721670284016021532224493,28272909865788852163473314261188455939369690910018129343057286100258040815,421299188261089483122590093939285751552606373180673345354877283312,3451282950837765682166127561825248776427367388966448813407115301268469,26043881732821378181807250561346550,3451282942601178242611488557241310340812114678280021701937258170330108,421298987786221650322051773169497915650987432880612321315173346303]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 93381810905893632784179524641606085103694953946700023091006823291910837336647280363511011788565790004297533272940315030737283918519271710160571473877447793510338734430146627332609265459517764549577715166806183586875692137734292600837894680454923607394382667256831586267076680289465028400311809870495583263343588504802572426625346327274393915835284798808353716174628534915761368249714071997734905993205768273066922021752214272796708975686120262273233803787768877257820720295517918986654937822096404514343470265005946926135661221094945950085529977976595205068259396126468659673530262940213864236798829281885743474335764011509812171633007765237025914565909032843531775206574002672481708380852113238895563926124532581667337046637440491252246440605136531665941036527058455894649602513381642185011482389977386390530761970278125358673399510791836122478184512463379086481756747785302544085514222906814877294832218472004207747372383992556857616475837581809907398908660500941306542432935108330011159288706482210003544727290986807000479806012459474634836550671275279477723089425135234919034384706488053140466134093495275088449830547571796909714805842320219623727108217898248190847005967892283495773752762904678752168460004148159481447436926237894445290129309006651184334843552013640827267866997375093588382625751642520032017825401097927526261216321233257006345962845783094809062456300261711857514804502444172868670606594366310204369141583929993466088236966658214200676051675245566000214082104037204032161791565936008412511776200066608188779593534044211299754516472827178563351556448667335183043098437838344642884847159539373714225925133198948434078053642236244313213057301290584447814101933852169094140330370456411815041683259951708939355856208436276967331954860266730626550268489199477754429885397082799408653098347296276469886871376806492834374968968798874580841245793894147675413970623399530785705386839868520248013679539514049112966708183055453597986794071056918158697985192201324194331824193140894425298991897748131244767458291695377719346451770062401219309436477644097653279396773145947157068508687350404893108188002376981925085761352801894525844504034360273033500493643764330882004919615096588872755053525489934235122936557711950872838899812217345817039463366392498940509323921416370045568993079310313888967955398624544367759865575688827073921493951193630137858434178570424021273274021266948690708318118561457940887658224981995708607454929808690798042932021014945768991376594040383243951425041511138394190203561506552306574596622429288118660237992200807121452078615455788979426155015545925466329848292610194490871114002041943878879145726253805419239611549516264738334558352645732792136523263927123005488538023228637473541261256012006122816995901439322070736613636270090162792695107969062571671254145110160577887523927579471214824003668058117443419843013830947077180306694267923742400557238598997151709589151359717306427336554095269946527362553376837514292231862636729643998152324181607222812357759659172198498987343361778703400457623868752826211864413697208072971112)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51426725805370768604092973380771700719308198210404636492213255,28272909954657347928665737272250879400140340646504238112173345536987802632,421299992196062099711747355132060589613667540476830834478759717898,3909590726132739089,138255939232536870584416698647663914013,304684727138066730312477727,32174923050122514115621,231611678348552993829870688748916218355454146751126477568814199098712739720230,51427510547856898536051475881416823588280122999898192095390759,231604941448699708913823747070602758149778244604705825445501574200818832157749,28272586395794384834474926275644824906956163977858072070372963408329747512,421297581494720652073472202443081781754904015799546469029960920125,6277733361326681982576493379768642203167152340859293183040,309522645683349901532933185,3451282953449015436259808815883448553223143523016019703168102764031052,421299188261113437499979768179607601739601089467673693824857582669,28272734691963934294847304887185267660829813327375072766489201150090194000,3451266496595489828785727590229427445081176516934956974126255053909073,28272909954657347756912483272734512531730815675178939833482214325965728851,51426725805370768604147420555511871612663379986785590557191252,207399332327398438530536743093724393142509975788594410349534849327961271444027470599072854,284125167235591924536388704,3451258266662247107533546012550031054834557568243217279929015486819430,421300393709735160571494523961403901106719042319775516672222211176,51427902773919140573696912039355068697913274667544865527475361,6277865082450125114196530081330837045438620160108916550823,51427902773919140573696912039679666536554909772173903714495677,28272963879485588890289929619636573385189580626182414886555450959568219328,28272909926677542588360858404626147724043168718302815160715382378216729796,51427902773919140573696912042032426050578503541351784863673682,3451250038134927986581061688852606796396520447086102365772328643505562,421297379523945599579725103426396723050613787758875272497431752133,6277820161370380078945292371849691694533250118227065744841,8544974929186161223706958613203788041604329003777288643319910103943562663320898180447524732317139,343784270716518554354792257907122142840481490826322795459663751010850797661659,404843138596834972907738428158149506985280467200319673946552675806,257256626028969449865796168400217413728899862939705463795649342038365731579706205906189619941720943375903586447741973146117254655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 67740056077318992083646564374222321700665720486065700481403472902960421140279928441296435916743065331231949441862014921237988580178504605402474919565685093693609756271253712765599684433131991066942286100758715349739855053859368121142246187965141882768766580664441525336906376342176218019179016071389685231318254308979697652360766123786849414272527869714534693197363845623272847974339025367973240671409844025961403978618246921353143956824871050238115422292746738355925160150864113563927277878955471012758846620488966332773131221785162488458844675098622710578781266387345687780350984463525898505218824107047985851107778762305887511699193740962156351984805606277485230508999426351940726324478016103863049794954418954569814619266624641000953099648019241171259096575206158279771281190760687456517994711137544297455921998192732108613756421822324956105261576556301742540148203805037633636198029941436388230165443879771150703505371504896102403082409806590557256888290246760164622688993792103827321726386883677040402401379997574498455696446072486678502345201368302690791649386787904064919199255082078790224903654903412030290460200619555515900742901610631348446114791756333989310713317383785150520547177673710167489340934084196520971689234239998170868615364127648506922833954333971522541993062960479182436666273186164507478809603611298077319711409595055485492497773307674127601590788215280110744229371418950349852682229298035254880552483716827766381875105311204734841205116686679706090268442441608613420920021354610112533316894147549084007911398353945735473049611853634073481925481285350358108943708869719293959860530157299686930856192635355440432492279726314542709185137991653260379114713454753094687867164974922413689663946362423772003012442233214098033951979269787982115987499552872753151074396441467516329031249519474041445255016854190688932036441223325565066951201450518318238979991159942288804125877435008039380755933661164814906499373433687482571233385457636846552569088317231196049120497276346658676858245627567163256962892482978509225704151395848044697854078576969604753979560908180172992899310476954942068458271458425255222642869332439587653187923277707719334898795831421987977723820251901704946551137030006686340365963918800342668935255899693868578707400881934170633834692285915550468508507890899406039542318236505540048018578977094126126248521127718753872955720160600602848507018790105361066459989569383198593833088090827071593150185472884855704432281982397577979273177079230861980813730667990696995408061334877178232534696820087441310485245386699189109471921217610053950279933650109640703632689851286589360779636245562413465082414990630477354591961593708712685054157101709171845057046459530953749085155997224316134629581221605546145067033234431958325495307109242316627655790298418203653347183682058679394467652342483798609908424807592272847147072211386645865506866977463898596987333202222042454238500455388391179904381877792455085367346073022)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [85080896432356078487890469630212091460,6277820162831926339562611332929085534413151449178751020624,28272653759460354233561796688351586004861906816603848527777398655336492625,231611125993140993674645764574822504289193784744430638115651032686032375950931,231611347037751945366150076387327040551263804364205299952182037551319320800853,51428172618852704036374947315118260662720689691638071886261853,459410703171459715525684833,421300193136730745030927582977618899019497178333385108412225728169,421295169984134743468140981761444349213542494381478452784157077165,217629966953473944232963759,16876945707096785960011804034150096,51428123599955156684303291323701986960019207747626804592947004,28272802091830602171446791554722985209906497420236129117920403909115817789,421299992073462457173227065128844286543485222145473214532037816144,421291956108046225487545285445199198172452765661239816789456498513,51426725805370768604076637167972792590134038045315189036560210,27585255720133382792742142189809491,92082364671494876976240320940938712678578795753302,696973397761173752458366480077894745861975,6277847099768559362164500027903943471867671229716405071708,3451292827680655584499400914716394056523373682039552254558168700202870,23318432048769663938429,421287737797597336404685036442226254935877612785885364910499475406,28272909954654535713513528281810244659412655515914678735335166981658554319,28272909946419378965766441827625528901124607179084636197313038692150849512,15543196610436603920895704198317518022788802783080321999422555653452087868954476720127]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1242265652694787324769713954511014231560196902345650733834854747107870447743777101026311241656768100633197578931913725101796740839639915336835435451217621188805021288470986187788248475267701746187955508107756571116730812815590023488802973742802134280337925574922242998427956654122291594961676144261530220857055863560441358955192222684761239359856043042275449723799552678794013559214919607276881228956527556088998135853934085051181457109932832215655049033037535118941672418650480958531138230421821286312447496866091143494046311764599273398940174720949472320851401698843935047656503537834864619891695424407035729061341089339581482695820389694228131697821066083001156359836879011586514545602790268828550224475387312639871064148631193107153438113075891596346514737683477656658155566104226227030785678094286545600887636822351878212052036712770187886926728287796241301564200471316860460699461792158653209516060321931704305562425976432352504206780178238207176181308381702712377369709076757105025716857358629101277774479306141021512546047133040005435229870407462694028131441435576032689797478176151735039795765617081032248933269207730553041036844919334228588090997243201323685065437169546846225397210548595261742122819609006981920148827481849732200322165683640805927047354591783662227942029643878163998617962585531482193082722723054033561339594693904638720311888807508071490665887293799160938118148145785139171219035555986360189179627518115694377097026127093710501800078563645446543337356571861388941535162309398690082878582069914862946324052016429567827016197645634013474410954008067479961541152794211706533526993977441595940053273638157271437564176405411992061005726933771556922430096759489441677933178524382174618126585785146014671570927625596784046507244992755069938512482381618678873848011030762419932868495647308026556782914849262134822238763976575394609746270098549870265502283675356807928234534838643864710469287881720274707517829765763201004211308056809498977372903913764688988434519574064674482308212481814156235974444855778010020774635893021652799456415351897533757249290367961610903482739350381992872901227823578493970636573799064840571681986755720891695242017231660431712901258465185022227422954006590170906030640555940543700921008777949044386498997694332566216331866656078623577643244716840383461807979365266471660564590326762816691137116992855740934245723476518326326276882203054481017596067112309917829515546411008639002788573823654140213254948565596303207853096445143394728190005362189508871624465733891425265561524864414479853767187995300613377317044298993992015285579128308187760350017716290423835359240774679807805240100588384102602394881452942924531514569008764297673615492420304753054733389773190368080665483877616243096218408982679954973875670841592612236270104547209733929044304570421717321214216944972514553713753010335830258400568786541202722489474803758254729365504070231962582144480800854495462440)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421297179686652783558208590775545801044072926408697721470644564028,421300393685355912046343312419633639645050198553356402734440296510,421300393685343939424930297662927715058900586762859381335048237120,51428123552052613465324875784165893470572129289886617196998723,1897367392601570707298520221628291465311705121083635012239391691012327517268652100,275661652219459536560631877,1372183344897690038324729412594915185963078,299847252287594820502073416,51428270713527249989951771802624896410953554438558770051067977,28272734687026817898481528505856878938586948552333629708275596523480199243,421300394028506206058566247447974012067194694080529241095889924172,51428270683597158003670034891405086049865547185863746214867021,51428270572848948387022930673228290996727184669995548606902350,421299992073444490568045535597778316526424302692107086810919645263,51428270572848948387022926020930305749521629506670837625696336,421296777829506159138675812951590168194009204108009790953768267859,28272680767131876659130740321825619122645801446619369294129194290018955350,3451289536270713764175059985361043033089808293528842474410555833495640,421295974360472057022125027213838073026558331216015878157958557791,3451289536271081578061144625901435283051164612204986118706437192331365,285340734711847585269067892,231610131925939756234688792526832508996553980489313143582876629463710227673293,246086461716876102251274112646394439924962680228540439614689408113009259753679,6277865060162225144900258793872598225168306802997832102097,231611126074025770993066967348144208088571853325944289800138315659425101033684,231611788776469857700599241116177752783113154522623138909599830699187547058391,15543226269498356045936514899106218587513956385277732913779881860703357282999440683227,26043881732821378235887833511899364,29856974740725743968921741038104861,22717140643576434645281518821978399,499305107032317927720136995,231611678119307872886413895659430043529363558456160615671726158112755165344036,309522645665364082809090342,1897360154933196536572833549165496448658235536276670932985564400042329505222537512,6277847101230105622765201691845418928829558578256857182630,19489294632819692490676275904412443053415476387431512629743169808046932794394188493239,3451292827882920643583571361305227175924142714000371912665115363553727,421299992196071072235495927469034409017285663910224514734239953350,6277862067006871891211082069040039968972146194305178841544,212686865038479994162790933477553123785,51428221595849364643167540600601872641524509398126238771360202,51427608534775294323036107237050453662684545138886894366405067,421300394028634926719370973411522129679295288316706640349327438293,37783526022810445787608,2582563900855975156711955489989253521901313821259487159044425421555238237731294934656610176664301750048213919197062672895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 115742985973524509285937734882875822020551238549128876384708439524121296584178752078161474109197096027231156340098860213569476624713118897575934302242641870111354978123169410005583531352029113758835420703745748919198538724174098211737416815152731076743998330957389064435642913737724229662140960494780504483235282917160810530670434906975605497416749945887723303550334297405212495463903643280224094019360902239941935291927251104192741224861421734358756196490476003103675125161032282031980656620578338211130443734629773565924382207111700888647393252817192477088321210513106800986213349347438269239483320701438480500177213121765168133224285122470756996182351868806630008799498909223233567722685383405280123189640216828528090119959873685976919557229155876006362392695926534226202123373673874216530128640297364819445039482721989466414660340615443068106199966281347257240281194573233260314253039707889271285429923392441238213115720313211621520648427961177571020269095405905058792681552841885179068567427651395889917514691363859690685080795726903245560174323761344423776462583460357264259804699267572229105180109874518517485141433874001144222296651643314050681849458664481676526859192254398033308193084142520073058080196936831570213546341265551907862156913923591223630846117236797700998413868287358744895935433593427507910590985100469298603119445600649446925098895181008467118859876897528780002075390016734695521729615036048342179526577096737192964485037593343877271064438303590568780961922317485543246348047833139378929193687849848914829110612966398138152719314905722370098400606595840225874732344342284016775495357844069237563748425276952015438077192373524927978977164635167751043795322666858757927636007271749232779484419240546223207784690899365716034624368815085220158011356416319870511792729674071202311364159483465834388535160287917514176526391647788009262289436770415294312753158594317922834604018830736716845750848713903844341837215868461265982904527110037357871553588208873494649514556412256530874400867224686530160002666410557521863582747380733216682220489722422150570764003015344258394064517497929465804452950634955972569249403459941926138670747153543649626370492667108827579211167705672222487463332536690233570681395165931234185309985763799560213323246342809942315018692836001159409879191539244702355386945002697355818933439486882895113922704652784100850039021551231539760022400185919646470243600078221205962637870789825658378201414220431284125859581853844644281393684548304513274018712698585920133042838562306071135318079946739597209870962834519021021845289642804980678608956373210317687315044505619109080722789900597185004142741248936313163459182095449749349304912734079769087659456967218190819268574934209974182356327918108359110971330657240684636100324782171588829393924709105812199455769883337716350263467556416538361357711368152542492183434789715022054953569504167268237915893118304313616112913166240882139455073143910112684861935020843285751197647079319859165662210641480639704761855822687523551998696454654955297074385)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [164842445774226607383377899732192965283,28272653807186615750982030572245771540686026072166750954455874857086136996,766317930897634753645608125448358765039260540840358565,6277676489913423901864821276350428480424325625616654054054,287144239879220356423263423633149571756,51428221703602957360300350953923147988030623871318833299894957,28272909926673324326954821247444390270536214098937680450720183321854128814,231612120100762399234705715861215087754629952017772783720128944054029901542069,51426725805370768604207308255326890048586178745453320051012282,28272640309110522333615652362460556604022764854791379859804202741351232191,3451279660431228238523986661517630156290825638336497089653847398200001,6277856080696165383832729106727158122448331599207096824792,23041411575373391781799358620021722,51427510455060678906149188256172813848840359925527771429647325,6277772272346274280535787634584430265819053982756371346398,51426725805370768604207308257923117668537487828509403743433695,15543204033796842161420231147950861395686138797347043374230959897470298564540463231972,766317930897634753645608065960744040674709486668002278,766317930897634753645608065960744040674709487473308647,31436639010990706177000,28272734691963934172184803893949570918754607585818435441738848249811219433,10304583307029899939650846805996522,1611772695421317111137172450790784971355115,290413120878036208311859904292833545728086636578689093878821790674050322576364,6277859095045344183509156662187628694610377765760619951085,51426725814350600217800016282943836378460441611875266243507182,51426725805370768604076620552623142431446113881206614838391791,51426725805370768604076620552623162243322445725749529923204080,766317930897634753645608065960744040674709487473308657,6277676489913423901864821276667343548333022205249716138994,6277676489913423901864821276350415181207220121381236421619,51426725805370768604076620552623142426610410602748098139567092,51426725805370768604076615895862601164449547162293096036152309,51426725805370768604076615897647581963798051088438987284263926,3451189148037917379826447774245601278381292806811533440537956679857143,4314012754481899964483127009598707994130545341723130893903820770685944,258751221531129100768716957888953664004522621327008124433411194288974986687481,30923274822769763685087532710462934940997100894555844386037814076021257210,3451189148037917379826447774245603272223286479349639499775631892067323,4745371901156310201197799250991022087505205033088795686326494296978428,421287737797597336404595675570413881088250342240266674274571301885,3451189148037917379826447774245603272223286484185342778234148590892030,4314012754481899964483127009604157168761445229912745331105961849304063]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2982687635938969403439846543511648954182248668382482310971915246502950558013239030033017834049844959652964042553125209188206391644566509236118472423804822001264128147054954251889317942698964431601170259119172846651174803260092968296424651398394421534267484391710048118618036054201797847203906510614905256635467479707963757984458459172612478590254259209980345883403686017724223533471126917444336543234390556030482928540520468259242398226575879479598206133929113107801480885323386792925118820464757766325227594100484954019599307924519770799697855262840693396654113555525427544648655741694812104098821543619727989956432879645199483338730543271654930582982577960724299190513486678522845182809546682797553346715695160133305926518588329769286952059720662179348676564070923809922874527914365875078842490802293337584564035903882097852992112550286633738380306335891155536096176326524853174939298459574083698226141119322493007849248195509018203392793557273782849597850597309854434657271619287278266611792845256233197913114107524166310422515148081361821632984632698724203244237083733582008392739299989070011604500485937220118100724523177118329897498275436624311787054146869749702274657702692482597023604017840924415119033579760130800928725825453563246049151084364148417044496463341048067071314867069138281898044534472620749061672004885735986942010325922452508554832140300676146566480929839192972119220900013947031717363618649476793005971159306952977931803457760306069273722600701019829824481953969470022645675146076383768777390464952600567282916142023997990661202119096207734878798271379188710272153463121037469273683450286276725252026142096420227132658980072354383647179238917610422753919849787943201347626059989087677477651272024561484223571642468373303888711833035656044416082189899900718288605669206816765963180805203655681100284137930391442728983562662872354081415239440599334455459084999402032559731644204977140194188444294562587351853723475240018383421497131980045907168393425296824044443374814766560796271485652987465223667257720100205231728213187550286281963541388371434956756062141217061775737555203535901178717586358791017650393845221142070628434777178459651206904891875540033902551339727612484956247693813064115828552897462170652428130119824914212215676197938005594432960646233348793618883497279261930968506099461890816230805784710230894909794101519138599930053679876049176322736489672648846216136629133679297308851971185330309031946948761571192725780438093651853921914525339986000833946571531111204373821456284858590724876911034077321670608587478099897873138365832455244734408956620849388490211830999512991554998340111201415117022294088218034925109392366732475897333771876615197275454317388832428970456208163919038506455141810342954197720768900221544244067513500725565566786277499999049588495112729487545789631479597136141004091429046148798916210309942832961249565894319421282347981338412626880698171173368453137920809580431268268514913530512686919336118599107720662460471826990019623364118356)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [290413120931957747954849649102632451580399694907424746519144735895959462917120,766317930897634753645608065960745664114297561720730629,35340392484715724509045776462677217378314650984569870189900956851145323526,390840488100802891518338255458599745069561526102495428980303229030917500482567,766317930897634753647636663514333360572921241758774620,6277676489913423901864822007131261382060315031184761337183,6277739347637388489954846342299401496605193864339621066091,605597104629178812845789030087141054396193372067316042237150672317,824296064654736744349202903096212358344490842363388917735333104202101771290742210082736780549756661052887,2040858207306650973991366681013662575074565784247927769398500243072582844924218439302214346067172773931070575258457538201204338505215]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9881671957027817224851934495330003689390419279218804074396453431934404311921396893294716517100783034435941685942642839970899755440088963682331927573669279654239518720078022305596574968840042154015597705380557808207609993583095332270940276874996925993358426745121347079427539955321739526509562009670861249049554073358972895725968119878583198002541720251353857568885954512997350677160431058721054826737406814132539816564172740094218043553479087480906297177815464626813553551194230077228659718262965793782215912529477103225802479451237171434106257339199240472858537676935041554685012310467233289770878263947427274291168152094006338142229905701166176756507682757892451028276970578081562273763034805209528494890221959157239240658465376793169490743761780180673423570222289614450021675199211981206339998776517716098772132672077247771126991595343622234823858127173618095906104175583580574211960784110703619848546325569010783476150851665734527613132127176882804944437297771387168131060983234362063284231016152342277364931458029210856028430513699241201934016245837550182056954905477074010943949463393456915545192697343341712855010066525539977379267354217376681651725836082613119673151002153787822805416842192172989180218017551257364838389466023570343423302356270047077707791574885922163809651222112175517431391771427731785973256120762730155513142139641505990445395170000748930702859373351934563150696781321999145847530229888929446897403353420785181824147970767368221297700627986129716361994091793404221506855053568658030984475187758636092227613116679302223717719673814157952343648938621778961538968604586722766347344131652271796523452288746999208970334346843793292881659532500843230723753233345563610714870527346785162408241881350224022652487788453450572172343599120876920746083243549570238285599805173837146782621382050352749322442562269834421490373002780381012266984921559118058367721112589130469972264360181517106930145000556587177502132277367880865896597671405305553050914335634555030648010517558179987036500041532300788627267987229608119550044115997975727074107470105719607238260300373600709171077174880371827880579189920088583059070598764663350392144237946952732965225816907738099570346468763223004200893333787327945694004122846542075191185951490893190253740127527432937573988635129282350533353785924114509685496017558001438795393277955300751070908228891754627700229902739531192816178998444258905256007041663869695198611042140266388935731578776201597245052791159552842960219341891263512865900926159202156555378371944432113269608205945170150177342578889506484932907665535608580256480743128400209008539549012210811335637542913631756246199870002732620804788169745958357618780812262571431997683971832378824775391277834285303026853089320260624574223367311152423927108722622570953941389170657423489375567897705623350593270760326647936478375317715492817643937054511002)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93544669299027679888379890864348637777674497865352]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 137 s19 13824 (Replay.Compact.unpack 137 13824 2123294968622561906915799717060133488936128220498137499493790394311068272438399968823107061381807028734238634306257178890286597875746870835891730716603912671895702506122291947164807610389946024142296798565847130797549687574210321446781163926608678258216292619049942945766243890896700301412832218686877506022252177796911750624972296180816355125965225564806296429490244110466776238848072091213198848464747777920494386609557919958068238148388328831543981780034419001806232208753062962147324849067226006880699599985217925884221672698515720189033030872733893872250038207178472937098421158412618466565707715605940159721071347089498249297091218584700004909715328110682214363232534338559568711451788710729290907990038286541981185711373053469)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901916756783874666873493054713192891023360 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13960
  rw [show get s20 13960 = 115792089237316195430448824996185360901916756783874666873493054713192891023360 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901916756783874666873493054713192891023360 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901916756783874666873493054713192891023360 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901916756783874666873493054713192891023360 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901916756783874666873493054713192891023360 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
