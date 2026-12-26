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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 112709673787525))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 96217938927759))) (.fork (.fork (leaf 7600842271574514024582) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 28038955950083)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 50029859676187))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143888187405) (.fork (leaf 51129505521677) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 1302559) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (.fork (leaf 122606218076311) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 8265006124671624773784) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 99517145063587))) (.fork (.fork (leaf 125906229436579) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)))) (.fork (.fork (.fork (leaf 1368103) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 101716705222823) (leaf 128105521160359)) (.fork (leaf 101716705222821) (leaf 128105521160357)))) (.fork (.fork (.fork (leaf 101716705222793) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58827026571307) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 62126769446959) (leaf 35737416605737))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (.fork (leaf 62125695639569) (leaf 97318524526737)) (.fork (leaf 97318524493969) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))))) (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 105015777091751)))) (.fork (.fork (.fork (leaf 135802505339063) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94905178124558541550665770))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 35738356162593)) (.fork (leaf 70922862583841) (leaf 96716463925156082222497824)))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 6912811079))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 59928820162635) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 48934106488855))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287332377)) (.fork (leaf 103972048137830297584173128) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 122610379350219))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 69825498701911))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451415) (leaf 69825364451359))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139264581) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 57731273498665)) (.fork (leaf 62129454227497) (leaf 57731139051561))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150666052578913616040) (leaf 1925227))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 8855504637150434525356) (leaf 1957999)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309182643))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 136905775456473) (leaf 136905775325369))))) (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696187) (leaf 140204713140467))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3211529) (leaf 3490067)) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3244315) (leaf 3391773)) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3457315) (leaf 3408169))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359035) (leaf 3375425))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3227973)))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3277145)) (.fork (leaf 3342681) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))))) (.fork (.fork (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11678081070) (leaf 1138767)) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 9664323600)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (leaf 10201194520))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 0, 24] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [30, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 42, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 43 5 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,46182978195470,81369497767951,151742536912912,310099059052561,362875617185810,327692318838803,362876690927636,362878838411285,433247582588950,433251877556247,112155823804441,332092513292314,340888606314523,340889143185436,464034445496349,393666775060510,464035519238175,94568470122528,367281180872737,376077273894946,376077810765859,499223113076772,499224186818597,27651248166,19596021799,23354118184,27649085481,55572729899,57720213548,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,195732667797557,230917039886390,230921334984759,230917037920312,459649822396473,477242008440890,477244156055612,459649820430397,512430675628094,477242006474815,24430153792,398961164933269543421546562,58794086467,63089053764,55033827397,58794152006,63089119303,63089512520,63086891081,34536232497912903700555,239715280654412,204529834561613,169343313154126,239718501879887,459650896138320,486040249208913,486039175204946,450852653797459,521227842523220,486039173369941,521223545458774,21745864792,25503961178,29798928476,21206896734,56109797472,59867893858,64162861156,55570829414,32174977212080062009447,195736424386664,477245766996073,490440443531370,543217001664619,490439906529388,490439904563309,208932176760942,490441517404271,486042933760112,486042931925105,490440980271218,490440978436211,481642737930356,34536448719079703908469,244119770468470,230925091967095,244119231500408,525629111111801,525628574109818,543222907768955,525628572143740,244120844341373,244120305373310,525630184984703,521231601340544,521231599505537,525629647851650,525629646016643,516831405510788,31947657349,33021399174,31410196615,31408623752,33021464713,31945494666,33020809355,33020285068,33019236493,26577834126,26576785551,22281818256,66311590033,67385331858,65774129299,65773605012,65772556437,67385397398,66311000215,66310475928,66309427353,67384217754,67383169179,60941766812,56645750941,302267762492004626020765854,274909317206175,274909316681888,274909315633313,257312835670178,257312834621603,257308539654308,556419732115621,547622564827302,547622564303015,547622563254440,556418657849513,556418657325226,556418656276651,538822176313516,538822175264941,538817880297646,279307900653743,279307900129456,560817778692273,547623101763762,547623101239475,547623100190900,560817241297077,560817240772790,560817239724215,543220758712504,543216463745209,279309511921850,274910928015547,274910927491260,279308972953789,560818852565182,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,552013630640326,25962752060549764190503218990452936,33946116849130403926219,35421892403824187412686,295012731564574974149791952,164844231220559118622442062485594804445,309522645737434884140306654,295005647204103767823323361,311907879299243541086212323,23909610725211147210980,2416152806,10469216487,36780085481,38390698219,40538181869,44833149167,3490025713,4026896627,7248122101,11543089399,37853958393,38390829307,41612054781,45907022079,129756600832256,116561923903745,116561923379458,402469848453379,411265941475588,398071264022789,411266478346502,402469311058183,402469310533896,411265404080393,411265403556106,391704363136410020340699403,391706724319651455163306252,31289353326164871090445,33650536567599693697294,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,472847183614227,481643276636436,468448598135061,481643813507350,472846644646167,235322603573528,222127925072153,508035851194650,516831944216859,503637265715484,516831405248797,25962752060549764190503219527389471,2525699939344351588937154498848,25962752079892577304348280902127906,110874169635,37635807919851809476901,257527913381994995692802343,2079965361398734984301899256105,3179184782133857213496648732972,111947714861,86177911087,110876397872,3050432971794649084212494340401,139587144321126226558567657786004550357399794487602,114094936371,4209126706414113260082641113396,461828554846805744978694454,473913975381508598435877175,494455678061052546466844985,24339961177119318538449310005236027,23041778044314926414897535674814781,3644784427818549221701916823870,4100197654363700845708936089919,2060145022143449308805405741376,2476152119350389026210031046978,113021456707,82956423492,116241895749,116243075398,301056917940763964056211784,291385511383846930658562378,36750364204313750999372,20771653705709708026163038458679629,461828554846805749273661775,295010370147117758516138321,278084965896596592349352275,3268312835528038054057002471765,291386101679666085457367383,3060342529211794655077981491544,297423793991242605182685530,309521760167592166357209435,308311653576219430940381533,28042366043830084112735,229723062631056051436032352,102284431715,3773395991840173693419877044580,696981374102783336584288512231770890441061,15416443854579744614076152982016358,110337495399,478750269027835068952154472,102285480298,37783490022612003590509,301050571450086497807700334,308304126367774272855937391,2198811231504886504404969623920,113022505329,2535609513438380717716632736114,37783417958417406103924,170161387127468202615645079795671437688,105505984889,20771653705709708188292620749050236,67797605706495997883648211980384342400,309522645683378482124132737,2535602259293131225968621687170,102283776387,3773371812585659403319760785796,37783417958408813056389,2416744297419774144189433155974,309522645683402684265075079,27009186215327559356808,309521760077484981921517962,170161387157184808187556202357419348368,309522645521242297663721877,111948763542,301056475002715806500065689,309522645683343297752043930,309522645611327497235796380,309522645665370692764242333,20771653708129330841086737917317534,2535609513290716715134036709794,37783526058004213338532,37192671763905632932262,111950074279,102284038568,309522645737421677652578729,3525801946881099906468214346154,25475964356764217491936660864537004,82956292525,37634727005355653271982,114095002031,295012731672674566863458736,2357267556681259363553881133489,1881880445346907620353327534514,309522645665377284733538739,2466266734841771506305476989367,302259054529800367040696760,2535609513438380752900200042938,297430878405763610013012411,3050428136091370625695795515836,3773381483992360453135567819197,309522645665335495506235841,2535609513438380695726400180674,2535609513438380695724521132483,24339961177118580650671964993720774,2436495720376259463441191571911,2466273982050450724810612576712,36749283289814641971659,302259202175839138057359821,309522645611292299977789903,308303240906033336071000528,114094805457,2535609513438380711117683921362,309521760131528172617109972,696981374102783336584288512231770889916886,3763492480381408740881655828953,302266581756288516842918362,37192960000856571285981,37488324078818037895650,37487819638276377055716,304685908918637764114682342,33650104160455031427560,3525793483219698919142050632169,36602664210315653419499,30830530399284500837764638853992940,37783526084399740719598,36749967911737675616751,2505862680440595587326104211952,308312391481982579375968753,30550546517581829673458,301058836456188620449812980,84416119848346442007584596206913098233,4594126867935236605,24989077542822864908519858592584190,106042855935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7806841506054230192018713366874563023860064203797566069780153782143371890336387280620778218996215943997213827513792794498940470534995556245590862048748603894275696346593519308605698167758453494486712938754058449774825128669049484645813734873234117273561815366970463330045390979714200759391781378159723191530962091466089238920268515953268662681961360104438066441074377561307773446144048328545936166328451293901259566084089072049627296591840367472414052688246371855457585012810098485630788739160798254631165797563487417187908501376833270224675768975135683194231051362699795933338421683863881905653823888213962090934365538229715768372084168497930895383590721780683709494950607514061088284996696179100322305776856637471009217132170666091190581026656049461230068459074482825228597565629489633325671854912052088517459563955862352552277514837986380765723474928880443265464554599302831609703289278164152055819549506797776038586594363251918980530834490645737739875162617503773597296073887105134859568311569400486686452795700911771856927209587414330054608964260987771064371570602559772223630137125520045801378308894354918677467147175081697511924243753819864207922377277379450046936814649759799824265289696400494641365959170266345947310276536061886235519664026084127961797035907842686053754428614086357527797604210005587669503621770842673050076794938203193742239248600348320512204147524087316468240462100231732553355489936651449502346724958904909992801089100537277505061111483266569412365236535973586875084987921944449250895951616869557572920610685380071103055084178608153244519100756202608869594621330218111652577265026211842293862548062441274247697556565324390555217410041679510841900266282901164609434282025519412290404612465414312975423293144636317903281954512899369233158331262883334501511528305837501059183834439779705572206520414085611686797532100881428763204971889388127074389510176340772774045532821041676510205695933430125979568197530346894983077673057662917180473984156922946487527217687191758294008826701823919433602682355552420588763406029845525020605795098918155462758484226523313812696476076138295766151759649255525317361245057278722549488361780569955361617317552015855492809511777627766351800095891668133267123464514176914556560140597201584588246135133481046385587608846910234978584104248329946036431762315104112875841643968678030578274930977634780364265720828993245378812277981188841565754309787823553590845442373853492620376594211485273502358609870303535824533075218873035699514874356130676088455133272472564415485246429722672355057633142381732424190777956558834096555109453178896083895965095077022252212868377964762531388140412930903938772037129389875903061727678981612943648656483550405986767714945042267354351587080802069233270122610679254426031122541142825550071742276391730001620420051896062965817670256309497923258997826110583554419944781787032691871564305946918512682216021103421714833158541167024857870612436708326269633825669816847978303713295876506117550956904064252220508043181882499580196517099524669891623581062367242998370347988292286810303682499768757631479244203564258595965070979135529005493571271305056636825232608051959017029225452755302861578520722611362985349905017494972673077596472452860257229788513124343554314004686955160322893965433422505317732680508418433468718602333675206037001252379004157402405987522645025614797604920408447157307515034245265784852548892043095204105587744214252607847751564773532624390982513294470366466872836153981716641500332828572558965792080855894730330867171456389500580297196672148989883077207863520148994849089721377174850272261652393472662715714171366418083108614412975800322987812483933561830706008789641714706283286969501877427026135358039316201489966558784630380534153673654864962561828434925556821455041829866114249778131572681876636313487773145549466144646919503379612537652209863968490457346115809030478467416216252514172631179910786823552909429601545587610040925319760545627745795838353806278447326790120202685014907553544932878172404731449879633122789379962970715662796623187768450843413941663205457821110116828579063862546690095577018429248344164423214061944078741867129578779018859190858277021534244838627811654879669116853170453538216131977813542235118548227783169185471795704236039043000356853828516542641030787197645744995565570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70456386216624323759461067773664432642,309521760131547963826409989,111946928646,86177124871,372358007887384040822149641,43204940494870398008804077117526118923,2535602259293131199580342620684,115170382356,94768239125,297423351269384840449135133,461828554846790351815905823,3050356800613450062417428124198,3050356800613450082208637424167,30992789678531565876414272769593902,4129908215306549972306515071544,479948568225676996370371130,24989077512599129068293976579412544,70457359891139638563532955323616924231,110873776725,696975387951878086046353748768250269405782,3060266366442401038075685769815,631607277945756658586032111525664624611928,115168023131,30830520495764186410572067213316705,3060338910847023991884305273442,1938453072505124126963317885607733932200548,30830530399284500837764636974944870,308312981777792938081489511,302259497341767518455140970,4248764971648702732978275488363,22716853402797709424417319644861037,22717170333583424789525594194350702,305895130246645672203162223,114097164913,115168154226,27585315141253940271372237661835893,276871759909884336914338423,3109858930269051490465220039291,459410555597551108461859453,3763492480676610742045980365438,115169989250,3773381488715303467134850044548,3060318349957280364977865233029,25962752021863695313052498836361862,3050406367162404153154442236551,302259497341767517109326554,25962752060549764298616000473764572,102821303005,3763492480381408725488492253919,25962752096817538850997489246409441,111947453154,86177649379,3179160593728676871368181158628,298640689452888005488022245,309521760167611944681116391,113021063912,86177518313,3763492480381408776077034001130,257527470516024240295744246,3179141250915274771736566305527,2476177510334501825987165655802,305885979562621034839184126,309522350517430315079471871,113020539648,110873252609,3179143669062061910572315120387,4209121870120538982411143484166,295005647186089369313841927,302259497341767517918794504,305885979634683029876970251,461828554846790343225611020,2416716485041508486718147040013,309522350535497504375313166,305886274800611405442913039,696967412583903376551116235834102146798353,24015403004543193405155310282773270,372366714822651027402134298,372367305118461386107786011,2466199027616526871086307971949,36749283289818937463695,11419108681809525855312200160143009687997944720,309522350535497500080346002,3451278015931227928228014525113691039389564438559886259856663737439125,34831632655246777521047,3050424501049698372594478257049,696981373615926283982748220930853237167003,111949288348,2466271563903663596975080739741,3624823851101936661010415195038,285340734711801393967174560,696981374102783355927101626065837685216162,2436545287220325404174139560867,32470161148251430589350,99063206823,30992789678531565876407676504609704,37192743583977506771885,85080896283817780883480220993607144366,114096772015,2436495720376259463439580763056,23909826915584906826674,297423793991242611088888755,302267467254038449236808629,295011108088938300936131510,33649779844097590301624,35420667275173707649978,36601258895891119215548,23909718829193849738174,34684040540910610682816,33059484033738884518850,257528946796050265823351751,272041074722333990310548424,3773371812585659403318149387209,23041728536384761322409794609124298,23909772878986988360651,32321614270791040504781,696970071039894946381681397786508253991886,297431911243254763545629647,3169357424292756897250105365456,37191554706249824998354,3763492480676610709047746139091,37486702611429177889749,470287197922664710911759319,459410703171527897864082393,25962752021863695313052498836493274,680637185043761743939122031412482794525659,252571493743627527547370546258772759517,5709671416650001142840272022768066078206071774,25962752094399687247816819125556192,51428123567027524616826639809567148931503330672471069609071585,6277802213400281089371952911719437150971847102760787809250,51428246145719072950213014470044102897655819095502587293504483,51428246196610387731380196067278723721878028090567002818515940,51428246193615405322445211258395361220901859469089563871187941,51427902914614251363340938988661279551644728871526194744300518,6277847121326288359397058040869466865375949469825199150055,6277865080258407881532116927748691283061695001924287239144,6277790239317188031322755823904856339461753706016643388393,51427902869707785519728867754000330863322847211801677528994794,51427510547859457323561002463471070749247682100723939164460011,51427927416582145507370027681698743456177529625609944767042540,51428123576011376341143897550118218695753032824217584268121069,51428246148714055359060886992995863608310392346152680666600430,421299188604413390376393050866563464048498083630723749529296737263,51427657649470620292678408674897786566440475177438721837274096,3451282952444850801097518233024870503348795768994923454481478471029745,421299991901754104888514410125665852923490152539042948498546496502,421299188506336668185043375623408103288469432418696241853368275959,421299188604413393664236511529818582322699310780467553580289528824,51428123567027525731869346914858921745974604557095843914486778,3644650234838908650420291539964,30108185147923100734461,32173968282603196322814,33945143970446965806079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 72637464102219026899829823526561103440093193147840582913378002127509507061971078485598475015631909203360833470210191579862373910766865866516483684668046825249020201632063659117339701633643452092208519418888558157999931832803234103049773966787097703636475444816259595178335782828990179083719952372079241192477180538738838055892542889288606346818945263925077643622370139207879381919864331560547366813097747740597283798392861866120394726930715239934352085614896113030268840667788053494974695671500949593082012368145664418408272778732027630397594323848885181570318645390660821779506356060543913663892925707249507839730128147531797964129696852549916463263874401213340881087735955845413208219831626930254735578145496267694825700457731473368732285595747666097772762850732160305139324614848494211291133798784187839320203198672605895197317878807245637451025103073971679076544224547849626870843411203001639218736591966872298249572914063039435879835240084266027530333820202713306186356435100305639879754802174386592667737150783790496167876095571241411017961126410228990515382806094922329150123626094221440196800094762661976108412599103924054085669569719564238143146271838405625596084064721257077740112773432036823541687274343250057585696096076960267882341112803312325834906462498107669227816510868753617132772308460026820179334475052105240554170804569538853203471096807629782496863526683625862872805961263875965599165055628990162610110945320659100098524037602677883607361985085210082884323680976930588823173302050103060593130531225637304575319597706421450273254257287886360686855605366473815385001895430866358071474975988063957537863210037481195585573907738449754350461246719608648203405150071363477184744938179843116128160422473718155083650155212502223629082841763334663088125404898058455045185430507120702311570192208065582371697603569234073205183971421623848784280060531143680389075698652236597610387685372130664808554961441379623069597621268991429082315856781902971691252319733415793102039532559391054936285966595569685466107911270277625476928999965673696805393066948973414118303872881831221375323494582165086169796853143834574004078073875955445420155897819252582661297382341744843711558211878454359233739340255381070514200244903508824176161831276795188671739996008263933332994078458631005504717689849037310815981704319337989442520534919367941040544780950392694356439948419976105095884604315820781161367688933824871626373094080626122412853070362504009865370228269102745528940131550774444179771213956789827415710348472552088591547628280982216853299188128070438798698587421070118974844133640282579502644766697692974134743736935674907666967600302150209620905168896807878022595626939135722427330486076565772687158770549092729491947669639385741078678561581443946608761235604956464781692729973089222815294258051767494560084102807067035392281683351160195141001957527624668947565901507654201839780378704965053794997430414740923000397911498289769954779446003416732580994855631406620692525418423657607825412945193827147672631037938389029454226937338382984128367155668389797158508921134573179441929600916405423765912354934801669641430085585965770836360640851372148126041841244216080053788762886095430287059363527145859713990797503023950762529817282967362009727583026449878195360264432400720859038276857129152441769334633519668622180252231001167459973774032477630234120599302625150801295504071484588424340827990659745498576527684264413912287271244935340308452970658930017917020693053409015591271874972996097585453529381747330206705779533)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34535439789602838221824,29517817271173190390785,31583672463447323907074,29517817253581004346372,309522645737445879256585221,31436639013189729227782,340930363831959589640279047,442483380261475680100226056,319167042135229309839873033,253902021312832249476518923,379621450313938522672108556,279289906697023172663088141,3763491271455336935668464653326,3763492480381408787059264885775,493257378863210619048629265,4209114615680069486109910995987,4248709354123799555275068380181,113023030294,475112864947218479671546904,484794307758040261008233501,6277802213400281089371952911887796996314658820147068703774,6277802213400281089371952911808568833800394482553524753439,6277802213400281089371952911669919549400431891764822840352,6277802213400281089371952911967025158828923157740612654113,6277802213400281089371952911541107292623641983507197432866,6277802213400281089371952911749147711914696229358366790691,6277802213400281089371952912046253321343187495334156604453,6277802213400281089371952911541124219356148143379150967846,51427755762111772186031881710788308297066974619396854833386536,51427755732178026401038993591599537376445610838479805659124777,51428246178643781389988691440723935065723820451993831326258218,51427902899642627430884419170989793965673397599260233643758636,6277844123421857698322545048756014300345167998587065242669,51427755732175102684135038253941444078565865009557419764487215,30255578934535570723888,34682797512225863111729,766316469351374148292782182023346084362060120269427764,421299389398127102664160571088986874236071734154491494116650554424,276876482852898319552910393,272040779628483008852366394,51426627722661535930917931701327011308522340966344426781578302,291385954105665107338073151,6277790239317188031322755824231672509833094098590012183619,4288455219806740665758913664068,51427216203943845688543974959536003820098804963322678175765574,3819512132756706376,6277802208284311729420261444396463741102781471818137900105,308312981777792936201655370,28272707685934903221529319821454629827549934350759637380216656452817261643,3486308759976618438091416278092,256314706512447436019897421,183777976401605026627982414,3451258266059571739237884338178884140595931975519275296462611946574928,99064255571,308312391481982578569745492,2436525944407211570107343934549,264782796933714012697236567,2812787166336308824630218069080,308303831273901288814613593,51428123567030448913549970308940314247925783304322047827416155,18093969492134259008233877681738845,166173297343346817027320409715485774942,160190797717480926928280161294508758114,696981374102783355927101626065837685740643,277154422952952319775224271699651990631,2069153403604909313644324564816465576989801,3763492480676610673863373526122,102285612142,83086161804701564202666733377900811379,24015403004543045831202720606360693,277153449228916991009379161167478527095,31583672470044662273144,1248192556024252897748193200871352530198125431272707207,24339961177118137820708011818652809,2416730997464582686614689027210,460609592719251970575701131,24989077562165678022353925388539020,4159633292952730481638818845837,2535592584787124932813792482446,279289906678997778231399568,279289906678997778227238033,51427510547860553449789000640659723512872219312988681113867411,392916535835196397548016788,30992789678531565876379088396981397,82955900054,61149356139072222536005628373580256408,34535493832798366831769,36306615475246240863387,82955768988,6277811198713105625099844069328960750443933709111546254494,37783490024808610927776,309522350535433726526887073,3060328028448395935792596391075,304674986644565520563868837,37783526057994817868966,2535591377779136125314677609639,3050424501049698372588841571497,22717170333585195676965467746669738,3763492480381246525530747344043,4040787420632753455921579234477,2069121502376488532258625379062502541661363,4107742508908418228,295011108088942715088802998,2228552016921805903403476980920,51427510547859456163916804961523630519135805097985992521847993,2535609513438380746312258524346,295012731672674566862410940,2535592584787124932802786137277,32911838036754411623615,2228535091959916952035344520384,696981374102783328122250460749541778822344,295010370201160965587342537,309522645467177110828192974,1388516896887678726222996641882120607732946,3451269782984314267055729017237346287869929699110085682465735906858195,1350403942564537833399225782042702287705300,1361255759516408360197053730528824851633366,51426627722661535395683719364668210083105964360993235643831514,36455018197933184128220,25962752096817538851017280992875744,2436495720228595419067758449889,277154422952952319775224271699652515043,6277754317798659670393439044284536252676229194031739868388,32764840562511371801830,297428959638095568348845289,2357267556533577324573147829482,309522645611320887280112875,302259202175839141010314478,2535592586705766480249178592495,295010370201167567220511984,23041728512206245164304390127391986,309522645467170511610942707,25962752060549764262578405214033141,28042438110221288936695,680641837260320210849177688211651086849274,4120019202840044132796371834107,3060342529211758617482721498364,3451284597949432654198258897862554437207050238663764613357590989935872,168822178809387606603971444087015478530,33208084954392925541638,3763492480381156550297638573319,28272653800597164623998058201540128173934364087856605651190987251002545418,2416720116099134423836301366539,79734543628,285340734711810198651147533,259947093583189105867265295,276876482852898333780481296,24015403004543931401038843736167697,309518217906306064357266707,3451291176753270920036671372352184433072470848544923524176267340322070,30992789678531565876414268742538519,24339961226686310250395827815453976,304684728399065841694840090,1611747450475625213286473300916752916550942,309522350427382521721099551,309522645377118313494844704,691536856231969060364920366684918390986019,307098446706524521676903717,307090477604956506113709351,421299188604440318543481031596937197919077020868038689263365035309,4143813095423579438,273244834714925284021343535,3763492480676610735434146157872,3050424501049698372593137063218,24988522910625383073479552463050035,3050424501049698372587767829814,18243686561005654557808087485114705637470836027,1065681701128784267321395332142932783121537472054203714,388084079850297963568534851,85080734004727866412416634278225384773,696981372966780223431342817348940668376391,24989077562165678022353925388408136,3423140386208716108,309521759915285021760066894,20040902584573217726409714872489299,51427657673417324620345252989665162550496772454501176553936212,51428123599958080668810741864885594679809330101280038984783190,309521759573011450078991703,24340010752750362402902629859857753,74445774203715787254945616538280203610,6277856102254028163757078647398860989538456020430793643356,493260478438632557954405726,5709671416650001251754816520731342320740636000,2535609513438380730910772794721,32617663014660034663778,35273309543754053522787,3763492480676610709049088316772,3763492480381408725489834431845,766339488760414677995148945704030569409314752432084327,24339485793635942417321298967958888,20771653705709708188323414859715946,2227012519653604516969650643044061765899627,80808416620,309521760167585557207356781,2357317124706043034587751716206,33059303711606328694128,28272882986471908321575609546361585732315391912893735021088130189690312051,549939509884731427354822205739844720661878,577178715886279451109385750502753301632376,19797493857452180447155474391045500,85080896432393560500852723380489983357,3763491271455481086042254513536,3050435381382074904257051628929,696941492232277942986023552320022304396675,226096137382062596422374791,309522350535497504375313800,51428246148714055180513367275172974330538719224405909478217097,51428221706615112234839341869558233637360389881674949010036108,51426627722661535395661935311659288989322880318985831216747918,3763492480381156539303864472975,2535609513438380704522493203856,2387032521352242679496432883090,2416735833167915194939288622483,20528215254729396253992505972135316,2535609513438380717724418381205,309521760131583148199024024,17039446328262478808116511819330506884757198233,1747775317402065271117677949745274446714272,85075865751010491825319086883372406177,2476167837747515529981718926754,4120019202840080170391631828387,3050406367162404153156858975652,671437375683057604647930438034640251926948766224063353494144980394,24015403015424706445376282373133739,3050387024349290319090063021484,2535609512847994848568916415917,20771713134087214659384079620969905,3050387024349290319090063152563,2476177510334501924960393041332,37635789863667294770616,1897340249191954155553244454448363675100066851878728682520322690441533445362324922,34536394557122156008891,43204940494870398008804077116720977341,309521760131563356989199807,3367345621852282959114673984960,36306507388855183971778,51428123614927877768822088450970225309928796101674148029175237,25962742118343085810029934066701767,309521760131563365848552904,166173459731331928607828339608989144523,2436557382677474330519436203468,2436557382677474330521583982029,2535592584787124941598610724304,2535592584787088910602568504785,3451258265255857517821119862748627186599594541149389013713982325691859,297423794045288006176937428,10225109599637741990550980380364518357369782053277582628323,2228552017806835285576793920997,421300193161385380657452676794937141433299026858285391420949698023,25962742176372263129407868882032105,388084079850313365321618923,196734912025631659155565027779706820076,3120133664088569131266835296325021518552307824308425074684085059882499324861093365,2228552017807249618943145874934,272040631477986096472167930,2466271569364566459110237279740,37487819466748268156414,31288416254140858668543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 141092601214713860867118707988569581771480776572215685087896698515947499519466533180296176077034961964648941937172392674807491378795839999774738915471853873656744727219676419868380709407019678228413472819865732756451004682504911147280053898803427462944509889003474809498627760002501671852451940500281377236015589623752734175771836130641489321409046854928463650044077101857526543196212795187075539745920461660246061230620903497417904666693527168592824056041062651214722252136963732020934668739581573419163052415453617324557678152869045861468157846758267611170725632498418006368337720494773624918947516786482223470469519077105079472899779028878437193212589762541276007566004467087078686939966695972172467992249790487795840109484141681531062481598843104678767879346745351038139229746128594011196435118003281933271603978356659949728724067956257887871200403605258726485769534126482293970308044673755159725786287279764864131442085659155531825115838344641727089037546888161653238949870505461705225022200364145149051704456498704613630184953579014607282996855529787109218200776927466176802511017600600559776362940154246927055807075517756044709967601574643278581825816420016156362895358012698843255807107762136984756563688169386550269558576312206608132287634417596929219881425978741470949506292914581141343058611418108440924128078223391084328460087735942578826166164440286353039510949008816158657001809471716640428120627134148132684130813317799460794893875806707105449058101502326802122213126412855540822547625740274577455579544269180432762293516898649642644979016354696313590953147790106387294597640090631921697251189250768112492787807105325507201942707885208712317051233370158358748068912958456288566288425895788266904343674430429181815872844138187376692398528638293674328863410277418038662854838647064002650752326950784546373852496758226997693247211670086367712368912438288946593696466209423514086593428202427698867234264959989167450433544346526383065936952072343039141512902889133714473587179689680714799845832380885284506846112595766482706138257171558112262505159775869727078939768124415222309181929923680120738001933276725357774867160784518116948222878432035269035517826994360915968199520659311005103202418216553251456551318669783301531824593233477874925811062348380618870312131983336311787449700641308092268415635998113881881169770670221703894057033676910506400424566536299501748677509619173341540015978967197511234243204324103549541985916647027396103275086865581499139587538683744978950167554938450415880016025321037190616045576003491020095285085764318489373852022524973862993793601528467451172105517074281181736835105384322245822064605285812670135530684283772856915065933571259855257915151709974298389203369000627918781537066280103002191541228802318096095138999696708061456455382137260649742568343460806584406683666839657695030837629399742093206554081330040841593444300439553490100354583988017010643755386222624731175443423879242749430886711402685474483869153252443362825361793911130672530550277812016283942532980075995913621758305169679967381770337702478062635301415183095011339321377949391584169526975249473936568781520010459895060249757208963386960511951250104913187846589935828232586772091569376106546047080691757662773007592632474233068926882742127900774153680517152021929215780049141844424590122220516232623021270923730404676117328391496710624000778406495647082087980060189200910074981346718010617255565714092371440484711444615995424263386044946141919641251604620954248460961328740831539646028289720492526518985643999602752580222210982301635136614805350604722032153134310308657088892574504188579966428600240550762607945274463498703021378498749119987898149222149987153734111616429798612120610416586812994876920612894781503221686969817367527589972391561364709325963984095698041469996636067227900435797586611931633480038629519316393228840597226985892536656928709718873145147975053335023826372210)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [212694653870081251430629978591428777472,37488107906035924112899,25680714304861597832709,302267762492004611255801350,4413800345921787403,2228552016921805903403476588045,256318840042486368486102542,36749301299813494134292,257528356446190115056555541,357850307612056555664676375,34805427028982903952681496392341016,51428221679674157765740969290258649862479629844338996224628250,24015373314535170207209913720804892,34978125583382422361630,309522350535486509255923231,307088411101201899805120032,149555675508627120747522684244203804195,297422760865450700576888356,205376111180557190199366586613709805101,33832128924828120125821589575046703,277153205770623905612335743204943074865,3169263123504034417097611056691,3060313513663706087304756205114,28272707720497329123130483270135035013547917910291185514417010583828076103,299836036667092439093909066,308312391481989175639512651,411053226980487224038823508,24339961177119318538453712347698774,1372183347169914163839232727945220235105884,3050424500459348492647939053155,362693684952237913229596261,27585225980556892053241351174395494,32616690140372225660520,35422018535405181605482,30698553024673011177068,3050406367162404153155515979373,2297888753102746234897924626030,6277820180004570578200721839232433664107580281765013395057,3451278015730385069889943515441312228253737845707760822276463302448754,33945143977044304172675,170161873984468820345710939664747959962,3060255484043646857000322864813,304682365846738904432776879,37634745028553745438386,3060255481682175350000681490099,766340951867705663192353561165702807892484591906100951,326708294928299440483630191592222973531912,4017553956854798091,766340949548422715366569863195034989363961117866366741,307104351286022945397315351,307104349412525485645633305,51427731248169064108923097575081217549895034705177287924291355,766339488760414677995148777344185226597597366151190300,4594082886394812189,35421856179289668884254,37783417916627104864031,37783417958408547637024,6277823171700250861112452213634366548191524703192877012771,51426627722661535395612931327752684388294472115998005893437220,37634745028553745962789,421298585929104971707521162777037785411471559079579414267528386342,442483380261466868974720807,459410555597586292834473768,372357417537512892522469161,272040041236183747312162602,309522645611327484350404395,309522645521233511772428076,459410555597559907776632621,308312390563164690628417326,279289021235282238562309935,301055737187024657055356720,411053227052551430178740019,2971186666095715317053902722868,6277847120231990792505160363502476055708472172511407019829,2535609513437822187798076266294,2535602257226753569969767323447,1328587323064012395982484063989364600608568,4129922732009214690340228732732,2268167311384726566704895465277,3451282951440342919855128822759274531946036622899147019829762398787390,2812711000024906160493820417855,3050387024349236258299932612416,10304702129925102784113584255571777,10304553583165017636569135665092418,10142234890053606314054211425572675,33832327020622881016240913838643012,20608176124192823071773857920718661,5274040587752291319977939710023494,20284846158609854566378692655388487,9087618921352024811390322480584520,421297580293118423086613281027778693705220125818756971645622982475,24015492190628864643006710911539020,25070296340730316931745904729921357,252582202588480234453816423091140695886,83086161774936595842370646887915394895,85080734143368688774363780433075672912,169496691514600756586147933799960254289,84416120006802767036113277992681084754,83085512698250258351621328679371315027,70456386216586847059251190246918002516,67131287827721168169719828957738571605,213351479175056795790732156204454549334,696981374102783355927101626057038639699799,152367255374054305724008349510814931680996633024344,1248182324174529051580930222212465619796093981994129241,309522350517454505678575450,15416443854578416448524869148645256,6277862065545325630602403089408349416498478155789266491321,305886274800611405442389947,5709453598047630196519314090189965456724236223,231611678321579883527995954446218357576796632041598151816250490985230860457923,85077488393296385530404268844738582469,696954784917923604346033700616312324003784,20527680415060857978788814895454153,46773628245176203731797003388377103027330963675110,1677068371670753600593998911891938563758061,309522350283243140362934254,372373503224470152516605935,421299992220591000158599330537318287548526198243461546622986393584,51428221706615112324047769840981236230692931463921473386616817,6277859094678006177915244812530383072987588890586929600499,2505892904176598281485359749109,2535607094701207700931704887287,2535607095586705494857716996088,127328409497614196389026079063415671949383591253206624852868657683442485239997202403596287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 78333401052928132241445436598238533319788539520057468035896447379573499731292129065781152095664429192761584249342305045144898505999824980688533092731679216289953354342624340927642489897378200912619973283290272777167052331038993202800990780445728943241201302993629332610540469234192140693423040452095498297623842075223616656289556038661992680043033006206835971383053230453685564822565211982696413060299714472677330634159264940314318172603585639603520291842322549748737310737467999189063588551880852417515798070366812212550837369753541657891372435707081116884378910301676789300741676965842107348748343400837716838806279420569074991285394074839136909416637379165883770656503439923721673248453461247189385092230551162241532133228723059740545579491086482576546975855138505216950320833498641385007319817606153813038686712328065690298702542129652592078469510743239030059624957356609448339967815492534878385591270710319125581188037594367169878421699122736668589285862363312768496536754844144276690302430818393896049085471470368545672717966169721599881091242494078935107669852529709041912680174461102697961978532766068938007068927181725363870996821405872722541042124617910372284907036430875368555951270529477098183553833325904375161126321255872506175967466537183023224814920646452299868789471823195616256442694865412859202261849714656559855651893348802747626409282709198009754477324711391576684079158838874295201018681799033678579062633183379629455996902269597176094162222800140287438028726990264116383486504090421061272944414260294935660750694607458255741406123261161852772282205741129772120786131186446920570444766352014033901570618507571037373067366792581072864384145631884121594418493940126457554579049295039640704063743685524775724042819958611149226220188146644178365041671401397667259534736886206179986978666607431653396838781681789182493625758860805936554051862474700493419695323992344126654143790597442126650031882469586102884211982553121876048798400016041985122259155694494854157642097408667319137147957363574459493520691018208723888539915921549921871910535756522756508151465997205542153471110542874990841475733013875295757924936713517055349030432477875932886751433180443576789084501814497050025442822436458162585942084532571244376965188263124678034969186867313167153331492822215650087259460310180085902453934525716948741057746500988323918289945532785436932987494214692337869698062822964290886990843070625301825539660023173323715006513461021625023765637913132921608511500400516533526707582638725065289236611442527840358417167056018991526343715148679697608746289230938898133660663286246503466281256521783038733988956076499307797061590187172643262647201820047098450150939074281205777534143646714700512534253770571941546142322863149319487750246847638163238153474766680032280789518166412999991243515356264037365281076920221589132298893533646230822348473955300949957676987934712030709696662222732602865581914487776893697117277962622568098635454559582852545253225773922617371195795246163369598236691112800217838728078368055352763919429014903905056555980409817180411946607681600785741636761404055037128104350332405731312742720989001322936585676971829790058130341074468183140294432549385927887428966279029322810093067055445047077636843311366246777157925449764602501613335648085252190485335720545405552249894807725734697924954896447453873031660700522)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51426627722661535975568431401072945924558093497703223964637189,504140810923327572298602731,696982703574187846202461666431055875578094,84415146312492507355898273542662559985,11330128960802594821532323974682899872839145715,307103760846097398615808245,37488324114002409986298,461847149182795861154797820,696982703574088819461061451322748981090557,272040189134397693611645182,51427633159473885881626231375381939591273791386688554512849151,24989077512599129068293976579414272,2535592584787124932802786138369,307104350925728376260303107,3451243450491802533666476570371986583330591550794123776329958430611716,421299992196062091307889911246651130672403016659034710434470861061,309521759915322405422930182,430393531643407235837729032,2476177510334213606610425714954,1065605694123323202886403400936096342299163153603369232,28272842528456580651322461667291905839805145130733909203223599507636656403,2535607095586795531661597350164,308311653576219420471171350,309522645611314299606604055,37783489987422799665434,2535609513438380704520614156571,285340734711847580704872732,28272788598688209720493251595639322770962779897029469274293467760856832287,3050356800170584100455439964448,3763488851832612035582506211618,309522645611292308568742179,309522350535486500937537829,3763492480381246611295070230822,24339485790008722218605243905120552,3451282951440391968691902590963809528494345045001865692247721818102057,295005647258153567937763626,631635859755516942799583328910709858900267,25962752096817538851017276697385260,309522645737434879845341485,32322569069099636365614,307103760557867022464096560,2476171464524974367268951890225,421286934304043302346079761840790895530463515459029184501768952115,3179184777706134175465432160564,307100807313368986607196469,37486918810581583501624,23319422911065019685178,163512407106055497606972960848680130875,2476107384224510300542926133564,308312981777786339131889981,291385954105731089848113472,309522645665377289028507969,309521760077484977357625666,2535609513438380717723344640323,2535592584787088904016773519684,421299188604413393665440757217050948701035028790539994600324372806,696982702843971547809843369277776825293131,85080734143406172115689785660422920526,421299991828224262539032455792358629517212770216813108573821114704,225993748123297664182642430146966755665,3496097430124663032834954893650,2535609513438434796092506741076,20771713132869729046109493878724954,3050356800613450073411470661980,3050424501049698372592063322462,2981114375553048459934852585823,301050276284162521898817888,273244834859060263306500449,3451292827280318876985719167949898634001665759259176999549811611834734,51428270716539039622907681914708064216532613764152099836172657,696967412583903376551116217819703637318002,279811905220486822755186775288039217524,696982703574088823093889658419789171923319,353934872533978300487975515874976114284920,309521760077504764539869562,309521760167611957567560060,309522645521213707139389824,309522350535468914121021826,309522350535444721643166102,6277820161370380078926683179443226537356473233750349945301,51428221703620862405618246384454482366494806185979465697696236,51427927281874807460789122342066454125134760433206665616398847]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 299110913399221502531114304140719059216808588379510217324322000283219335776674653943210726222848475743713038332466319220675692911483355462403264604984716894553876460741242043405102087210469405245755312656594933416651544181033445832004463298499412145240820490489541730283080491189195636145248296731014633969925046497372984519370066090784240553772070553926408967586696986961389096615614754032307948760638044413453366599549181185296413478216334274760468150247807762092140258849686421061242109728567632045906174185093951055616787274715590069693041473380105051950544908342464858844846020317081726655574010460100198154703253320433774054658040089559168936360257088896602785263872236559055974555108426837833949568787074060789924127359989894215389501767068878996630004231707891460702096796160246426259080858377660152951688678671800641156844531051294366008051028087741521164543757228502401702074546277316529271817259442298126287563330531402169938759602645234251677884897240188081465338551438429590750217688170466203963777784190656832525893580092094396889936586683383444222468521278648595715871094204067129130093880069103458091894991672717621295148718572039023913449428402707234217179367531221313434751296494802649898491946286671216133847216690277160260710018749659207377112208353180434691069252216191718459644864676872557782932815274344539385667136075554761257634200954745010693195372638685379237775959281191221907820215311327862830961413760380690290085605543960075403017097475653324903497514314407335920311023472514391643292745785224990058782566551137761460547406669992060990598703036378697421210783509541122882208525864422684056246282447879520634766850258835054566802821200369291035470260839121221171993848015491074850917544808466092884867378506946103204100898877806308289544859562211540683837763028268831087085037564446549448023752645735145277063882491305080271575883560088806224451425383130870054344544394195828723707720562377062299260576506557879002724405545585927873419218114539419842751817627533073516476542873729282516756842059347234379471005138580349540725556089496857058948998176840446262435713464344325115680420948956547409229749730330607192996277152952091495013772401788090778246943796410309745077278147652903886895419769261708335624524397591293504685787921424319381765853829203657674307346098057498946533930074438896390006696992842847986575231718447949689014937450129934922496852341366082778773319030252752174994561662958972300935924251028144375847353204529082436946148814166775803908449741427285104914372699593457494091557758718673049447338871297433000127630529958286931871032900102266891834633957385585553092074137486341410595654766878832466776705643371079519499098206396790739679934631831358340435779583968212089974579974885588599278820641821522486123901632714804509926544701654982660616722751596293055122602616722423156390391052288192806553855122693772935342324618910154302432677645373050196853982692036732987929868414419269130026413001691059806127192537818400498895175450323364877072636328424951418276954342997683002120888269435916836014905497289030205038385143352627189088540325519662658437186560934854678680904336471534839154591628549288)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [186099059372715416909027534940358187571,10973219025011673613057445697631738572217096757,309521759915375181712628288,9024387428850178427128082408408835087739501991895963277901,3783299521305122741461758974564,3050356800613450073412544404069,295010370147117773816502887,2535602256193555731454431828585,51428221703620860755357654514427892870943384830744472067152495,421300193161376398268166633613616555354901795400120102444480764529,51428221700625149246229380151329010068123062848930436640316018,421299991975361793393162265622710861872737210908198838930720594547,51428221700625149424678897882539875323732120979868595019225717,231604941448699708913823735092134491059363107837990385799192648290229599476343,377257187806023354879538143051907639826477545560594996362591218482954255932024,646734717654956636102030751126002258352264096913843222886366714489,671417286014774726734355288891614691964075738090349549587237083770,651671231326920254228495658700926485904282907702746591227053775483,673062790572095932776510258046919866431987870763980500699944458876,653316735884241460270650627856231660372195040376377542339761150589,370025925398291455406446320439403791281560304323581107929734265020094410332799,231604941448699708913823747066217405733228788163720281905355403206918089611904,25317301309496879703434660017282848587893115398766781956824046104399467560402065431171,28272087579186976185769502567483356669269566277014435839272508314824383108,231604941448699708913823747070602445917560082208858596969519793035326001453701,231604941448699708913946388620604825682874454106076468814329024080524884515462,1450496941313240705917406558026458482692168545569468496197076960895421090755306069033236961927,56377825827973983312521,24015492194255641885658020816919179,308303093241988962637879948,421300392434695875953996991891349902977483393263696733817409542797,308312980876996044913449614,28558900526089675608296524681812624,297423351251339651318586004,2416686261453242200233012402837,2466273990020326920764349258390,643803781651498107510304053912,31732093114755835894427,309522645683327902709422749,79750578110869318880694656720731403854027714889694525016709791,28272586346428846355795776064487314095296503969352667530858344174500453030,22433835009961551108777,31436620943808122165935,421287737797597336405443278133135538598998423011911594984235506356,421298986461989858570000748860252124067800352200719023422812625593,5500250407033034561407838749700136286938236073992869573320037681240768,3179184781838457049551477840577,295009779797257618750872258,37635645818847963880140,304671740017590956570483414,304671740017608549830662871,3525934928721131401684867750616,10385831793732464303987615941827289,30830530399284500387288126004828893,10304702135968403554446448228342498,696981371100481597020858298937996871637731,307089591692866605198645988,28558900523671824005078462306884325,696981372966463282975253967034955984935654,2822658041669001642295201635048,51426627722661535529504518128506100222387963248863279714310889,309521760167611957566511850,24015472387221949565587707439225579,1257898209219372878658545162988,297423794045285768494815986,3451269787403884314288561968552211229638687390968671389371743450602227,1393958760278249887178221021078019966638839,3050483742104280368357862972152,257528799204034895367740155,3763492480381156550302202993407,20122586818915908034979266218957568,297423793973223808626891521,37783526016212301486851,421299188653453252799937044367352578831884820688602827634091399941,2535592584787088897419703753479,2535609512109836822241314642698,309522645521220304209156875,170161630585714127508502509838741314317,18700085395352990055615243901991949470799784480507370219432782284328598423626192198414,309522350517430324744297232,309522645737428272843037457,33208012896797813873426,309522645052762382226627347,372356974671531139325008660,309522350517419321306487573,305891440447448977056439062,20771713132869729046107291097373463,372358007833314454061357848,51428123608937181843925873683722039619423736779720098162055961,6277856098234185031803564125220893716615161060472761785114,1257880076069948437562737531675,3451274722711984942788386433995593974585579085972074929168944758430492,6277865077702519474328522291112193521840017053273333603101,170161874024146974818928713785924262686,3169280050826692272139925953311,10142205125085246017967721440156448,10385851615280202633383372511419169,10304702149267915897954249730956066,45169180346471124927544716850513076447656780811143415754173090754352847651,28272909938199891874776608166654614656413918614767876980932374876692323108,10304583290099183026836451752188709,10142413171556249846133802480868134,10142165521884764038231549381876519,84416120105873029470470410794578516776,85080896432375420562882314982115384105,71786750255154611560057517348058438442,421286934304043295767805736253978693775227501652115104554234878763,84415389889574636852173257515528231724,51428123584991573820745986486939751502059210509210282747665198,10385435594884369820824174739757872,27585344862694772468870785960680242,3451282952444850834014919566005523807829122750000261747330758013262645,421299188604440332062415794732406912641535937309085851728921664313,37488107697127642143550,307089591692840209402731327,36749967916137330678592,301058835699517911549025089,309522645611318701143825219,290164629966060217620405061,1350391974319635105628897405015224504064838,51427755690265812482852731625101436560574813152509676904946504,309522350535431527503633225,309522350427358332196887371,6277865075508705966168270688819435870337032429914379164498,85080896313489654871773947971519683415,3451291182378142613098687497095063856804419995701408000019807073114971,1285060426521840917223159052494453521685345,6277811192866340850439482355485865530186060261383700650850,421299188530727881658902428247736489108452003336970165075001121636,307100955878227854523046758,259947093583189105867463527,166173459780896683451999504693614680936,309521760131525973862292330,30911660040108546434440618560199531,307098446130153936842038125,252573928226992393530623672071119346543,37488107697127641095024,166168672528053819742415013560416148345,2535609513438434789498658200442,270821816563995774673394557,275657519914494292149967745,421299188408250972741245983383276639982153148543715373020846398341,165507384894864844945265952432606911368,13381753904440361705908744330676737616475069321,307089591692866605199039370,2416730996874286876269943757707,1897307680347748015422044135966452987766610232637358848270464037028780875937094540,309522645683363088960822161,28272977318316888447527138002544757879901349010045081730738281351144709013,309522350517465499452087190,302266581756288502347176855,51426627722661535395612933321432299880102605601450959871417240,37634672962157171809178,308304126439840662987021211,2981114375552940355938724453276,2535573241531181121590555876253,2297888753102746234881818401694,307093872112330767941442465,252573441607618231214372233678394137506,51428270719527079631222284958497740639656425972251478125878182,421300393857013385806912017220588874831036340090319315733700320167,5709671416650001182430174320750046927195118504,4314012766935669807490302224873733889441492206614440752249362367552426,309522350535479910310222763,51428221700627707587745778173769482122800371037556944170556333,305885979634685230510119854,200059199197423565285722829818145577908,276876482852898320895089589,17039446328262478748656704012184616183400799159,23041778053987071111786897221491641,24340010715273661994849125444524987,2535609513290716609567498673084,36159041533654097796030,305893801810869588326652863,5709671410667825758235521492866316734339259329,421300393734291008185937058100472688810782772530748217159293246405,11374741344233143026665970424520516869722545096,84416119897888222538150001747999333323,2466271563903735654562407259085,421299188530832642096266301923066230506460775216921576351109913550,421300193136718772043960742018952281663939859164865242184270388176,766340218886812477887750995724259387238358425950657492,167502525319324692124102191981284432855,51428172493134332970135985105194913923454227755559251889527782,28272788578939744625572390604321772709530748075833523846870256348329581544,1350403942564537838235371818387785034734569,276877220794718876200475626,766340949548422716033374816886621763241592114023144428,23319422840687685442544,309522645467177119419145201,51428270698572435244210425174276646769239558277001363667721202,51428270560875961420078525502453061395411448921863359109700598,28272990806518950625987470753101164399531093886578823900804372142519917566,309522645521136743473454079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16042663063181368691902962214353335447604884726531553768685290335741065814528840547759254547803523017613484380801443186382364772285598025014208575655439342188592390930918464675174259253609175443206934967571193647544506363747979125495660589475256862532278255024415692050838075543411255669550158085427876453436979815724279614669029485726078125276875488703756113061610227294479159629479057499009431554166837883707578878444406112660213243138805692146578176669423212623809287114549598954096570909510435812474632323033489552197247727709711068863101343164752761978997500502527680852222765326064146340968537332343059266663211610148141209907440813916612291208903780335063180070195675996166112779151035301569824464816630596548046569996843288406682932946241468452101605374242745837494059637030251021471361451811581410298116822970963235701572292792811821662203261167626931561421941233136122947705076799926687011646675382583331504716424135592332359239521259061250859974759401080731699754673782339798642440043387947419822378059739438014021468080084119639003177685899114148160580503694040884158815210542338399666992457612403920375387857644136399769644120617304462323915920471099676878309694212717364161897907386063786152796501640063414675857048943448539920105889376189270386650617881034328882552023338661091056147474378635899737471280484250652449070017272464964338530938043292199381399166916525539530184751916447855096099961447282575258847028084814532730519603756088995018607498397800839181217342914034671233739989931981462704234112050893234473713913069246548130671273696346149002649379358158091467788561496393794210688773604505780741106654406003948404496048959712689486558748406667690553683306138920382154801312510039266085077232244207243684513487172568345764790891300409794989731446336509413723836696223007158449492270953788762614932060433420883154472729511286041966981995051230648918426049923896499045081373775312274423242827121116632697331791974505852434419769501862896751632846867224308255508548233036427251955081113593271117282811020210569270625777235007168360992249891132370236902664951161256484634217290614643823083454703740242723144179288295048211306731266115601210676708343655572372220000583139844380116837401065701781580941782474383202191379982544280642633337383986075860553039129705336479050726578972849100497262324817399716575977509799456880603206756872906722844683714636566761607971656427439210877651860527792755428425238948375605397443342621341383605955160006143835581755538405571203550775935930824480871117061657908853707616857292812432444883282371027306978998122196072632324969130831879469670527524100786580274355693760582443025153883928545648219878365394671743790436306048257832973078196075605681159121047979761424074341552536809202065507541703737350888702817779596650944017256893421699595991183188649097146316837772563824910799048124989221494459377346783442614021979782495562420753716250115450281306828018837282636963810640953435383384825399388281688060549197888644886847219000836514701203353960135315374121175819487091810333778302086240190689117880542064234696956308950750729299161896770372694168183650167671556916853950536367295025083015893971815468858680980501957002001330726530525588747027386019825482274675572615590869330845213416326316470197877478217931233429458703303125636418473653182258039971292783739686064654242454931925720441512502454695058909115654069488998165187389308437306579044333284857030110761659603700587460785549871987151578480448109137528481925272071373878996049303360438780485950415775386386614205049374046792520242895510784645104689619392442311885100921608330242314507869773376585711848876415966499789574993343376869837877330389346665606579527248733442995989524038694714571382372016738279315304606382450671163531274821998321410932056287061)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1017791214227927064858658581561290757905919002899258372,3525789855851890149130914536454,421300393734377810421932233752042101380087321284220060515097812154,256315592190391944733564094,11151712103540825691087999020226725076443995363,31140950614475461434596,10385435594884369820824174471322853,10973240797101630572086985925557503430237101314,51428270719528541311271024627934797074533551447616588660776228,309522645521136743473454374,2270515502262327715239166976312189195296041,270825063190952745406733610,696962762638974773158428107024908833266999,46773628212524385550025231023449312197206785269049,5709671412661099844443993055450156801723604282,696981373615856914604979621026630468967739,28272087579186976185784471267252916113171093696912697497936622845143457092,51428050040171389024349231168688289912956592044473358297767237,1350399957476322497967778236943422379171148,24340010751541436493220407257996622,231604941448699708913823699171347159499330789155434355683624688441205865979215,6277811198712971820628652885451462251734335228153808461136,279289906697023172663287126,309522645665370679878851927,37783526022810445782361,6277859095045923883090303713155433901812322894211302989147,309518217960358054099688797,34805427028982903952688093462109534,2505867516734332337680407633247,691536856232048340511687632346929394359654,631607277945756658586032111525663819472232,766335836433808616182557345210467535183934344572706157,287759176754980183470480750,25962752096817538851017276697517423,2466271567593102496904482954608,51428270755453712880090541160341642245010620596234293494062451,51426627722661535127862412868551893146954958718139984943193464,25317301309496879703434661624833959911650305213946893575140661917997046829337846947193,305892915628477941418532218,421300393930573165189888647879268614965243657005168657164175056254,51428270743459534317925152969569241781349919444784920484814208,308310915688428879440485761,3023906820201811356542425472702055752682200609035256962514879566392559443911810435,33832327020622881016240913838120324,34156647478486546852604745595624837,69124724113781719544478046789516402054,1290435816098342059618148597386228392041863,37634745028553745440136,459410260233473144847768980,2535602256193645814438872522133,93544490887618913125811342913056967607009904139757,3486193911581033170746695654895,51428221679674157765740969290258382417865185597999821850844657,24989077562166415892116873770606066,20608195903425058517593006536105462,2371653592963409634739020248370662155517519893781335879550825369192158756292435452,168822340840858079376121909539419102719]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 334463143372332846036165028915746250859843591746107654129061902485822417803119796826306612471526151561355434099557564898436924342134980525057095789069039318841808812038519522570189762097507614674166846804547169280756059220465776919223413966183105831164063953156144623815244980249432736467483583794010917105420693268719371357011247091104876758476755617371554125723054359136776298833856130533742804146150491235017801393399260305450336715462323126750853376080333264979006210206945103057518010308477948418560793801509238387833374808317150619010950438000462429893865445334190021213581057574972194200617313694968504195081651621807752708100149319068702633141494566091527905640863332369783997378513693797015707743083835189763608531038187368654248201625451851520318122436218818633201513843552151076380730006085815110391142113565323124025359400654109200563799434324049491549739402687808994538236949956179494400123817706003917997925682367210219847152126254485282679503243018866884640048068715105077453682362304184104687326223062550856151756286655646752794170082754574301942813894072002267775857196158341310939854439134393076117344798957606189445850812146900648563240176975359678192603107318629600652639595826827106025278258303434190979402310815586665167592048333899554549241477488904328897694407360921392969071647858312513337585299521614165111002127681069398940723846725707132133481768071236819108638300270464791838115390749454538930142959326550528423287658791086534613724645545256716838256009144395771139680650799918767142827037459538986618904508705333750757835552977943858686821828306218355848974589940710610862092950406474551173838458000477467683484636592145719862496859646868083527966673001734847828481738037418404507557205561813641118206321635437363972467543238105403054804575136999581550427463013442619287777398917122697267929318390994443665481432945281307529025780040721410957788779448199577921487001196245025901969740348833625866621257132624781311373106902473651292756708980574496331429877758222793288136974022804750320308706518555111180565378956113014670279314020555875896794408791108645535552496772836896698650762069177196623575490381014857772824550128573908846943038572914467929429622599849127639932142250424620722875747750409683832316033255732733620054894926783328474574496811010182102169717738985724487467675197914169470098696142187244844069286317794775784868055265531648298071167595330486806809907796940423189293687307880966819471709598807546504916375129464742633720387218845985100363771333041940096628573561658678232766958490290696737039458178905954379608907575462045979468525369165962979864640365330428798894449847885898816936576889464791294913928806270992308768752142089466567863345752938385903104962516886958555739419366945670749761259338263406525030628860892996110330458708715033190802981800827342388813566686486788138895044494137835544459917005967877310935546100843004847686698061091481723193604174383911266533344388299227704218600681512308330824861234419930955481921903157989803371087556574548824421908678573782770314663128925915312986230762046974428932787983156130508063794)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350517454505678577154,290177175950145438522711555,30107896884559181422084,290170534095339431124180485,33650104151658129169926,217631442927400348351372808,34535439787401395215881,275661653156333624854224394,232139881090491989481659915,78947109088739823742923675674560822552766613392803127793688079,82160985177257804294007599859243147757811019380368713464290832,79750578110869318880694656720731403854027714889694524211338769,45169180346471124927544716850513158115424841836374646964078889772960751122,5513815960262588492131923443666147027301853126360280243429332367482388,3090490882506943323173176271640972728014296313326023188088872815478450629931834901,1383072382910473000675332516434184458509849,35422018535405177445914,1350341464953819894849797266999148725083683,1361294976367178526699416910607175887789610,51426627722661535127905973663815758517483825885267957098913323,9735177992049477402428546962979907697024867540245913706028,34977837320018503048749,10973240797101630572086985925539460442811178543,6277664516926456924787892195868151018915400234147947388464,299844891104318197011881826,275668146175924032565714788,343791780180468587099988220047879346495145856977328371697078402789740790062969,421300191665523052812707437996934519026739733284334488871951572955,2466273990020272877568820813788,25962752094399687247816815367069661,28272141500726619175538257608189142831228093726841814772495022955541176286,46051902814934679507144517560931199032025412696584179408685226838155239392,645089213195718139293351996178380262687770584547708620785872445409,640152699523754521166887088630708211172822376950807881195826618338,659898754211608993672746718821396417232615207338410839556009926628,671417286112857435967831503099298195325666933784983309068941565925,651671231425002963461971872908609989265874103397380350708758257638,28272141500726619175538257608367570573546277643605593920458699601315241959,3451189148037917379826447461958931953886053470690256602619244492267496,671417286112857435967831503103951629413049197244620140085892784106,28272141500726619175538257608367635917067026384505308506782323975499194347,28272141500726619175538259435869141565855319324480614218706332535254589420,1450496941556081731760818708501466594107848146245913533085369040701530679546242551658294943725,2282725268429150796653717265912554679611359979985438367262221280157743886705139695,28272141500726619175538257607653870496631379820961500968246351791202115569,3090490882948668575928548457342142818223195523191009830580718481585075162645831667,3023906820201865278082068462446863724309462149877036834042579796989980428364324852,421299992220579041787942322464019078633524929137102802912961011703,34535439787402737393656,212688812456887237235283544189514457081,28272990806513325729831353323703271267637505468343267097401826058582269951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2461512747558266821880295401400460963583785410563594402791452058413610682151252623632356419328199765832712405520140606610669969294276078877823285058592175805229000746460654700448041639477875719345021197427880576498883884781146767470595810810126640628368602090675601684650276498249212655466774235716467123759621645928969942855228741232682144460194377504149551078339109781319756244269913259287855743053409262920745575243163916978008142430499400579540154775827529244504289034987597787919694330433175660895450251491735771759689445308866595198096509210204239282822229812268247978139188009534783470979798200441443657158640518642299337918909195310592082394377110445181337242972123480910098704740848620231791894509102351749470798562228489631441482948191950603397151987320906991630364322904321079089217893020181433589212174873009326855875156694500273797997804877611528359279368483657693326478335521162512569913884842244530898762011793113372023085396414323408245377041098746847678701148659285952454639944522402799636167677385103034616301234968707605467928434956451093771452778622417686099722950352908060165874747298771977692094470001155131175149842078298455360985995811096083508900072026965970164414805232275309170436266316119339767387767599156701361610739091025780485984113969107578512010041129456910177597241923621734275978433334321977342862724414567559859172647080001530834181284564567014855180648811487711401406318174777528386443666057362150818121163889927874778722388314223648745706742409796963380745498846086448858642602106877449820372380283777435688246791817483208201662647700086319583928770532316982467308732001066336459366062089636739959213832235440678138891572806121032200331524492573403552680780910413721886592943989916710350044173086508808119750840815546856365673275167342940578795213985256483888881429538959017329665489562587904703774748548242621584505949216384630296244351540144896685417554251747888540809083561448033874661423001456375527108683767583690818073009206123170160185478268051595082319122773366475623447850035755680777458344074485286391007778971460784296158237102200032927591828321873665594067457604281228323107708120080579774232833939728957348744514942701640910319725353297038496047231689252240895881374234929487469809711237810536347397930729816827745884003800158879498207728681961925495669336397506016834156228147848595914892329437944119462704788742052627827669388797022243693235126265528833403607572126783567843107925658612078399225666293921987861609468659499761134148888257856141982894500123870105203153295174555159431954159980034836217373295034731106633056360973668836712320761670036818783681806669278319664261094133611658198708035324334369052721187350865976765402581165542216107095925827383339674776469609571806842352438872193451307878912951768421373417376515832235445929108155950305281583247989487162585549210869780580981428469404064843501825239929303301513014032953472634506335028721005773955996021118057486614836758699107808607487724560380425677095835606273155713674800252718578818884328271205529585)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [92085665541178270365921982667565519034531421003781,30830530399284500837718460707807238,252573928623278292400632431446867746824,35340392586737810556514591713209208414729745832564245136641715309804167183,84416120086088958432314854972717309970,287758586387105632583098387,2416744296976998177245586825238,421298986461989858570000748858255360862431926974755872018055208983,421298986461989858570000645388485250724047038776979608485650931736,696970071039894946382862043457019874254882,75109576449606548619027552336482541634,1897311298961018587430989228318316980885271939508616612940787476860866832401309763,25962752060549764190501019967266884,25962603507745049944881226211926089,1257883702847407281449993216095,766325238405821408157602935978611717453728125400555666,1257898209957242648199701635227,25962752060549764136453425318502557,2535592584787124932802517704862,51428123573016759530854367867780362344596662538294281324372131,2535609512109944928430023745700,462827223790642569564197650863205724201127,20122567071118990886444800901521576,6277844106613206108458704951317548906498725260776373657770,1633524184859885214775862547005283696025773,3050356800613450082207563686064,309522350373323924439933105,534840407855197334468969060947037778853927281550258769941515641010,10385554461308428641178211251429574,51428246235517751517682152245393612058085270159282632070701256,295012731564574978445975753,9991561500733936640761636538510826897536590027,309522350427393520863944908,51428246040947307565824111368584843798244943415896487758831822,3367323858974046723131675648209,2535592586705766480248910160082,307104350925734969838969044,51428123599955157665536080059049375477029868913042511786582234,2436557382677474330521583984859,6277847119133500680068761953033017081021104282108930466030,17971584560768341654020445686933138863929543263909362925863469999721346950175812133106,24339891873029890508270741239013620,24339961177118580614623372737945845,309520579431856258723258615,680645824944624489128218905219593795150080,6277790239317188031322755824033602103547433254606152311041,6277790239317188031322755823894952819147470663817450397954,6277790239317188031322755824192058428575961929793240211715,6277790239317188031322755824073216184804565423402924286212,51428197126812390588487174776531271482059063125029575692558597,6277844121960177633251982402627135520226728916405919326470,34683500108955326226695,34683752310534458974472,34093276356190658502921,30256281531265033838858,34093528557769791250699,32322316867520503619852,21251820181392072679693,37487819466751489384718,51428123584991573820745986486939444492929467734902107764859151,6277823170238749223781549295430681715475241683536944472336,37783489987423336538385,276876482852898336198140178,301058836402119036642304275,51428123599942368366565237156648851967688531096873759090319636,421300193161418308289341742037684270482290685657567366178721931541,2971192714266678324347779588374,3486192698523052831414101713175,2971207224918288568648252924184,24421288964529243737228144368984345,1350403942564537838235371602210602991919386,77100497796108037216498384104569217307,85080734004695224972493117330371518748,10973240797101630611707111811769702385456685341,25560134921025095837299592756028140240240823656728401390794731829695750304581546713378,156867727846904408840717657774124081444,141255341914540495036396793136049088110649272039313261907508096966709620208229138139586856,301058836456188620181381417,39881383658228796870613430416479363370,421295371390864625187262002658794768216387056848438622801718321451,421295572356163953215874916486486675667552971172716658055374086445,421292961008282246395114495596885963975109031779152283152203817265,421295572356163953215874965491799810267938915453823452940977742139,51426627722661535395683713382979940063594380081343288793014614,3451243450491802533666475990552611421615638418016517876034406712254930,1897340247425053169235217282278741510599829916055010896281631802011974137755378175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 252943956325095580681686696613208351484405545733008460344542989005732855115100058247016162601248157573578181396393323228545380268621769067018781077021811507824147745578441752069560148992190788390012272014142175122669265287671919300536267013718755955227432067300235048612514400391127014059194375745088691878292432511154429954161333439992812210052238345444496874807591451917997515489509978310076338092190796786061400546863071009931448589913553319949540729206539231552187400163024400192984860787682941464087029505722457075894459263897033043082423317799872924230734043686014081259962346080021584208264918829881632666837121280924594422408414017637509699927231854406780716694111690227084589424542660181415782924972127383768567542180724399401982257299060576458917076011589334717874372980054294073965168384530601155569940894870670690509303725195947857026264169645888787365579398682959203397011972269313659244881366602874718218033425353442503655006577507048393001670997457267652435597034284459616442167221535234617433318360401877860154142777732635038652731196660390586655944560312276766051636230036393754218954042391233402009608906604696075992776198221710095807679402067204877012844270189763664717397179863457562631834462210416235174207935540497718990948775228090042938096393004073192799139634174435445333715160614943116291258445659218514908289176176712797764877843165906923040501644659088319889656851462522518453438953941298909339852420320153915476285381624927095101343293232394112197377861172018053499220388958694387554267978353765639634080216452936397592054199430448631289119196473853267130702375900732917657687852479320233492968357733808923061342570980538546709365977068954233417863815774813765689996845789717759945530097139362073006601231182308795075420287868470544738009280074574390738852363750212050035957316802718318136592890755348955520421436750814696200078188878464381525232232326014119632396367585037963403808312140950355216829714903463545470720738767794962577038575318208135489079818944992718994788020975324646098656638456926047088930272041383415552144114265374620916047055665467082343588715759342594844515123674462363576751422931567324929880806863581946361997091680438753967416696312499528653306944599741572136491170383275063689490029995713333271492926589706743059398185447068029206988567131624595640667132107836413184272311462256642150222874521758485038220954318366327119176913382394278359351793361986604130602303205967888603297032244875907244152058526782307841176715385966047917813075248818881030451493234925120402698639282922629940128524955387059723354414735850091615133046912572079314350537421225366850900056837385538823582273404653313283403494219396112972455175914194056938466481985496993736513609411878702188183551338784063017326597191949552586159303524730481919760094464887343273642522874335352480432707239432377800736181071799052876399193294155590783977023851355644202731159115548765092098572090837519193937544702856617860656516023337039071286847276685687055840212557790123435946943547437294675602024891176959241219276645740183706008381458330942664759002760248446477641424331312932166029955657640455753360576379144229239575234066358585290542)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1361294976529536858080047013021757680984580,231605383173952464286009427286778081676456023118692301117806306533435639636575,1238076662218841188254977270537,10142274488417794773575698454848329,51426725805370768604109306935763228469309005932212967502160714,309522350427382513131168587,377257187859944894522527887858051943879438169636928143700226261613829728019287,1548274668420137063901704101558282590396463134939020327440310383283942232440209738006362465116,696981371100481597020858298937996603204445,73927781817140661808843170131221896592254237865013519802442590,33832178438796863478068328027956063,35450820419682154334943833049707724535456528345731152711411100303804375917,46051902808352460312443618054165235630421431726984866460140737511560094581,157530394208515795597996632554759168887,1897354726405950517048674420834665775002104272748746055429886375744707904444212088,299846663649124513536058233,1524632498217169290331974388503337180472186,51427657640486404531007424477976003725943325045180763812569981,36454819997761696736128,37192960009647294948226,309520579377813059704202116,28272882960148656561872038066861577759951496630999259222423345936806618092,38483109228921878466175326465351787191726377081196544315624352751688437401208109503994037637486156050099017262079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42975934929132632742565085320533862231404259567458569177246519017802555745294151129789998394532726244170473212584306356434462748827104762982250018463909049867029420444596465356667659464305496011626709561758718560781853814523009347743492894309889119756325421021169018066575966027915485451184413568727159429642931865834031188754839698308145059964225978645973488938899095868842881783843510792700105693558595124676072111205703209651875129380155282845763279646529685211860825311963108217387829888851215805455463784781945213279891608525718371307194179775009745200463814801810806178504493132220848635210673589927333333730427194419821205776048295357446042132327416703116764319204028201383291901571543305565831181138513885398104257881208020501725438889805052491846572079307587765738833516621780282039074749345062487913552320136606199744326463979284211362343627376913501315100691509556792404768597772268687919821025034001191647018061287834519911751174050842076948134318634950253987244134610634761324451879729049651151369610688873673121989250145833044965622892851830979347727409193781221607292677660269335212909904996237458127940403662827546524311645914711261181591725071015292142423697487376277659860938511809215060665714149117570346694443489175698467845179353286915852540265839805913936247133604634693432409946956229952759069271583513026779886238811430613687953536965967884147245925906636034986738382694158877219661257715113411834235954869817717711952302883256101509501684146808192321400809465431878411744840710426324412861815578692325741572574437427377566706237594687939117140437879784816192594092806944564687931106654975758361214693888633267133469679355078694477466377180544276419217066590310785481708304988067970987276452127917082688461695098561486179642788544574226542892837338151773294779994146692655510120524429115597267228856223980139085309942123672967167306107876013829502782429276829308206141730708215681633281097798388366307300819799292145592980579791773563204747237365868037273486666381393400807648414076774288789160271024979224037578076319552473318011469281379493714082696241800859011937981381572152856553282545347573804775173284927129669303918358540740806743787769961533576226908608869809545332133786011768365448374493422891189847248131313693621105434758322213147948030318011132159194760095078611219146928100211135995685856714314853291715054168501335327694521047511815400491580666518577708182088638517768538415365413824758514127076260386752241795189180682111630364069033886061069156494962933662271410464488095428249805401364745507962641385246790767828649724085087543181502303914728352209346977571081999023163093713079239578019184811414619363996620029110522911175755096805171858975804744615988266323134505764363049065891214126324278800762978228433389122838296469179825436916899867601339704508654277265657887324931283503263168276368297546338187466695702657160551199408927513110264331694645383805794660953026098005336)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123617904954418592108239350093154232416742300452612121615,51428246235502771081276224074925946249713948995344039993582640,421299991999890700417128431834566352408726810436648504236258010168,231611678281133380102651147162232804921400116843183382929232570047975905993796,15542774161088664268234663959422574684242837221908986025521174700128158762905779709075,51428099097973377382684303933442428340136579933216328786027803,309521760077504773130822940,6277841114919399115386846944700299001587330774597557462301,51427755732175102862546447021028531180175583424525638887712030,5621570167838705994524477241308271048656674762254653421176368248169760,3451282950234845111591137367392408075588224155798046853144375341262113,421299992073462461557731977121553041154539720294340287898344924453,231612120114239083768902396567843431127935337275643621607347310030585548678440,309522350283216752083871017,20771713123198322489190257431291184,51426627722661535128036648076511356418395176741560596409623858,3451251684643919731022140562771609185298213867900212667298741459264825,421299188530856596839076008765911339037591104828371571784515757372,6277790234201397077332652601567015215338869261966041326909,766340221518300411314364308548027229183936701410485570,421299991901787040558885515386220293498807799104055157617723352392,84416120086082913803342902408424957289,15543100273229708497855277387884334691997845934711773930447128769133046667133626262947,309522645683363088961086884,28272909951365736212241750232254424965309573073650860937814726360043529638,309522645683385090199987624,51426725805370768604092973382637682344813941534364918226888105,696973397030581097323181638781392305169837,25962128094038380723412692691297710,20284846164660239679069400882587055,1897362868810382410797856727009333539594394918573167433356007006150881967055218105,3090537930552309494746476601364038222420250733190733844107181406386657675758937531,34461254790858623540797044658564551019067355370748732668916280022852829034349618743439075347000605912934035401048290173789695]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3124044185786882704011588822512200807546688690907606590634723347793072709670605956066521578160273728537314665473067008257719233233310635277760297443103233233083991279938731495439074774119957177558343139180879656140020159213634726712241024644377738150544101828543781985911850365826012596946404711758894880078399417028189239065577807742613969967118893313284866026370744876514707830154406523377086852725801370485195913224052702523169633433147823276292572123534880477295451744153185426032797873836810770965736108398437187110284248776032801640431610043844531592900371224620171641119396268880032793389865267080417252572291979206420230929000586029238536273298710548334081952483956474523083114101270353146730719868655759841369359483429176509941437996293183459914724616950044013833044107110420368604682456756650806618169940621062112408537073139781830887020511245406627260096972806454223592352336430043885255396994437646524977295455427824696257178341979735149466993507963764236607405861635429409961674134175507480010593325785099335613647513851594888046622833473670565268196450643357998606415752533799247541479418464556767862918426348052237590255437834780162237985245746012699306530691833291981546165050472783890697504388134213834990003634719434514927016767422312317443881503354823024213379684556970416288776313209390393036128239729385275127634912536624025350560622221170819117503810630456991049543162102099867991885065088555641676431616217864502057277731471683227468977879086821067033854717088646216597384907827059426404939253104579028851732193679853736719085234940008602031925711912630872216753865059042845563756297374009599811094442560172485992448382945034346761853090698398321337156535645203070571150261287646501312820998976388001586510760422791014008421048779367240411009571760242496897669113249571357643665044112850270146330820817726461183111525606765205125655926334787376024042152901790501381780797017264481848595989043283543344129248825817542664168383659353606210812733389715121866414165318968463339193536121487044216771742620108226521682976905449750434618500618142899802553726934247147957349587580810804697235784920730705164823424552159854533495636533321126482221290993466619031741591878767439643668685593579210623207982513317373738932200683808502205578774526147939727147310009453664966368304578985354437889484089437364274362875493487538430701237016176075000531811390291963140968981471926222640126920421504203644295737714605867690633967455487977655346053576645955749452124134744516781043890996635056059105388582717160182156098743774494572169960115738164965955828898726358580509213658843525357864928986877238487398768507302449055487011468366124681858019684862526690693953183954367687305177674588394588164302593028259132440232036346734903299290473790563065408323737936308074086830517360168658623353150238603056443493252485535400946584435626159511374541824951027536910618466389913312228571720321245362665399954128961537139695838046972918891801727373377275176)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5621570167035212440483840094459033440242449270349104569269543760733758,51428221532991640678579450578132943619652805021965173838849683,3451258267465642554905456814838041406269288228317901842001572630800020,2971186667128732985179490133653,421296175080628973944940238782409186270761413653362748521064605334,3451289533056690559076484785153741994926268590164861376384418978899607,3451282950235041280007872698344074206263500939450561718558993633158808,28272977265655520040072791793760935657603087021792145357156402794918061729,421299188261089490795652101335292834363617033170414645768650401443,3451241804987245212460433567936356245501010807963478149091036410685108,28272909956299839182863918162816314495587323871279544540387719633548781239,2773112635984218767575747274425,3451282950837741126319244093149912199371623613975960369776446713800378,421299188261089483122590093939285751552606373180691359753386763963,3451282950837765682166127561825248776427367388966448831421513810749116,6277862074314380077865594469498762294957969140834764760770,421287737797597336404729637935281771817200159057325657400133199621,8544983083300192024523078000223501225999662690259996085115708846967498810533714196048394853328682,3451291170123964848641698350838082893296361721981445155693564722587572,51426725805370768604092973380771700661279021017153886233733046,28272909954657347928665737272250879400140340646504238112191359935497283511,421299991999890697859500566505486245552278353183153219838376060856,421299992196062099711747355132060589613667540476848848877269198777,301055737150991461452949438,1238070616261937829774353147839,51428197001089999857380661181849568342016274056148221931825092,3451282952444384913467782936501538423113645437569690303816885313906675,380514105516564027830352581880304275242189108959295412022035357223085070817291367926453895909393310169216897144989695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 537321199248480242154593388626475656291417698288225116260550535957623039675357956158301702341864482569166574939457743435240228813452846671441587795858665880301112233343453377048039933670102215272751273198061480583015941424604688188093065879855465211535921156717211022220137436730945626445166617036332385252805776516775118512403895435268932381918830963439549759944085001158614953208225157254389656200276872978777105540198130640119838708809821312912456976585206496514490329389127742453290197196462056782774107712112058586243935585733248309153145842291938002789198442707020911591337950157975641942374516287303614437835447327796861215653701919488572903833517041529106078688030744586592419697958900316732066053177664032942503042385209631439066222107443614802336747108930672215200974884803305618256854127718037000353189507231819473076947087398977619101891345847638082927133847350440905080779244952920361100266899651185531039255319510518740727722586883054105861083244571864285204858205090213474568966187030075481129594454997415716151508918196330565184877002866282427137190476797298141712389517687877805282255156022432463225346618797021524956979066882642881087361815497608779272467375255199297715939448853656080779677642675464948469334288435114959137164710259743310641668851094017947238565645736400583017884171262133639727390277296963337267465505121679228960613734821207352349664858755868654901816969922210206108609437708651732976542437243112686044930155865560616341599175420620641695773526686680997124565569275743528705018348234414070103946067591068317531409345641922330496254802445335677457594926878937614116539749897171358131804047528192736855353707324400832080856565421898491820915419426201965709053883825603123493861174671243342934040930283061215202247098163344825119731637985460112165834191851484780535421695640088194360724293411622589841020710770275490054460661496677640559772390293177039975836260255475488855568865782866763178176459204270080191832848802037033391014281062012640915418243511327180788254362297789669225579239200301668378399493984694556306902447068162564596134237526216249587998815154685784768117705707205373277784859002094518962755858261510791733208940634885825503132751691861755340582402205748087096414444568946173594397736353538952648978437593043785399270730542642828240117387818695396274965914843927326619832392577986516324362595310979236591770059164472527499228336008327187783752716307658176162768600402789736980360306694058873238173777765882105538147581928126477859449098226078294576361193113676605836273732226508833476514291272799746974614238619230497107431054706943492819378238087814529431780594261433888933395601637755333557510033816277319799339162912120444847180950610779905416513839043382123733962830110525696768459414466556616539959177910605050398219502997614611412597470388679111372657692696317383127303280224246448836)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451282952444581078890266787971517200119360604682263125724192440231959,304684727138066730312476697,25962128096456232452716142611310618,231611678348552993829870688748916218355454146751126477568814217113111249201183,353934872533978300488123161896154944907309,9168649468946111891971136759834670,3451289534462810363714435407848247429521380535625725660043645834668083,1372178029283503742182183670969576860198969,421297581494720652073472202443081781754904015799564483428470401083,6277733361326681982576493379768642203167170355257802663998,309522645683349901532932159,3451282953449015436259808815883448553223143523016019721182501273512012,421299188261113437499979768179607601739601089467691708223367063630,28272990841075550347263360724935131306946736816240708914904246492158928976,421295371660634732424476580506655761930411308248805281860978387028,421291956108046225487545181995371726830889881356620663382573230166,3451266496595489828785727590229427445081176516934956992140653563390039,189001529921117895622371441547634348460865567996182374858614082282491993235444628370040926,3050424504739119251528302045280,9991561500733936640761636538510826897536755876,1043057917359213262318619583738592087816908679785330540527922431541600619494840025672980408600,1897311298961018587430989252853214700375024393075892761207204059925579904811051304,696981371668389068341547059902327607142741,6277820162831926339562611332929085534413169463577260501436,23042055352555132662802367977925053,231611678321588111854251618522327007600629681118551222839956497881492592961984,28272734691963934172184803893949570907456169334409502559097454613274470849,170161792201123101706816368552711039432,28272653759460354233561796688351586004861906816603848527795413053845973449,231611125993140993674645764574822504289193784744430638115651050700430885431755,20771574454575241987790491187980748,3451282952444581016025600512194713238755903346445879438758440590027215,3451282952444581004052613545321091453328153147828905822656857562327509,686226827128748290347226225747632803613873407510562907819078494700,28272141500726619175538260532218436881121240185527202115439422656935274990,421287737797597336404595681014931751506342226821978543788204272113,421299187329245390943785191603519581330589871131245890948125600242,35453413783072374904360785278345289582027768287229339746367874545167252927871599953125373842473833754678339212544910763665919]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 29018159502744929786356694837397257086488155552968099502864891599507065562766021582729342293619017917321261176632212677303850836454934901907540281550311551022652210911197685183454614960977573677873037699351996361453400497798181195093229635534130015353292156503407981522971844295769411312685624520423774964759461291662999641528739082467887968934132235938314825842580242192856338183020541595227756441589865506915681832518849693956137291514188252572178140450560013275252123287612895251377705489589940518965705735944366559328834872878923034144334993587262078291202820346748450877923446922627152018596610672890538035590546646369739435890282414976017346234915035716009330920468881158369693755340349555427472261436589299892820485012675867656466675500748951393008841633000150467486930002046748935340186782246077711214023260614672446594188236722737327633505614626422247934628623738446552998296633807802130392533064751554490594536922663635361908956575294640426733769910177386556884576611872296951316893551150011297365382014306433588907918484443325445676515330065833880049472169694006959847263898903150076072610705193902746290312311971118405160920857525118451759483764731411692715006192147794414032712703950289074254156171325348010652300947105912213124580853695193917960016975768045696628827074808521091351515311759639951455518284225041790255827015589615502829213665663901818302466151318071520375666299478782323129817656325608058352172989627894090361990709935742016883085653925268510553472088909136371894617463711367824604783529049284133636277198651183789170520989120176515878899912739757426503207521942231136123988778896819269844016969479613325618199119520672515215024049247187016343497142924866869423819054015827525651837910406314290327221912536267642797893945993848425472305633010995437167552532865962893551020843710893569715632311277069607792127983540439343296868896422556804715648866248594018604982883925082380852298192712244714752249939295200915291632540803899090434251712812636179489518704773776560814902906001314989845344508914565079096360957716806631784865817845092584870126056638481260801368777555590054249658055929131809540445606149847630312418089300730260729164031085382764372137477257665573778754693635871036143474613903486638598195433497436293218065261283721379441602826368530575315592679015796387412524455957703755793401905612674275847688286807391294983225815077363412012536509396544498403167107448455519897237108281334758232646053768234114661782788043680055846106894877713852799439233289417915760159450544220123884770339118178762110512916648670484412490801192398359949232697145756116001967437801320955366979446348580829913595970660332076436521732227255790493813551189875441966250250999255923859473047467890644297824435142250494536024345082811996580437748368803103775542308891554820772407188817289241269521503900235226971420828895620798016583311387574027844802962679659975115036639960383817043115143739013246628846018358367199231028927416357)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33751197367694818747144025395964504,3451291178359620408178256855204378446233142332794173146815245996436146,10280480690171632867822061829869763497360422457325877034229999855570282867985888225002647613909695,85080734054212825215598622237376424740,3451189148037917379826447818874320910936193086703848714906600685218599,46051902814934679507144517560931188139664735255407522944759268221874121521,3451291170123964848641698216881163208296241651868871793200417240689460,28272977265655520040072791792690489002362811929036956077454246460615600950,421299188530832643557812562523767732218369963908294659911130721105,421299992196062104827003085790220803326564454983839417673033100116,28272909946426008369914552414748728417865956282613416418506538849640819549,231612340956637269411817355593484781179602804460819936995422937934728207969127,2535602258555027240652827569001,28272909946427615430495596950330790960597432573014273243400964987738303390,3451282952444581016025600512194696621458527800396850723120876786461684,3451282953047575200256771736703032950540824180584095261712460492483577,3791480618622739912361560229512117610961742842,49418985118093222471015016577346967047215077740084011876428799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18213595230716251344272140150678816360440596899134401286858689120708656738695070413027337502332297217048459760552405475142178525812364517258488834531164258454372991811588244091271742371806911606034372120883342842935215419767573330114107705819523439954904109513995196379852637119525294688981174601008686980961605702215643528831149732723202736606860916299413902422172521441490369840369322505624950033126004481689360068269439230584065641845185806580566210387597951820548296651013321648418186223774661606341277649949550315800046339269085356398671726406883452950789218481358545740333692407807381084503898332088406491042213286619499321116554169979248950682345266250401770763087351125349602148662120780694912543818038739084983823736271908153425416241573958516774779310603435600383722946196430034060016839390473332699154084108575594291247816444604838689447033159560994262888123802115190341147440624974525692739826452164351176325025756883253874324288902976041124600155561067544764047540772303721358881573189814751647210227829645452210266241175453235462007445804561882180730908369202629061214803048398342076768998672035924221290639765523581759594629239527499769803911430776338468766428894758445234728181754053806896649946744448009599610930984065344640660175461497066172784718126704399261763960386142479083245480136423385822409724154001602139788297883395177803711962208737906102572388723338083890855170652351536427152754995845966159852506433659735382016607949108328065990567589331397442939456972300495866276122083882370908485608560783215537308433279255358067982581425691868732958335264019106943219188636551880722966638860876123179265287066822074832096988046045469499744001236063976203864086995585125076260083008825464400118866493540604237666975181267800303147759081817365192630377269390342018569530707487107127038061302763885936161968321297066832227580242047773156788267187064914783278356706672557843418176180544566802408666328722962127255975112981750035517059617483130214536032003854248721577291721211208709915826541324499379366673506030020728479577674842406762797796548102310205363909403036074030263589217758515606136729522087591404855569298594049699817736724805066783423072271035331232460225677994812234486890278962081743009144983836615493828754406542093675862564506343897260427312631491206309496843184346994500936824077815689768977066427499383261160984312146371082441335879184121412550218484384850272325932402066639576896116952886548299383777145596612446065789747337389717312923091202750555952141325341863737344026350604909760616580604017085126700601494902975265371551075134901000580368271664372448328357497638096474192543452408195915526231352227933636942954805893470908345515531099634134411708473643254976578912713685768500447264293672521960178557592003562575004760971378101507986681642708111654246355251183570300811217337434184072059998842622575713587181)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [25962128094038380723412692422667487,51428123599955156684303291323701986960019207765641203102428665,3763492480381408793662777601531,421299992073462457173227065128844286543485222145491228930547297791]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 19248863954151974104602561378793628939948368487999848248021719317171634239780327150224070030166352976180766256572116796516974861095122266836996653965074030020061434575801715595750389997151853896741418255714308880463354420509199608294811403409047214763369658825959483089527875021880394291822042063204681832659691640303730664846422749645809032199610970640658169395497987256831139424648306347031272892696038886047762979229661188482039026793942991454477403484465814974296156195602540054370652778442854853114952986755559519451469453406758722209186131718460040784966858719052163526122893232026279456745303064154939581269230255462141547650106279766450165802995883364277972317593768588831275524973021329499847930295599670738604957847173707588011169819418418946126724411569570276193825823806398093205974227981779616525459977669179757343712113564223662130792893846901712729307173867904315777973867956167998223283620728557295058848952993447291642603425672254876440473639694426190758279315660786177946199159904639409139671868751754598216371222100020798641204784712158659801733932068910487452280982441674433427332212079054937137508987438726057340569615436098421060153801184017303932533077361774619315162480777013441725698109501675192882917755576626046874855344933705874000537032119564014931826014779192394148266728499774920028485784184727335416827401778427409217342774341191066250265243119162845308215645109922443635127617288720929709353580698347844602410166774095589900741444447532751559216661514586125973718777612293974119769753886752006998809394124300126689860738391136523908157132133712420022455471147447017629453813471970656040865656026470692371448441294869141785580939511721835132473982763033646058968526112787157301042484073989026199613865841231088442257557259085137926351996855500977267531813722157816536956285390623853201151857307605254039387489292313545050400928403021326230640104324580430716055785244014496627670598945026921257204460644422528353139381141994215746606364049899241135445336264234689418966845400875028343865641910449333524519831455849430639559959471041146575832971202574486234541877801448677290270685364390287122398057006171731849918323068648541854107741991371651703300142882896772470774113574407408891761801932647424118101770670607211720187952084092426906144800094349627109772246081724609831679371570973409335575812088483620257723996823147396252787707461912714293889563231341606149341336272460757573746024424808600240649323114846192629051036410890344883451666966569437461438116563538382369270587397389262021174095071809520714090118550247413000708299262043105496853606469238381350109114530048397648410101950934600435860190506818541140719028952571572652231664613407967759093000397349790365240575990678534437890761412277865376938306247412338677448286657470733543281717401082891839936829796443872753202990640423002718804)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51426725805370768604076637168297855853126966658111980648017408,51426725805370768604076637167972792591342963864929818211266049,10304702149267915789861260262616579,10385851615280202795499763614625286,3451287890564381854284153096366273728120345371044460304711422109986443,421299790813741392590857375862869047329686706042550892132553371277,231612009672792869575337486162323154117312358226615183227001586373822736412309,28272909954654535713513528281810244659412655515914678735353181380168036076,51426725805370768604087528862576447092204147134859707065216797,231611678132848730290393654096630086371988319878537348184252159042204149395231,51427878379718357367945384616155136756311929706765177588723489,421299188334685186948391803410604182287444207587984592209609404194,421300393685355912046343312419633639645050198553374417132949778211,421299991901804989991065983461643449485589674126826319524865683236,421299991901787031058946461326584562606365256441080787425777594150,51428123552052613465324875784165893470572129307901015706480423,37487819466748268162856,307103758846479370974965546,766340949548422716033374272184541996936968754185547563,6277865077334869383539034643518574224286536079244641873708,421300394028506206058566247452626310052441899635710580205380611885,3451282953449015373402084851300820326722556557348687198221013022060334,421300192695458836612847121349940162886995020016024376905118428977,37486108090093774352178,51428270572848948387022930673228290996727184688009947116384053,51428221643739850295226567424300217239971671404226234849079094,51428270572848948387022926020930305749521629524685236135178040,421299991901754106350060670745643269994453824017213978577449430841,3451289531248640030059355588407409533623513402326760146970107152609082,421299992195972298108838555726210531181551366638642102587764944699,421299992073378641150273954435895731302601437844391483512772800317,231612120114222625308340608234492320568010041002582219791415856618053072498502,1350403942564537833399225727999505953959781,305894244352561382026784707,6277865060162225144900258793872598225168324817396341583813,2379064286674597871246128325448765043123561517140324463454323419226193712122867684,1897365581913885126673025037975665825009013702342713477344431658959099765078274022,114021158382371836462939957395183111941419432382059894998745526809473918644531093427678861914094350335]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 42829393481896206558558715839190101225083835518094070675109105894521752063193240949729575091612341430107871263325683669005879291618043357969848820204073210136196510895334572580374364152927446590566938060979843755131529609772006656431322679603894403619309561404707847378158595210882507085511128784267698349369163390861617097041419485065110932348133481677139924604855017079618855613377002740269854766118579405482685625610161448370048866696298459702132419761313706083676607329576045754043930264834483959067505544639934114971659604613499661600382134110501383011564097035942432133689759081145394625082869099931436941675593169459954545167865261464167869901312834623088193613785558965586737921326185928093991341298056546731638434200709961324994923849124556715078815607208126871352105703426894491937828378124743824220603167987722361801827306801130577935525502995210691473631232356178322177613842899341433653908972341113402758487695218888753104312831718079878472893680828469600146369156573811591496608567973184384688995736842227498753053667174586590365691376678752080597960982115981749424339854517348184633608305223350133307526883869842527436994236890051681315045680583269545635629763760644583190791807153705025149672347164539525447803887494228667751028021225700020947922684417106931397195732092600769409140717368776402746375263183183627075663804340135755489242837943341027725887596594465224813451834169247141495822501020273526184244847464710043783787292554389642958479209146167828866577186382245950238362612550443158717277677653862436143868039440491879768107092729438827257146760328075770979559662509340577611538815472287955954980508902153696406352255611113523270106290757149350196130856871802503083058564452923886007132767439387785982650809729756014268961511886608297997778216541126531185425151740405929989993888673209222867226310285609443403020967881391138553015672412408057142484207568822240387354602482623065159408354576547073109544769679713827454761785541232530451832839521504797462752642206221661910548393278443075296745902333110138874175754666946355203496170311700982544970539175703854695480556465297254138875958203185748843642458330527542749824569515372608637563668429650732843686048049484428722191308003389639818729538006700649314477512867315138067520406675309051158358645356927523503610869017941081627841824648289270392650640938797742099904163960336630073637311194512720600828395917990844093632066851696062219709383386122592304292668516385697085415809416498212845276039351321416952975734829985158836989557229907206998408057245140348307304849781970215045000493771928126371823918929776547602701384509936977563326445706252319731135554575035061559547727437241499421516910186581099025055802273058437524731056821075572603110808338813554094717879403747658480112144711263630679308446984015135106313348154627519161772167152937407968791068603589127884328505564311772798531839215568828828195002439077952924933849723737130587018244838934039906289113985775179864774071809549684206592493016950995534464548212286)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897352007559116334161314915138130796484090016340401389195809113730174284878229519,301050128710196735666794517,36750094003724708786198,231611678119307872886413895659430043529363558456160615671726176127153674825751,51428197013062986824357718174133023553280166752729435470737434,2079954714274128687559286910703878406123553,421298986461989858570000716193144899657707859716756709971990425634,421299992196071072235495927469034409017285663910242529132749434975,28272141500726619175538260532218436881121240185527202115439422656666841232,51428221595849364643167540600601872641524509416140637280841919,6277862067006871891211082069040039968972164208703688323264,6277865080988801888274391897098146574841701066350403694840,51428270728494488302475372538622284112118687387323021619278176,6277865082450303525605294815301831407557984086006336237946,766340949726834124133332342544810761394406720116011407,421287737797597336405398660285255515800319547811073793307215573393,28272653807186615750982030572245771540686026072166750954473889255595618706,309522350517454505678582163,6277676489913423901864821276350428480571899578206330466715,421298986461989858570000645388487846991330640401050222319245242805,6277844106613206108458704951268003499633458913309390451127,421298986461989858570000645388487846991330640401050222319782244800,114018988987949385415763465511081355180818317036225576271825640087381764921710516491887480736209351115,712361818889181832807229425846548919053722924892518059959846573912762383547482541715272870834437520155072320049812154967770244844008574219689286748130652671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1420986059890021045758239036563525772675879605865730448189370202834671603462299494749925419102149665492391326020881861999004374409907977618513993629649670171493864518870150332610406711405880718084069280352269459896753808162389704259818738484577440321942887618178491601695271791189569179550054358016287030910556756812239100553947866380245994824411257186902915257294074987655689358089727980109748175663352480308280900179705741580841290635585276407281845007033561130968178025526733215834261643770407333307704510181784192813553518363237567827782523497972422144020503494376640805068981298407403848425922827726257011713576472351974451265132914630665781275443811478708089245060237609983812589515205508425504542931757292898962221281477249478272636786383742120189518988239690812066645235266369289738534126547931241049070338811366251661914246668718302599082913217732620442121194093442137921771687421538837885195765493650954981535475551718083709535145710691501252805273842758810677858544675368158126901356373456115649565450830763833778056656102391703490377921193555216061521889210018438329724124232187223500758814505404661948003590298393017431786588950508233959760657306708399252795685985193025298021528060215530408551015760390633863249901811371474176573794474151615986676812124369609701308365511190237402645913100019699242858683578200885194787462773307774432466703598130942795072501507700364935978004453189306361009689817130909428188052266588079091418076788131166545317390102496029572736618944234814864187071053614260228387780667326170782724119053566502494446910256236786172325773040006560182488593841152766806608945158595167404616243710737484205987499814179201830950367557670020708817270960260823174183439066157346879864033183135796896893615233093707694182596903898180468311440419589780699346326015194860813297829235581593655787823667431974080647122732797373704223607698957052678964385710037330781077482023904001916727315562790372201509561345389053299299561993921652123061414559335834576442450873235832272334745759700614359093620922464751623439945504938169052449102880466753214605364871274258018423136307120521502902191831933445884832427056566154970175192977315537741980776716160024225521477961910764971910325041622089304192873124027906122847087306566453310238915421051712301965217378105702975217686255353144722336512050113022832445596786395388866120573313678995186261454162550781739778205982222065656471727280706118206572822156883541504040759559299177029621856700712519978576550909801844841047728790826914089881748660042037961323678754188225368771379266971716560773255137753014522964016943144599714261117783806699470778736757466852082129204134552688241393197961640750035792964990138122001250296774767611076533480430153696348244552420985536253251811706030655398636553333826386587377070378647940773984784272503638645908672223830452553021182270018073975512258331475394875576830719806272145065971459608137213528074325751841278034876802475663284528108590873494809604763562482719032260572108476383405)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766338392098968795053225486096353507899122322234061539,766340218976015458681873240702394403252896892149740377,51426725805370768604076620552623310797336085809011545502299070,51426725805370768604076637833155242717650007708545512522036173,51426725805370768604076637167973109518501311421358244262491116,231612230569055002401990205102314968684918946655705150683437652336706744923135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 685702504324138931046147516061626220007552165857705719548182266963175149825206743847083734345013526786721409963304226360676312142704346292266199928141958573809952207250874692737545492973382058848194452429451723920409794998159457492357580472565673048307755017700801881202656876866807782820659542971151371199082570215580312687016407366009743809824453639753077252617053411706108383034401172858132819180821289765624968427786906868829422508513617615719553221670067507533048892609904279319367222443360100323140991614575752861582933219263551863677265504361894992821216765399320457482075869328115979932957995676163862270954386831607436022774210716490959139654759238866655253256263199999568833247120652142505041580963109550609434211990360885351711380885338088722749802437100412298915251965519215534444258408858482652199054473712227928987405817917231206483045054057195786755352217988434657153583210133364411182744282065769862174992229734827327155463428329913327905952245884236859274188376973989003352706120276343811678313679933800354488465501218710393070269103591402553613754984754144812544899843858495828376600038698449144090590963970385169952679346745747138975996400698440761117046388764701174417152100716371951301439335859210932205201040074456751296794577528860862089069914354544217772151339104354945863888176269972705516788472679968910206691982453717620952676482019407359164022841311067416636371161250473585787927829518008844870797766529531386806397345522052645932414939388894391598755078925973744620563817790784107924854200259312782142106788526555574589951117369063588727574261272194568471811037341995557891348288350023505467285610639461171347363177687063133796372724940367317148256416077967451900376242927147589224673419310726377871622064728898762953520198757772124629261481251811590176252740768919076699433061990537967284630758562647678785862058935458969921277333751624230147682658863918833414459613903521654737526417219749262776636723623576628208154085084110282122140215467222760510235719600967808980169849405927426661198363633558303411430808193606236846305361691782272928642244753990625127425715071313373653000240055575496022069251367017292929802574073051739697404431469097680728694592570613668032218901680492366299810169574620531630711045656219292393270671758871894281230745722397317314828491412074163499209863549128944746073668058040066631574277975173635248440440883325317769806817159097424835635148308902304550177522774605958559792521564477040830286373496815480859473979934569601716214194700083999999569386192660784179767149490540471685048663763598891222401325491955170941294656606161342948241290620038634193048237361588813260845015127993133974390348353170925850520415671235308422386874320609487796723056850365947864222814283917409433803768238614924751263286559201900454278369170326089)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93544669299027679888379890864348655792073007346767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 80 s18 13312 (Replay.Compact.unpack 80 13312 417073412300312748146208692156141707573969097381082509820666213963559806629666942587005113006212075779009092490524616624188623993816165136724585259061129713065425648124148216707559329520220661251662567542371524095768117294589790470158227059120088575522551869596059199170927671578901054512328911500174372360594343730915570900331087846377784513529371818275097929253870715613161107388237440410337858373241383842897447176095432900642212184378724)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901916756783874666873493059216792518393856 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13391
  rw [show get s19 13391 = 115792089237316195430448824996185360901916756783874666873493059216792518393856 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901916756783874666873493059216792518393856 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901916756783874666873493059216792518393856 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901916756783874666873493059216792518393856 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901916756783874666873493059216792518393856 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
