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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 44532435656717)) (.fork (leaf 44532435656713) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 46731190542357) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (.fork (leaf 87421443301523) (leaf 100615582834835)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 48930482233353)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507029) (leaf 101715631349909)) (.fork (leaf 119309428007061) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 102815008776339) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 122606352326811)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357437477) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827831877675) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261)))) (.fork (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 130303739125925) (leaf 97318390243469)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577741) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61027123585067) (leaf 91277957943850287122137102)))) (.fork (.fork (.fork (leaf 97318524510375) (leaf 105015240155307)) (.fork (leaf 131403519221931) (leaf 131403519221927))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 35737416622121) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526737) (leaf 97318524493969)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))) (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (.fork (leaf 1499191) (leaf 105015777091751)) (.fork (leaf 105015777091735) (leaf 135802505339063))) (.fork (.fork (leaf 101717107859607) (leaf 135802102669463)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 105015911211163) (leaf 102816351084699)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 35738222026797) (leaf 33539064438813)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 69823350956091)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510330785941) (leaf 121510599237829))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 122610110881991) (leaf 119311441649815))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136)))))) (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 52233044189259) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 138003542139083)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 68725987057749)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 1843297)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 130307766132933) (leaf 134706081079461)) (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928)))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68727732019293))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3211535) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3391773))) (.fork (.fork (leaf 3490077) (leaf 3227943)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3457327)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3309935) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119)))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303)))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16912449543) (leaf 16912539772)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 125353990062096) (leaf 131951059927056)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 10603847710))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 12080242740)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236))) (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 14227767375)))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 16913129596)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151742536912909,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,332092513292313,340888606314522,464033908625436,340889143185437,464034445496350,393666775060511,464035519238176,94567933251617,94568470122530,367281180872739,376077273894948,499222576205861,376077810765862,499223113076775,499224186818600,27651248169,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,178140481753144,195734815412281,230921334984762,195732665831483,230917037920316,459649822396477,477242008440894,442056560644160,512428528144449,512430675628098,512426378563651,28725121092,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,178141555494993,204530908565586,178141553659987,204529834561620,169343313154133,239718501879894,459650896138327,486040249208920,486039175204953,521223547293786,521227842523227,486039173369948,521223545458781,21745864799,25503961185,29798928483,21206896741,56109797479,59867893865,64162861163,55570829421,208931102888046,490440443531375,477245765030000,490439906529393,472846644777074,490439904563315,543216462696564,208932176760949,490441517404278,486042933760119,552014168559736,486042931925113,490440980271226,490440978436219,481642737930364,34536448719079703908477,244119770468478,230925091967103,244119231500416,512434434576513,525629111111810,543221297156227,512434432610436,525628574109829,543222907768966,525628572143751,543220758188168,244120844341385,525630184984714,521231601340555,521231599505548,525629647851661,525629646016654,516831405510799,552017925083280,31947657361,33021399186,31410196627,31409672340,31408623765,33021464726,31947067543,31946543256,33020809369,33020285082,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67384742053,67384217766,67383169191,60941766824,60940718249,56645750954,302267762492004626020765867,274910391472300,266113224183981,266113223659694,274909317206191,274909316681904,556419732115633,547622564827314,547622564303027,547622563254452,556418657849525,556418657325238,556418656276663,538822176313528,538822175264953,538817880297658,279308438048955,266113761120444,266113760596157,279307900653758,279307900129471,560817778692288,547623101239490,547623100190915,560817241297092,560817240772805,560817239724230,543220758712519,543216463745224,279309511921865,274910928015562,274910927491275,279308974526668,279308972953805,560818852565198,556420268658895,556420268134608,556420267086033,560818315170002,560818314645715,560818313597140,552017925607637,552013630640342,4107749085576597720,30507002302834934255472677865918681,379611858025047785011482843,25962752060549764190503218990452957,3723878398533908715133967536351,35421856170492501987553,33946116849130403926244,35421892403824187412711,295012731564574974149791977,218841106616742743149580524,309522645737434884140306669,295005647204103767823323376,25962752021863695240977312612389110,23909610725211147211001,2416152827,4026765565,6174249214,10469216511,36780085505,38390698243,40538181893,44833149191,3490025737,4026896651,7248122125,11543089423,37853958417,38390829331,41612054805,45907022103,402469848453400,411265941475609,398071264547098,398071264022811,411266478346524,402469311058205,402469310533918,411265404080415,411265403556128,391704363136410020340699425,391706724319651455163306274,31289353326164871090467,33650536567599693697316,394124871286943072905269541,33945864629959086248230,191337842970919,472847183614248,481643276636457,468448598135082,481643813507371,472846644646188,481642737668397,508035851194670,516831944216879,503637265715504,508035312226610,516831405248819,25962752060549764190503219527389493,2525699939344351588937154498870,110874169656,2476177510334501902959153615161,37635807919851809476925,93181881081063554290827707446968378520659747344704,305892768649057683332469058,257527913381994995692802372,2079965361398734984301899256134,276870726549865660946780488,110876397898,114094936395,461828554846805744978694477,473913975381508598435877198,2476177510334555939557612818767,22068380863841420033864592079065425,2060145022143449308805405741394,2476152119350389026210031046996,116243075413,291385511383846930658562391,20771653705709708026163038458679642,461828554846805749273661788,295010370147117758516138334,278084965896596592349352288,19797493857452180194914308276293986,33650536567599694778723,31288614639056880046437,3268312835528038054057002471783,291386101679666085457367401,102823137643,2416750342639168027681126224237,102286266734,113023684975,297423793991242605182685553,308311653576219430940381555,28042366043830084112757,229723062631056051436032374,102284431737,3773395991840173693419877044602,696981374102783336584288512231770890441083,15416443854579744614076152982016380,110337495421,478750269027835068952154494,37783490022612003590530,301050571450086497807700355,308304126367774272855937412,2525627403204806843238224007557,2198811231504886504404969623942,113022505351,27747218134252147839369,2535609513438380717716632736138,37783417958417406103948,309521760131528172886528397,3783299521305122794240196153742,470287788290532664729211282,105505984915,67797605706495997883648211980384342423,309522645683378482124132760,2416744297419774144189433155993,309522645683402684265075098,24015571433298488652639064568369563,27009186215327559356828,302266581756288517379789213,105505788318,3723877189608053071708579172768,461828407236833154376339875,3763492480381354750471275680166,309522645521242297663721899,10304702164991478401066422056653228,111948763565,301056475002715806500065712,309522645683343297752043953,309522645611327497235796403,309522645665370692764242356,3783299521305032704646872273333,10304702166201142054406405964435897,37783526058004213338556,37192671763905632932286,111950074303,3793203041324257920268678074817,309522645737421677652578754,284130628156466261864092099,3525797111177821447951515521476,37634727005355653272005,301050276302176920407773638,114095002055,295012731672674566863458760,3723878399419406515654096589257,2357267556681259363553881133514,1881880445346907620353327534539,101211345357,3179184781248341435960600039887,302259054529800367040696786,2535609513438380752900200042964,297430878405763610013012437,2535609513438380695726400180695,2535609513438380695724521132504,2436495720376259463441191571929,36749283289814641971677,302259202175839138057359839,309522645611292299977789921,37634654943360616010212,114094805477,101209903590,2535609513438380711117683921383,309522645683349892941976040,20771713137710892578834817741558253,309521760131528172617109999,696981374102783336584288512231770889916913,37192671561568915329523,302266581756288516842918388,37192960000856571286007,309522645611314291016176120,37192671561571062813178,33650104160455031427580,25962752060549764298607202233389566,299849025210905841638838783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1701089844174510291656784385324037613968409507267434142144198338659959857549289477472186063839040391071148064504234744727207727715769977931234362729610812341700467943722638590079792791257445800335902192215041703578652561891511515239858028733994093024435670831652237227113672909250276506357332594188118056515841130591438756974467275746751935823143616177590070313655996416123832805579053153740162304191266199783942055599295135366064406153693654150671724455741553449868726407163103118661847555388490205230691899136963908935019942060455905121519648671137586672814182625527592256987116154037575268383682748483556879202524620506432308578911918139693954444612828767157863094064804517147191094231423250459543095300676155282930781743231119381376300496884417581965823384376662340585550399628358714233170960947980337470211091922708471050273471682914957987990757115563656361261054619611581526677054250166768099331564541125326132848012776886603492568213562516436443259149315490207359150610954991487816718359078035226117764321972593329438981352166382033754101674915719590835588008743646924372391992138112515296750913890841607558093955065000835574105977479495847682924096352396977571567940610234482218509486070020810229675791016409936003927777607276280759396394129632132620847729245274393968931742529183037535652298887954516677451966605024524333096194145073301569622791900060077241917806172697077712070317501578149368114132199658857042369660868248417197475634458095234544859710692600190145302686304835663231910093842427772817177200357765257583794868682518483065887032131968882898099281382988606676310655497355356482146990446226008153170465142115392463965897951215042986503329585380251501228076590649884554848542783342254497087728954091498568031830389528244711046606317588661245566375499813418741690768751046291655866249396899805920045890681735739165094239487997788628132843376445851330077979257589267963888402218012623778416946030781820065002371210706587426767508453933486894669252423882166444772621439487127913961285285740743529921731405220205437573141085217702907976899234020678984501114473162985506255996879944624907890080436910482458677855028315394344728328614029105916035064194061844780564604206574356069659420920842566762077829738966182391848478287059112616185362404139195463627460120770217400770496334537201871622357241001845868874340487245672418305238941036784269477592954720684645672247938529180331773864072705443530796296351668617106792233351645637627449377912624045221158888857595996402472755828219423617805792873847590277689738177418378211201063219945007218355268955925014947667829731758712078161387607532071195322111028175946819216695838132546081224841818841587869426676954672394361893977553028109791111686185466467156034926187210561935199170394556960785205335029993765172709592601025443197243896126448199684037095581222527170414064750312602752692982553797121659988860507145534235141401201061147014904300244248328936806103646754472359600328741624132723421994508811177999771926721352878240706472546503331155602868804749360852935116288139673065747835989308292288337539726174209770526029095861353983400720039857550841814129593082708277836890838692656529582040889548493493492402328517047482240932457719568058910003777251748499700341603052116457235519662234265549745595940625675345716326010866862153157847995322314232841679338465658990806246573685404823679019032955433225915629441395053611173132290060761990018212695812248363528359423640747107777801051874800693760426743064153271808116596433535048588986273766323283713022850691987266807140117623012917589478878503915330140651621757039335193055559656126350839603274831548548557026211160357564076005996008247001007167537520957009588300608587944400006617811179501944071955388886048487072700515206729383277950390033978630684013192665968648770465214048402549324157697315253359820491953018699587371279365952374886298346575878006374965934493803216377274813836372298227030663816838754425983281109272938643994148756025743220641350592240705910016530468208662710812842444727337129387535509715401578276308750419169434703118788833603434882760577732800674593507223392363460138339045188553084882354502131789239616030440698425972058554563645489043904076455849350635857383455168829532904416537080863414128716939811501956845687857262302701013349127656119461340020122367271510414607063588580456594608182176419229119132609857725730406793218)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36602664210315653419520,25475914766626949163754738743677442,101212262915,1782828317094343950865952018951,29856974740725743986936144111047177,30830530399284500837764638853992970,308312391481982579375968779,4594126867935236625,3773395991840173693417729036818,309521760131547963826410005,111946928662,86177124887,2535602259293131199580342620696,115170382368,94768239137,297423351269384840449135143,461828554846790351815905833,3367340786149004507199608328746,37635916008439206875695,30992789678531565930422283925426736,3783298311641415349487571767857,30992789678531565876414272769593906,30992789678531565930457468298039859,30830520495764186554687255288386101,297423793991242607867564601,101210690106,250275244286140389312664123,479958604479581744309408317,400169500385016218778800702,70457359891139638563532955323616924225,250275687007998150288773698,110873776707,33060294644285462057540,115168023109,4612246824929923655,3763624253738522702411986768456,3733781910583005487027845075529,20771693327045848601883083359392337,696982703574227489305465605738508566008402,308312981777792938081489491,302259497341767518455140950,3733752895034952956850416652887,3783299521304960605267365433945,114097164891,2047375332365407694500056957029573159162461,253228318989209752806616308309103350371,696981374102783355927101626065835537732196,2535602259293131190784249074325,696978715322273227601225813210044405650070,691534197451419366315262964140858274222744,766336931266353818112384230608129203920698467643462319,1257898213499594034883698889394,195868859424670205243167411,162182611202807725444885243874862666439,227305210955793596409877192,3723877189608053071699988222665,27585315141253940271372237661835979,137392573017786683836981887905608194457225868907223,276871759909884336914338521,3723878398533908723922275439323,3723878398533908688737902826206,30506843840465276628724332018569951,3763492480676610742045980365536,3773352469772257303686535320290,3773352469772257303688145933027,19797682029174297879332137772880615,25962752021863695313052498836361961,301050571432061101766021866,102821303019,696982703330828645146361929322973008728815,3763492480381408725488492253942,31289353326164871647991,218839483087098071665021689,2069166696128345225447508863902661367042811,2292419178002394448254877134422637060821759,213351479155282403686396023352931914497,295009779797226819544519426,30506011840789780536712618435154692,25962752096817538850997489246409478,111947453191,3179160593728676871368181158665,162184964378319173067663356096038966026,113021063947,3763492480381408776077034001165,250275244286140389313188634,36749337333016075899692,2812779912781391136855169569606,257527470516024240295744327,1393964074431320177119604920425051059032905,6277721386878168853773267366390152341220851973104618869608,3179141250915274771736566305652,2476177510334501825987165655944,305885979580639835958940553,305885979562621034839184273,37783489961027002373012,9220259497260671523323322113018697553314328725713383756695,421290750806430322012254602481523699204650135560030381351315084242,4697651886592836479357939992013182193855384259614166683081416752480981399210767035561822317075758172932576255]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 141820104604829081911977463263388731270030059677633753555322109133943059132747383921549918383695047846527840228543646451332074522682414174837899128965651859284212077081458625060468036378982500313461135214219487299073300838656479254868863192367589023932025545335595760716039868658481825471056049183552275089614825490035982170067224461738854277597582475857479432271704685137644611188503426995245163510211569046672778365453555091506147123388004400416197841890596340389881189410069917552618295764824691461503221505342536156771293195688414132231281068936626595855651161075795335685860237984522156255292530954499743338310277143491605733125736224425979490254105041992138465107776331460112138050318978016348291244076930652508271686922524737291266081013370943956159517818233248423684295165868508185136369641254908685180339326777384229001080164815921810336740063517767618019693769914609490158967574753302275196054160830878071966594466479332475577035029855995130901095034685818549884699542689834674843047735633029516549071972150755562407823778337061910567720623780418933554073092284958015822988379608412523131100063648615786711344422220331196095260708544202908250199236449670487821180343368340786546603139148248106982490663366212749752886492740741224406917816826206950954915893531546361424165602140153155813459513033616726978674056120716938278807470286703083442640867243264428004736099197291288273647380122083541969715438690896995078936818218566207020079574608142698874132383976446675704660831634218622485039253141041042860987486346424609162415912989025819641062752732173740642874541867506851219878248420686474741751685663812233784747013394750211293862602176026792904897487136950735616218419948973244675621233176492300495685656770511967409035110668648933188529321973977475761095973179868378437353829190123706621122497168258759456526424608360306333098192201343293017514605722297356141999215057882875298764641495440082548257288156795619558420118192274939949499102294106938395841192541986347263005354848484384002683096463794792677865362157067947955526367321616533977982300529502891682766141136221511490506401605828552696326126139712569775831122465385676835527501390740532141782490129503769854645246801134579153147970939488241440865363161591141999050812038365716226891909331884085164553302199025336210872123783108861032034262973414368873435722345491701588689323121388647401202964793895910490060954009840534946636438062807846949343244096126046103668677417173845777016046531989978214274153559949212715411478832388799417020387462245808771019232887582672324058908881551654391837633478152071051208732312478701613218145846355086451045927443911117462104229599133395996701422398934317217138401180814149741799069492593612403436890828275483683995578726308505238883348409158937884919908865029821709480222273969716767351893705971994195967178595073493401795108198120186026405549392788289279489400984369927186052522448001212263170701464620926659732464021285492516164976241459647618637796738669411804947673818914820002880067400462272441056428584508609811786379243126193314390352048184731635037779370499171009594908003067759711626952063459794862701243057949336156374679498509784965046391513219555656549)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [114094019592,113020539913,86176994314,295005647186089369313842239,302259497341767517918794856,305885979634683029876970614,2535602258997712979467032630395,2416716485041508486718147040380,249922448552422044946299815446302037120,309522350535497504375313537,305886274800611405442913410,3723878399419406482655862363267,93545338321383635807321726152679802970121224230024,2416686261748444168401519416648,295005647150034184015811966,51427093616273563384379715450395436760721256785352213335545343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15612554290126905611250676787858079340513293870625544621862264512944035012701534856245302376596412565623381217812229520605425067519318183378260118362205906058398707514439018300610967208188068766117609611056258168045920127831016617977601392851002703493943054350357974917804866426465446612318118319947791988803605855220875325542387036119972789649245298509077330289538914584243520039740277118629477639526855913653087836660567673688787992335727080527275836835677541508426911622050551077501518829122046349425671546968508531167439629799275779444202266645276569094237343092867935641052439264918332575260888234873134962735765117378896865334524149975251987636615174716014570819876469075754319254907149368395212427486383439942816376982533212254976989400011209606849693333916648068425277820588555666649794278476218091317480324929693219462130547208299599000482824968696446609107975285898248481503719120394343732163975193789889735186436697235164202913189686201892721464990519243919059355208320939116571948811270532566570402391165852891660237277488363262688181804468167621833790049954921470855683275185369801278169587423261899982265468126757951646963739291918471141056451291601944225345942351048970876151470470462836095496527252209840308580118648723143613392457795284315782161509822833204049766102038020293085487458965130373237069266965120361196504981606361536505990145273756928009050660759326525728927291478023921923258028190584788485373576980163479656493796294362851865483474143808644031051798046261826212984170432319076743895495765233157032810651974608677555124412820043281317175388433182048187872730672639850549043040177308119857668134541580817819611948688621206707943138071142976885548700665393188153086838650402629002892470172654880735798174257999184101856203755100198405343990046177434645953764033557334526760261021083347714606684739376819918357218962882253196883041659376842993850915180758322722673058983459270692079916673852052735848825567985217658527066765140167798101266995976666389827611420514354470028741688874664047826872511930834901971833643266773531451100913235157043365800883134692110199687363253483615584248945601784570191965452427850683034331902742286330682693334283989146165317253705972976036543133127766287110959943458892274184093588949191551495981144724544308170974990295540090524528257609009464413122947140086892300546893158253206098907310775657119822807960498205553228550150976200340515751668332717868665591280774384211611631421993821417900974872662526587015626706685673763950076958455196352305219311253838827209633197033534724820254368978058206140152815502945127568215876986148955201222694057071332200316622354543370337862226947101599234735254319158196547147520554846788821275576496960882490927150955333700336605951542907565001823496001057621672952318356113910817872702179336615244320583309987741011266813600818071484204884619941658621170961701)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36749283289818937464323,23041728506159402222755220095014404,309522350535497500080346631,231611346997318608388455587757340822761023596559770633849332517687799214675466,305893801864919384413312524,3451289533056641495266261188673365108889099528723138113287822177637903,34831632655246777521681,111949288978,2466271563903663596975080740371,156867484428278604078075700368811660823,285340734711801393967175211,696981374102783355927101626065837685216813,83086648750900355681845256572353123887,489630011036498777707058746,84415795448678549124482310457865508412,3723878399124258614864468776511,32470161148251430590017,99063207490,696973397761173752458366480077895551161924,1377629194593440915545604265296652741776965,2047375332365407684828060050179816663684681,84415795448678549124518348053125011018,454574999821002989960435277,29856974723800339718409370964760142,37192743583977506772562,3783299521304906568672933287507,85080896283817780883480220993607145044,10304662526724178028491843487176278,696978714916565614411619260651752140183136,696978714916565619247766071659951260046960,84416120135592052156078966266611766897,19959772940113096557003625862895221,23909826915584906827383,297423793991242611088889464,302267467254038449236809338,295011108088938300936132219,33649779844097590302333,85080409535713575534448343484636206718,35420667275173707650688,20284846164662158320711406885869187,23909718829193849738885,166172485690399667443894345174160053896,696982703574168056086794574960264980993673,34684040540910610683531,33059484033738884519565,1361288325845743537990507529104133618472598,4540129834176255640,23909772878986988361369,32321614270791040505499,83086648750900355681845256565642008223,696970071039894946381681397786508253992608,25962752079892577412450068075026081,37191554706249824999075,3763492480676610709047746139812,32026394321216353146534,37486702611429177890472,470287197922664710911760042,459410703171527897864083116,295012731564574974148908721,20365421132186129965482570888615602,25962752021863695313052498836494003,25962752089563983969364899496498868,22717170333583424789525594193958581,10304702164986902995967419068749495,680637185043761743939122031412482794526392,30506011840789780536690616122513081,304684728561435151883966138,33060384698677232178876,162181069680248259861680166990502434494,3773396000105323967916474635967,85080734133502650030519274997690799810,25962752094399687247816819125556932,3451282950234845045740258049550628876719090126082240493650431773152965,3451291179766843771252462288583751490028866651929674772269972358862535,3451291179565853904090313376051528511774649683092748595427195868845768,3451268142502051407205723206482972708867579924790629725309108988319433,421300393881410580839813207168325219130140835622045195580535117515,421295371390864625918012821323579422661644704786995367839982851788,3451268139488429498184654081388602429545515781841212069499736744171213,3451241811214865812642120856285361044741805703740498308032209087272654,3451269786801282547683767731627988204041144963543157128883921115584207,28272909951363928014548271522695550288140016935802908457160103708041582288,3451251683036883541189982490493536952795368605214461991432170041677521,28272963859735917684487757944818152819841460995035494888077252605443315414,3451269786800914682903080600460211642111044542497321768035466322286297,391706724409732243803739866,3451282950234845108597982014138718899106889452718053652687471491585756,3644650234838908650420291540702,85080409446555291025279223808734009055,10385831803405642649075439992346345,30108185147923100735210,32173968282603196323563,33945143970446965806828,34535439789602838222573,29517817271173190391534,31583672463447323907823,309522645737445879256585968,31436639013189729228529,406215605132538870822868722,442485446296811935570007795,360275538129070279925765876,442483380261475680100226805,355439244482743809409619702,423138205676134613663028983,272040779628476411782600440,253902021312832249476519673,406213243949297436000261882,295005647186089374683272955,151133585431458815287269116,308303240906033340366493437,279289906697023172663088894,297423793973223807016081152,1257898213499540007081870235393,1257898213499503969488221247234,3763491271455481050856539723523,3783298311641415378067088447236,35049271596843900279592537636476677,252583825181264243213455123227094587142,105504937735,475123491568991181428037385,106579531531,421296174957978442649980493996265727774689292030532470638595970828,421296174957978442649980493996265727695461129516268133045052020493,421296174957978442649980493996265727556811845116305542256350107406,421296174957978442649980493996266295692061714591587383360824973071,421296174957978442649980493996265727437901899580423123377576056592,421296174957978442649980493996265727636040007630569879849894057745,421296174957978442649980493996265727655847048259135964248280045330,421296174957978442649980493996266944729169031445040949672866125587,421296174957978442649980493996265727437901899580423123377575925524,421296174957978442649980493996265727576618885744871626654736094997,421296174957978442649980493996265727437918826460485221440696522518,3451258267264775272432857795654021160986010858218399790615827181377304,3451258265255955597537196825896166144244951156041205535597539716142873,3451291178561125229747943601694143877252032007816378334668397413832474,421296174957978442649980493996267674895914762905176211773912422172,3451268141497322732863353432125588074344912721032355672807651995981597,3451287887552010587335859291755778762551002235304018501424272330626846,3451258265255759402188640206817408841686865765070301954384011130050335,30255578934535570724640,34682797512225863112481,4863988760683452196,51426725805370768604174642480251449763288296492669239118698279,37783417951811477477161,32470161148247404025643,28272923426401953587403190900919412648909143647472732491761709482152728367,1198451700629332496592531134259,2505885652097600298778958632756,276876482852898319552911157,295012731564541987458783030,3451251679621625266664910249349739653010253721064219771690099149805368,35420883269812655396666,3451189148037917379833026092861780810947305927193114613679616173184830,20528027078161834563482740957779776,291385954105665107338073921,421295371390864625918012821323580315305544712374720949901285300037,249922448552422044946299815446302201670,28272963859738127861828732043623765150454173455254272577656115875717846856,3451222058932557357987927975936897975170965751575377957957870910609226,388084079742198385351595851,3819512132756707151,2416735833167861145145346496336,2525695107773648276458404779861,2416739461273719756116578146134,3451269787604751581785884282413725956704437760765210121595622207166296,421296174614663522170236084838556021595122643244794966335818733401,26043881732822558899625518589286234,20447046011897116604632826269275996,308312981777792936201656157,1897349295007214054686415838499824508221216856645195345681542419145139601388607326,183777976401605026627983199,231611126141432219679123811801672657239372393869204294289454052699946051606371,3451269787604751581785884282413725956136441160180134802345306434213733,249913038346299138246847887147439757160,167502525477800362327216208234809530219,295011698492852656843921261,460619628919076135833966446,302267467019816075650635632,1377629194593401295419422526826369738512244,696973397598874853089400212353379520747381,2416735833167915194939288754038,27156778182317086840696,80271873913,231610021363185309409962870913911755261106182689728625843135158157760288167802,421300393979502268076643108859965353444006714849858478600484722556,2476109802223759500195002423165,308312391481982578569746302,127330231016534486701560997063695075331355150341990250064343361029618301457441166254315392,2099730083277322035382734198658,2436525944407211570107343935363,264782796933714012697237381,166172485670591416561271010844742588294,308303831273901288814614407,34978161647371867461512,295012731564508993519982473,1897363773767471243408752984170164944394391715742107510276196834876821629098170251,411048357058066173695498126,290175256011325970941253520,1388519560130853821529954436256943968491409,696981374102783355927101626065837685741458,166172485670591416561234960056685762453,2228558066273847025726294824857,304675870953345364148524954,309522645611320888086337435,2047364697973484414159784232609026472023965,3723869935315049452601081599902,28883300214535773545715035251447711,28883389355890008650011861386041248,443691420259010822885676961,37487026824420441855906,3723878398533656513547049146277,31583672470044662273958,24339961177118137820708011818653608,2416745504574418062178744145833,2416730997464582686614689028010,2416730996431510964296309413803,29856974723800044570495395517994924,2436545287220307378776486647725,2535592584787124932813792483246,279289906678997778231400368,3451241811214939372428082418950562245399108918581312007510073900177330,3451189148037917379835218345317777165486979737696623982954159839025077,51426725805370768604207323544369706658673988831492630687684536,17769470778161000238398614088030138,32173968282603196487611,34535493832798366832572,36306615475246240864190,421296777952114781874006682687787374152280238972664695412327618496,37783490024808610928578,309522350535433726526887875,305890702469599640033040324,307100218566825491315857351,37783526057994817869768,19148892559436573398894741836928969,2268127411667122595333709862858,2831228796961461296053546732536721234015194157999775204918080143399865074155984850,357857391305911442713319380,83086567542033778560863185592665511897,309518217924197287228905436,5709671415985143864994263313957217326492719069,4107742508908419038,28272653800602990093191516612301330083670846263559635243629240312858056671,28272653800602990411974535816778502752935160805164342930370695218741549024,5397395639021407137048467986849182812005930978,295011108088942715088803811,37045314008291889780709,2238421686427551918456736684006,295012731672674566862411751,263883642161099218228120454721857394665,2228558065830944903022669633515,32911838036754411624428,2228535091959916952035344521197,2337507670653596706381431478255,295010370201160965587343344,2228552016921805888008971622386,2297893588806168727225953851379,309522645467177112707241972,11062509097488693951017125307846798991126665206,1388516896887678726222996641882120607733752,231610794493603860281200681747867356387024230115358750160496469153580994959353,10618377403806938535816627218326288405910317999655478892543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 70673919161567071545312896383370288811485525354803606433672714459633382831955468185412275929597166081920716159049490110618478370273817529242791667462490714208920417261139998454060876651087097982338263518715980654162456120809555134039814569328796370779366719890248431315737294562038635439300782640397008715241812808424729542534212753927998036749943513262945804698195241981096104614881251061856178496610162961573439774312181214594405294215572707573670547855106503581035397713997397976861738143722101427981738269943367680729210751714012353731735211534910505020510021192948306694922264314141417269321915823099968108188402839132202946218362481625564854409883986172638649505318525217270159795697933762295415210333930763155319099374864422869243408483738291200207928438997451203869835392814383927677159351384119096713970380181928212652078002330642554768518515911907434791408021801449825265721172073908981928498608998400949125247730501624080304192529391149513065599962446405953405542395969015365891647902064258548494613340290885390042813537838262533128134597955428574266311067257048686911944796403417581456291190880992849467025020189540991143093923558202800649580249453572964226654041218200967238959795363943671733824170497708361587618125618208864980294602427474014821496909390165147242625864048741170263301732051457844303159755653196565183081269251049755403066438885762485465242013419175868944629453392166668738502606062328984193745081845419871519556386918360833560518632008022891833414698077887279862669442737715592894913312589260851930772459828731823548891092183124714521009215341742183493278668045698319538811383986854422872698111533846305599461348433612549404292124200527843083204948479695043051841465864993979880922966170507069850406533837203095023476764725515998700576453608077536832257436144306322940775369774108532515435016553482942455517790393645661563560213248476214874776268666555987015949403274951286584766148192668751285638730330588904216721075706728219124875369720981615683755730783325838960528273260655473917313607471688529009748215159473358026593255406319217829686262964928707979213547736682140300390496787508816486875382654718776924749201401816085163471556617584032792363808771371721682345082311120349997195775704034605275447194374829142392473406959304453365517375718394848369657814404115834415138579516573711473603050394535392544402213807464743907580640986845251438341880500654088733208040818160314671043491271314942409388726674278211002695869473926603269676000476130236707651471858726178269604746892130340793681698802103607086168408014260317166559017921567032666150090077943738788479491495675371351884464262347279169830365321437677759590533003716124293169060888616265124145750108169717017862781245060681695424994300030283138420415521352993865992829659252358649901716942815638632692900840748040082658495660342244169832061227191610160068594122776837899379300718759286709067388499869456218696696165722313217750508651673773651463811717390719502543083387135474723985544578966036290042377766763740191231460521050183969864642375272725586930904387982314663779341857966035261115699280744848186110773038893179632169850320811608189664874550021914019936511245218870629663375473626279710818125382012450710045188320292608394741220793989870988607315070135145654015147243977950323661749563929325608393886960530752265991047047621750725533730375247114423187856682670452719086772898361477929554816595665862850664532640706413474079307598058262813539390528645420279682865188485454215125039356187399331890002603654752551263359036298946766974179365256469229314309952692410106595679825344053958062333225185391984864643597318907488912048395504442619007677750086059195062109135511351265983221326815021517704923374570787360234933697926799568715805556543701479099778496243559615287803545180889330856757809099672705881331173993099906601543838851311538113719007009507168173968641583527544361488140004674776093641263433061761247299761573101805386240177454459114508832)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1350403942564537833399225782042702287706118,28272882978252621215058024013246912563640422577536253687699532601388603415,1361255759516408360197053730528824851634201,3451189148037917379828641454145322892697305338856519140607310368249885,51428074437366421925539178905032499885769295222973412395620383,25962752096817538851017280992876579,2436495720228595419067758450724,151550166063966664552422298146500515881,231611346889464004344057816920349175076577080538278635383262484753856351606830,32764840562511371802675,1897360153386814379713900890137609489119244103853545535568600490339118420314724404,297428959638095568348846135,696982703574217583366856150860193460918328,2357267556533577324573147830350,309522645611320887280113743,691536856150918650112532729344155108448337,302259202175839141010315347,23041728512206245164304390127392855,309522645467170511610943576,25962752060549764262578405214034010,276876482834883922386098269,696981374102832883206426034821534257518686,231610242556067740047387069256976984098668924954208191121173616689142991591521,696978715322273238481558189741706977777763,28042438110221288937573,1897358345350518378862136266934687670824375207093035373656114072081080852186830950,25962752021863400093072132722432103,231611788709083154867799031257432025212490525073788737258936983084579012122731,168822178809387606603971444087015479405,309522645467177111901935726,295009779833293012843763825,33208084954392925542515,3763492480381156550297638574196,1897345678823412161076938309067407334669427445260691570269396101537786511670286455,19959772940112653781115855713048696,2416720116099134423836301367417,285340734711810198651148410,259947093583189105867266172,1897358344135689680674632050177598991959492789583859962163933451459699309978491005,2476177510334664067738701994110,2436561009897618968197820127359,276876482852898333780482176,309518217906306064357267586,461828554846816746537982084,275668145689535280325761157,30992789678531565876414268742539398,304684728399065841694840969,9367738265731277411833979673708073549715410738048250157195,28883300220580402643788181124978828,309522350427382521721100429,307098446706524521676904592,229723062631075845329590417,34093618750726335109270,421287737797597336405666301918673970376539484184837526878161901719,3451289536271081604999542805184637871381830082922847020013220151597209,3892234614885201898028365322395,4143813095423580316,461828407020607583086942365,273244834714925284021344414,23041728512206245164304391738005663,3451241811214865803662654796524293515298366091531655435266159543228576,1043089252487465343684609493243110102136385475631806907066183655877915364049864697905903736994,168167626213903181131345639724951935141,3773395991840137655824617052326,80427868191265314913304215336900892843,3423140386208716975,309521759915285021760067761,3763488853161210035830299433139,20040902584573217726409714872490168,25962742176372263129399068762052794,3451251684643919665163588182922433979346268827524416584518782627518651,3451282952444777241305710663810345689396085047740036790609440490297533,309521759573011450078992574,261155133526676654541412544,222466703393909317098969282,20365421138231644363140675460995268,74445774203715787254945616538280204485,421299791377735670955289780624180725418899086195188430260434540743,276870726549892051369924811,2535592586410672580881959852236,35273309543754053523661,67798741600669224645452894423341996239,274454203490631046900324561,3763492480676610709049088317651,51428172529053658755440870545166892979811037300594025889175765,10304702164983951444838244588394710,309522350535433719815772375,3723877189608053051911195859161,10883945258840714307844104586024252085280446684,20284568800803837126079475362961631,2357317124706043034587751717088,290175846811524091260213474,295009779797257610433042660,33059303711606328695014,2386991415807583766335438625000,1897361059227111056912527331672157148361547206331444594037481424009540936766757099,231610794790196186925395219474159336422535425112057548433681915168240259995888,80427462424200768616662332784906344690,270830820106540948193810676,19797493857452180447155474391046392,3763491271455481086042254514427,696981374102832885625458337764288428251401,696941492232277942986023552320022304397585,696981374102783336583550101968689448753517,309522350535497504375314798,3451289536271081479285556422269085112343310772938000575254152742869361,51426725805370768604158307597330040065549060661672071415110008,28558900518836120726619945607928185,166173297343337141783408318214428039548,3451189148037917379828641320335401202116850442105367443866461779433854,3763492480381156539303864473983,305885979526585640750291328,308303093296051953671117185,2535607095586705494856106383746,309522350373323924439931268,2535609513438380704522493204869,2387032521352242679496432884103,2416735833167915194939288623496,20528215254729396253992505972136329,2535609513438380717724418382218,297423351251352848142473611,309521760131583148199025039,2476167837747515529981718927760,20771713134087214659384079620970900,37635789863667294771608,34536394557122156009881,309521760131563356989200795,36306507388855183972765,3451282953449383318997966520312750831177234805498287792505420889627040,25962742118343085810029934066702754,2476167837747515523384649161123,2436557382677474330519436204454,297423794045288006176938407,579285906007988436431581652728403278976458865303760303301979675057,2476149696628070683185024571827,3451289533056739598926119431589813456895467423119176464176077958191542,302264220284781517201021367,28272653807184406039483783397985290179850491449507131723909580075278703032,2228552017806835285576793921978,28272977366041141562129223735013653150253411005844564711834635600636320188,25962742176372263129407868882033086,2099763938661282206735015778752,2535573241236087292592080787905,388084079850313365321619907,34979170576848733149636,2476164203737996141722784831941,8600751901146032489903186796157383,2812866950717478447735753808328,2535607094700991528149591103945,166173459780896683008791194393155672522,2228552017807249618943145875915,2476144861367676229619079420364,272040631477986096472168912,14273783760234443714961346295782053087946742228,212694653870081251430629978591428778453,2476106174708268757174098663894,25680714304861597833688,302267762492004611255802329,35049241881443712377145271124761050,5040545601560716992998840440027482803316922843,275661652363574724636482012,305893063778893483495561694,256318840042486368486103519,15543241078219141144405890711349888966726659647059777932966718360398705055007742269923,1897345678823412161076938284475641490701659035643877471386485152755765610537720293,295005647204103770776639974,295010370201167567222086119,28272491986615511328556489979920329277475153490106952018309436888543304169,74445774203715786664649797383481399787,528232677023208437331161245130000846236318658109453186642936535550,30506011840789779761968124779600383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 61697569511520868310324448713290127330011724098680223411222470723259925901482247394536714654440910030105077289727092314520625999287439628826611757662739902005197693216793124038624054618383028332348851697083030828052111946187738561574454141683127925514668147255009510926844360181178919399532842204929412334295333851112074812228323402477517907406845445237023369852587082587785328622382261250454905896030825705191951127335040597003025443025927655972754866319345672339097050368999610668390119506971846506167785510668145817453496116564391245862592414068265322353239310173179834445264013741277565349735133055043731405251866187145717728417668333130122423548955703342388106889027048872271037492156418243348191448258019670792076867534892903707590722013754884064258539180827113256335409542555561577332060180144961788498354327425268528180668869317355990758124770579314953037741901538176998194374532931441047153673339163942272830302846772030741462163857623011306019857407694993881379757631355446044103217909889326015967655331820870137431096223474111456700228812181890272909063246350108858673037823523415466704237905884010154176860848123694339197610471865951428852871568843809981016542922517649506652730809144621828973995805545735847925279510762747067614255254687233953413454898889741542083733305985624090586303936688617974937320229931715274941875790703414266865076141696517997914696785577053111064734221320409781342829886923273796928012872991818656813155850605613464452672522410222262296508969695284159758730977577180877946429337433158114161130349079204893543734698903821419528295057868363002828038684862617330710462111326484063684725352939180542621744881383548536273137062147893400924276095485440954180649573937045831230341236727349138324398662985974090232725857657743642739253890093825685504575108901744116847811795350624458662495631170545018060059233056150274849077190546492633277827893225751514545326029907018430089406377930299587282701465729058326865661341609600389569369567624031393477898201477407526154386197274456553782031722494261567785463918949954387116739593125978280523892829991106100780224659592694278962676621371252149365091297143134362177530867380477152589302309255799155150329716442343210030566847788686406327853519970539838555444973134845674773779305519810513617819064580168689250420510262048426496290432415254833640469599680889875770101542350487890214363391129313302947806918529924757132634441778315765821471929145995200878514106458750611508777128921737408870690178026322206773796987247307245634795532456765557056158385094720003085901760895095600035452195242348622189890125893081910702660041926839676507274576892046012459853579104729699914502156821432616120110250178949761103692107568964756616303425160622026751658254650722914071203058903129096916564178398517620388831640088103535469551884614788855614756924448308096315073573579874224424690915861774726025136261229894760374028831203022395934759893293058720993946972996461783289240240474295453791023868302529724982458122417949612640121597875534166207758355518592158191208888324793442785062151967496780520503542736413867724859664827245496971866874373784433574965229305973213062903662980631629277040513702892312779792457675620968706819260040852575938733370902664229618207232606849110967652562290636732954745950979843993664822874814392444058628952548459449322530741282505537510573403576175608482853272138210322543820706052807219087804566168594491802830250080588280560963800547822669828992311239965279277095574947770545163556571267766394949283219693)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [960849642111876933478133627627552865785847847724456456,257528356446190115056556553,357850307612056555664677391,272040779520321841877621266,3723878398533872664338930375188,37783490022612004641303,3451289534463104617817116113588767558932557493847127100802702536251953,3723878398533818623342425709133,34978125583382422362709,421300192131413670222904491877927169094838382933879008534406797914,307088411101201899805121115,3723878398533602450560311925340,3451269785997372100987623900024026072213299309869809991697143899789920,3169263123504034417097611057763,2139403405589468602703200950884,2535602259293131190783443769957,256314707251099346485910118,33060384707474399074920,3644650234838800546445638769258,243021246520722781740604014,308312391481989175639513711,1034583358044311657611519524814524665928304,2476177510334736138526879455857,3723878398533818590357076351612,11240882405261751075146307441185417430513392317,33797822254624552360639,276871759909884328860097216,273244834714931881091111617,37634654943364911504066,1633553424954927371564205739463043518438085,362693684952237913229597383,3882326258719940343936451812041,32616690140372225661643,35422018535405181606605,469077386569258153084984016,421297380676394219297840501998775873081883253948738750093194074833,231611346983840272724658268262105277572972690385605916770977984702850580519634,309522350157142350796528339,11062509097488693951017125307846814380531063509,33945143977044304173790,170161873984468820345710939664747961077,37634745028553745439480,51428270716521866889460616499502552628561934476413261342219032,4017553956854799178,6277865060162225144900258550216289141788439190881780538196,37488323869908681136981,2505892904176652344478271347542,3451291178561125229747943601694143877252061718377321183794994992814935,307093723817705459116809049,307089591747032948176329562,6277676489913423901880110319632543919476349424306263858011,51428172529053658755440870545166724619965694488876639608281948,4594082886394813277,421295974385000965142039010015101069207595497071939309999995394911,35421856179289668885344,3451189148037917379835583720727114544731351498875746003265149293468515,37783417916627104865124,37783417958408547638117,31436639006588096060264,309522349994931395518700393,421297581445680785265824704915980487813319068434290717752757754732,3451189148037917379828641320286397218210245841076959240878636456123245,47815762257045511871342,37634745028553745963887,28272869506508619188043886951472351674713262117010441232290660299161115504,276876482798848542256012145,272039746358481350119562098,3451279660431228175666262696929545451058537026772727930054867090840435,276871021877967608932834164,421299991828116496887767149025154548666927441023668640025280420728,309522350535479910310222713,291385954105702490733386620,2535609513881102575493447621501,272040041236183747312163710,309522645611327484350405503,459410555597559907776633728,308312390563164690628418433,264782796915679820830972802,454574999820965605759785859,1267801733813949090692437678980,2436495720228649453464509324165,1238086335987392014447333907334,3525804362961725590651708676999,2169124850849731419436969728904,3525793483957514632296224037769,421299188604440320005027286751791033151174509980072651749531229066,2535609513437822187798076267403,2812711000024906160495431031692,28272842465922184286876821480468521713529312183037125584357606763350891405,1049896472307865294177635113870,28272249347095908731841311673485622091619099411263623520937173340786695057,3783298311641415384663353432978,2812711000024906160493820418963,10304553583165017636569135665093524,10142403264408420234480365308222357,28272990846014073280260589550950345981588862722336891063790320064905780126,20608176124192823071773857920719775,9087618921352024811390322480585632,28272802026002183560917129479678233231069995032099968108062541781029264291,10304702164991035931339861804751780,84415876746671973370733302711711669157,85080409535713575534448336886492699558,249923746626636680276808676727407647655,85080409535713576568276696927619390376,166172891338591740477356867314714221481,84416120135610186781315010644698667946,84416120135610193864954839932163857323,80427868191265308566993721445680716716,169496691514600756586147933799960255405,305890702577699229794442158,15416443847322498311695915800861616,15543233627717371209470115643370944786916587370305227917344305476580767005115847285723,15416443854578416448524869148646364,15543233627717371209470114638813984774007623907286141751061496974815173201926038494191,1043088751642711694933956052046436721702511948985292965643652890236130120341879571469378001919]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 529846853948581337916161594962311573069027330025890212586148611946434545039944564845771827670028975198480229443875965588663274132826779215679829185669986891394745458914379628111907391608394757369584922118749611230099151898696557070222149979071607635502921236369250136045556117161266542486591393988655984179171057328105753373710821915627207850169145317250948154683945517215215966242151384593746673680778676951903389460993614059607523545658607197971165561265898885533404800886679290993726426073350716813051329182659454215348722179099949838633936734229902332002573588855426378060488420430396414796680148211046016292804029432959765612923210826651957914119660393720299781063583284719955192054513097040921720483398135486695664429035931113667637421893920344775369885318212416376072875395544991449942475478042632581323105397824294385535927502629816247774809330269462508278236279242246439724539778968673032275774556836033570148743182943837640619535614900510518665947714862604997941229978022240435575035424497258046425178792331702005730207791881896270923862489750304674428549901774194486738178852022362742115625797258918136299333058843170302452789940422476331190105726606926293762360766047522937089639009624679186126458532079893234445242586065950738034513974466980467770666821596102288867843220433797268890180646157681006495150793611529366786136318375783124230442131910316748334887421198964651836737178329799977014959737850052488519193406227384973251185810109830786071644646965743141378600749786497029037163669958538184707930766310664899961106779028344131375625813241982982196752869413419246519379209188645763892148318018621273228564224695847906601734814681482274329046928165328614795502029948889265698885529744838549171889240177894551972855893325134561393266112527330453831951996671670086154258236573463036788801445406010225571926520933874007570883937430569921752747942139370477174585675701629657343884966487698469356974557406454892241379436396606107690075404930872940942602630932099239363060106780380477123269729584069264413357459766512359776683930667867519215669097375886504737811169132557543378064382012676867655339551888479658483957535167961817472563154235696212902453567022052282016440877501365911144412086522266834405446623023251534662703255582597937047488361628062559097636931298400774410663070851163532062111508430820039227253223684247142994450479281441938537487143893305333015921692573735215780216635917536405882700207553225692280589325016264127480296484840489046035309890869439032301646712362492959143940378673339664075130907179600223337539209790613031800909478003286164455945277816992624285707160934083809239382459690728538460333870191350852310054089415146310034517658447183637677698860007013814417037794997995404421624864986124650034521355798108101836298589822125720249345972555970525753894981892971854505811648349929878292733494212990184510453287506803484096398981511265342116165058527892996920134977506686161043996062023272750191267311353834107858427706070024638055878535571448314910459773480576035006520409661174984182916282428177089371206726214405151530660364882021099422392933356320515961637352686302022026314552491195379132706978923412926008662422384527847601525731986066164484182820370119566465375027970284348658141043343435229101940354160199710266936551172089)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421300191665523052812707372662717473453941831041006481058449759245,3179183572322485750752964516878,691534197289090749127813928426111381806096,37045548195469024042002,305886274800611405442391060,276871612173769171545463829,19797493857452180447151076344536092,15543196621294652668816120699481475045911581755961421868002784629848583259317066439712,3723878398533908723924691360801,5709671416650406791040807536877792238129650723,3451289533659439436258390142043916644342580181173036669641260161473573,691534197289090745501036469582223857687590,421299990798273507115183334275840375285667755697023618865832041511,2416735833167915199338140572712,4090308651047897095822405213225,309522350283243140362935338,3451289536271081479286287217711027009499435618224349940128255874866220,2505892904176598281485359750190,2535607094701207700931704888368,2535607095586705494857716997169,295011698492797670254877746,3451189148037917379833391869700867311846348056831004352653692414893119,308312981777799533271424258,2525699945690716108436011982083,696982703249273116671729099142382898846983,696982703574187846202461666431055875579146,691534862065506381993547226121776928300300,37488107697126567353614,37488324114002409987347,28272909865788852163473314261768324315192486025728916140404788677992946965,461847149182795861154798871,2416730997464690779602815687960,3451250039541023319183036406463671472556645620975782043624244369071385,28272303266988841274077930599461067525476148805701740287407350460806241562,15543055800924484675526500638269270008775948031105725353927598317662383190129953905948,249914336579042632531460572692985715997,280504588657422124186737950,10304702164991035156725125017771295,3451243450491802533666476570371986583330601454314290485419567947193632,430393531643407235837730082,19797890041790804217986280237178149,2476177510334213606610425716007,34536502762275232357672,421300192817971672530822700432437470116437667803977869980655852843,1897358344135608800834630598258214990914231730690703225889341021915472753882733870,28272963846572283597959293073119468934508419944952998267244116166279339312,2535607095586795531661597351217,421295974066167062296556524637147572540587220396601540345252977970,2525695107773648283055474548019,2525695110135119790055116447028,308311653576219420471172406,309522645611314299606605111,3783299521305050719057461845305,37340209683300512243003,37783489987422799666494,2535609513438380704520614157631,1897368295681047502979234705975328243008625430575569797781499256989343421060521280,285340734711847580704873793,3763488851832612035582506212675,3763492480381246611295070231876,276871169560024181851692357,3733781917667456036819493723462,295005647258153567937764679,28272438079887017028443439352186179452440046853226849199187635385008037194,37634727007558166060363,25962752096817538851017276697386316,309522645737434879845342541,163513705120849009428325977458597371214,37488107697126568402256,307102579966246305322245458,33650104048291151486291,275666374730057602871631188,16771401888260292465008200579203912894803909978,32322569069099636366683,2047307549851606683903408744211858228288861,31288920806856328879454,37487819466750415641952,35421784130494945860962,3179155757435102593695609920868,28272141500726619175592149752812965838558648949416119856505158268097568102,37486918810581583502697,163512407106055497606972960848680131946,308312981777786339131891051,291385954105731089848114542,28272909954657346947742864708622961304077226023570047546806281376501767537,2535609513438380717723344641394,28272909951363928235272526737682351229389206043508475112622367550200520052,85080734143406172115689785660422921591,252572792570510914065176166085881142648,28272963854801413396232225228901668148743705527202955261195369405892959610,1053714924651991962367140609291533174364189976364359037,2535609513438434796092506742143,20771713132869729046109493878726021,2436547711122496689609221283206,83086567541981794012533796618400800141,301050276284162521898818958,273244834859060263306501527,2416716485631804297076852039064,28272963881132699478313264887488733263813218914958640968995729978285792667,3451292825271400966731364412113271506031466390339607826312192005676446,2525699947904541684425098730911,2525699947904559663630645042592,309522645521213707139390881,3723878398533368230394339827106,309522350535468914121022884,4278471909355921905637561998762,309522350535444721643167147,309522350535468915193945517,5709671400030513217504365684399099992296791472,51428221532991640678579450575617380124302232371590506815528410,573441373188883016292622407724665161632323031974902925903770130720235246580953942135596619222131998563839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 534189596341980563935451245088900320958749916706246944279464588943596214065941920086364508969439445573045628560485370391472964084226981587046158375730075241926980890952616661600233328111796915803855517714000357617427559308556618991525805837794729395363315592955367037184578412299981004520260091404379214532731517415192724232922115380020516045010944619038335729130987433995398480151448283279610796540528836173802036481054323187960781656143811906603685856637717095506296753458209559010440630714415322076392819941483216296398174811911399100789344027786417415903565329816114816562666492567506066719430502581993920832538276458160661042624774673687061149709308769100741132919957319589548367296433093582985290852644828681832349087624850531223155466970222180722019656058496537186006359150759737284991145984015434534396482641364532619256220029755142051874362312814215941460488969283516376778547570090987903747278655630675199264782061328629404951737174547470952492732702871699669575322034919153341183872130005908244685093321846680733398285119639744541447679502028038020577722795161877715018973850982551462360218667982086263799682417759533174912921009394355677446943877317574145302096628259227419803553955486323822006503529886386385389711816833701843647774630791535682568274435837449690145649365122430966328449999833592834738397004691731534289091499993068305816448827261488750899755349180770303419985652455849331259880343495110958699576608323613640218557025178830934893681106886916047040920916792392160519350872844000012486517685219610393194445640670944669316173832227096659316141912995972398236973421158885835305592597241736645437621549023850029610883859641123760087238108140336426557127327073275424444797168363650577751311630315897609194491468636744805679270486421736142197395190687143687590207566882919783786581843231237598280119363811746063714654009015929345354486375474509076141032811403418950781659046953213406844540767631660081222986423600074328375832363385313938838752010637879209949166013899077985890099492470078910276750833750900188817221647070659522819842872349453276262231503869286791753263954132957119100221992441777103440466621379462936728971092988693966008937309754766559396877386596051961651693281746678517733302404567347855144914113202877204892909257830941587300190360739172055325023656408973249554419455353717099252622728344834546778114301151423819225498824640884484916714242425123975359361725398164398856959632212477420365717889835838822662085665537563264675809844888171659454401298245145469072372144322840347579289831368611395492421764297803780919376161505150026186014118660452267095569943546286778631052265242733443620354346927878321433868803629405222947612898582651054108668522955367443693155050128329070209970193477429372561165418627971940922128831960034441757092422111820776615900674510912314459858944195140809316021608355861481033707375716906425549442563063424012598275342371072966759339300161543921798590273073952281291464772052165299999557648431942154866732637063639815409928483086007853138080773536202942999981259980858726874737441150435977697329805992167328357337402872836755523685268902564668516251729124260267602364876386553538291574847914138849826022115999336235947075794081140425379068849579028114848057101542778296838783616470260548898120)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [84415795191143498737903122121601785368,28558900518836120726630940724338209,3451289533056641495266261188673365110836557504107843870829459423534627,10973219025011673613057445697631738572217097765,696978714186270099941170210876477594902068,253902021709162212166835765,275668145617477685215927863,284129004662733820374687291,3723878398533872686337485446718,309522645737417289002294847,34683914569881133915713,191031531319292801675959879,270822702007711306288635464,1897329391916687170841896175265565386611043315792638052385248459329272441865379403,28272977366040538764188231606060282598717957861942028644392082664581930573,3723878398533530359980925165134,84415795567535306647334745246839348817,28272963864675645943629798000573551625632080392144333238607669533195804242,5338490727833624276680473582872777549936795490787337422111040177348180,5244130914498597037399139030068208842579065485308445418427177541475925,5298050807832898316988473060242248103926339774153526563389384761974358,5298050807832898316988473060264036145917470992540502108812840356716119,231605383173952464286009409323095680642835105443117177441722004402096084786776,1897311298961018587430989081156837594614188087585283473942369637712553450718568025,1897311298961018587430989179281452098492985357400109403946670456668028044512009818,295009779797226828402892380,28558900526089675608294316799991390,166171430985292026674336877205701434975,84415795379334564111387180996718665312,15542774161088664268234663758408172637528128079178803091242754794685818882021612789348,2436487257009934314915255262821,56377825827973983313510,231610021201419047187864349213008080375925838487058072799191009753872860716647,295005647258153567938289256,1198462580961709028253224443498,28272990745628853615392697165973668195338185593303797932001095027025419884,308312980876996044913450605,28558900526089675608296524681813615,297423351251339651318586996,2416686261453242200233012403829,297429254335577019732663927,1257883702847407272653900193400,19960198792695831695346800077250169,2466271563903627561578576092794,31732093114755835895419,2416724952245188803124070227580,309522645683327902709423741,26043881727983313431868122499686017,309522645737393088470425222,2535607091896906265157354626695,231612120114239082965580496992098974607533871122198063797236854328573228392076,421294366515112613972958592952459820876578025087020038526627389069,31879288760580645822095,22433835009961551109779,309522350427382523064327829,309522645611279106643566230,25962752079892577376412467714367127,31436620943808122166937,421287737797597336405443278133135538608901943178620684593752088218,257528946742000473761554075,3451251684643919728021312147510524001734068154160229743555822345952924,31436566948994058133154,29856974723800044570495393638948515,3179184781838457049551477841573,824296063553352132167106695815500233654865361440854821959767138715253825160446366298053494455535724076713,37635645818847963881131,3179136414621700494063994937005,25962752060549764262578406019604142,3763492480381408787072150281903,22717170333583424789534391629160112,28272653800602990436533375490225022445962968144555528187385840721703378610,696967412583883564673603673563082477543091,24096770406034376672897843399368375,7449145875023738987270514513097341836148743865,270825949157147413696126650,217629080951294460194758331,1897311299181887957089063348337571402955596388690552615133347803361848399479348928,304671740017608549830270657,421300393709747133558461370363925154868785523815214913742630198983,17282643431280419404746526927560393,2416744297419774144190507032266,28272141504017829255596750147685214050051428605919350740134741224740265675,36749301304219057397458,307089591692989752648965847,2307781390870665064049204207320,30587131566004843986059042055266009,10304672454430092307594128318242522,301050276284162521898295003,31436548934595548847837,85080734143368687593267697174912048880,270825949499359412725260023,2069085621009909248112654954242737271906043,3451189148037917379829737714177786280111643195516813259585371513986812,3723878399124258614872790277891,16771543448384361954536723694623727460388478724,10304702164983951516895837552582405,1383027183804109728414181303847047153000199,231610794790196185519324373876129587242612242043406074304148045397564643516168,1897355630921287169874855401326520042396140496946065090045636316384707082955169548,17201266161328360972485638054911773,168829156730813002631898220388966604576,696982703574217560394166525173456816283429,257528799204034895367741228,257528356446190115055902509,257528208872217734170648366,302259054529800367040470833,297423793973223808626892595,10304702164988673883398495185706805,1350403942564537838235371818403174439132988,1043057917359213262318619583738592087865963514197156592828700143811319059166287327576967782205,15542774161088664268234663959422589657693557483998019284624932124968488470996214259529,20446778552776890976761374972976971,37783526016212301487949,51428123453277756057134467510857553391835313156395802894966610,28272882986481550979764971744050507199713898917262087932996831373016604499,231612230326469790677405686914123032696126695591452555886152765475602645819221,31436512846421143691096,20609027887392046307192482953076572,33207976850400554950494,37340155633507915407199,309522350517430324744298336,27747164064665387048801,33208012896797813874531,34831578539479455080292,151133585719689195734474597,264782354121709476276445030,309522645052762382226628455,308307963849053923833487208,309522350517419321306488681,308310325320560923475386218,305891440447448977056440171,3451282953047354520907290861533490140306299550133668122858509090856812,3451225351548708133354912030296164483940435391163743084597433387097965,295004613916182279050862446,285340291827831633759870831,51428197156735905326795414632040483889020318277106185039421296,425564321925098646422986609,1257880076069948437562737532786,2535607094258377719380438392691,231611125993116308695633617951442259633084928062820065593381454998945078878068,421300393709887813321610548910739921520272021245176990755569180533,170161874024146974818928713785924263798,3169280050826692272139925954423,1881891329073755308344841183096,10304672454427731124352693495111545,10385792179652536075982462998847354,9817805478960702433045069677338491,9817855003816565987181850761928572,1897362867926904948639088427849286856916709015794680962559561726296398066583773053,1897345678823789633242981034944979249118152272128879308702471714208664959109209982,10142413171556249846133802480869247,20203696703488673520364641367891840,35049241881443711800614141754646401,22798626846204369433636498041347970,84416120105873029470470410794578517891,680645826567266807663659079811692598665092,17039816640556232254009918674562183241630752645,128627310138182612593645093906624390137673543360390,12750704599033541515470497365235563545492866101328089177904679713712921054286282540847579926536071,3451243452299705916167073259001019300755554323187121057194034538127241,11240882388646075995181934823196607724934438795,231610021551924682938247800836167130407471078053795288680826611128131770032013,231605383173952464286009427286778126533842083661320932177999631711948055158671,20609037834441807618611469682155409,37488107697127642931091,270825063713431874027036565,15543137288699125762397170544894765809104625644978242286269315200466892372130602590103,3179155757435102593695609003928,29856974733472189105285962174603162,301058835699517911549026203,2476177510334555939558418128796,308312391463996776758845341,309522645665335493895430046,19797979183146072394007623774642079,3179097725453571856390997417889,256318839321771863599652770,15542774161088664268234662553008465052662816974119420757577661373394884209478281142179,29856974740725743986942751649832868,3451258262443323579605250267450806646574533070376909774979611052908454,1306799942116739152371188706478582121013160,309522350535431527503634345,309522350427358332196888491,231612230582620552418796014913426013113978894469522633957387980341351499603887,3179184782133839194698481934256,3109852884902137712962876284849,696978714916565619242009948898823781752756,696982702600533162113296851814684260573110,28272990824622312677430805552066869173789044264592075629594762018095538103,20771683332843994855908165164244921,231612340970099135967568057088879370512409820927341238769257399257287845912506,80427868191265308566957683848541904829,1897365581582763064998491753702945480580850172173777827004248173733186190021926846,20446778557612594255219891671801792,1285060426521840917223159052494453521686470,1043079802374535348342214101905805064575765331125525337683172326408039399391565702843377557450,3723878398533872721526152503244,421296777559745039771333822232051572665144977271163618220179365837,307100955878227854523047887,276871759909884330202275792,295005647204103772118818770,167502200929530090801243688399400017875,307089591692989750500958164,276875449258699078823485397,15543159565111557028039838619288904577439485948958809724039804478794598596995378487254,259947093583189105867464663,309521760131525973862293465,2069085621009077348776968584234575009325019,151546921076557315087465407751392010206,307098446130153936842039263,252573928226992393530623672071119347681,70000167572614732855515463855020047982273252560052262959500218764490452355655083336502625376945479653,2525699947904505627032187019238,15416493386689754300513593473179625,275656339322847180016230378,3451282942601178242611488557306644557370632287886541247964278567116779,273244834823031467629715436,1852179558909848570153367347183,28272990826266009135201103396944232122746999732378561899119490070481903604,24340010752750362258767647353642998,1852180768130816098759598710777,2297888753102674166295080214522,166168672528053819742415013560416149499,2525695110135119783458046681084,301050276302181319259103231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1455608117920537210590463569948669026638318628298015191884379013157372732421067180483045062594661867392632903258777048754928314893812187264579064015625365341553417104095041775597917951914444502195523415352678776242957579827783516417659705594051380790694190422302623368326614162046219602023668601508060212536546713764913127954523883631479946390257494815712001343016577304675024585945826641307649272501594666001318292555975670872585013118031944270539971993960571169100934210541599970300551450077320223845487858905739544028582547865345202678504512504120380174784728714719901301059199046586497152815590064767925896539631065371643004934242382196930896590557829118293237452077426788968571501094327819729392353222264933292041568907405144223219444135055832351130274038461932376535572860735549115649889483949240987257684315389675389475946518846982571095745665466202897896744074946852778338278416498537132308913603038155590221545761860802866374707505061301814651989013462496093234457012478498737579136994463729416334785779952289303673346042020892943326112967506692256746977168541065768263333961075125909679530347183267813271623727225704597049933204662426172987337623872249630857670336113073551234691818063216932034247501845265979277491583241176415746913371104639362201937375917080722115408526101115585411463953019223087465259943790470047511620278027302801759857677462442679961233269598273257530266200574806904276138065219421530450125093931029490547446717613575189221194043576327218728580600391453417826880132320639165952738270988557679794413800945618503712203989716671324968574500678436986894787423169502761597726752591854129532923105732122168057682183766734245482132894261545118211573049682105808875251577317160545263828571318709047070513709446457048407267787648261290278272745430414316116705928929041478211258605094864327267687627184597850046832059749948384128838027864462720209375134308499055262604154117625746000278247650560394696980408060405238945861089905864306784522874907992451807532331996007617749806676013042242557941278012719346120326021028044695489999665478964133980954920798697610111921553873504889048419781742492308475651934281755190808431697906433655540662216079839199279258252257033379493830183779685332877875305770738577130770864170307668849883896520202151212881127950232111927604593320397975190873793874215030226106559997779467242865693449308817326694727987599004995781086804954559801256881027374195161326735628574529344078430106387740859979484182723816476466922196065860519687333171990784472186668580421471019272793667751170791964089204311003942063871522395986505829530895915853466871407558252302165771261156585244741677039247071527208911009654964519515624918398001366967496379603147291562852392494833308883611454022898137202235135156572074855535632436425306572220868094450138598260478866692253148784332760896252442690608572985724924440929456843825203709277283140568966828097446163257482492690657071140446704451589219556670416020365775832014546569549218950143431401885760332337263342300510037071025584501364281320338086235430231953478055861511291344819290427708340055691238372960683948221339946193720447949502505204538218902255298630604286614135575157216976655809594495417647523344529765032837950917433817969327199016607523138243593405510266356669988643807564231250028310046538305633235252329983793079929805357561500631164735252857282651174854061213098004770665369819888050691077978685894360422698642254653718844742578768865554468143917912929887451656435683901231348874906083678051465167312100416980479182696951080019818961119508791249989281467631258951269608334264538418382004241827409395617923113658793637288621533542627530300303958697645025054878529592714472705412449741713749680913745469350408553121770681332111692960069192735540617478339008582409402171353135868183731824876495321557337771865495891122411349360604958733152180760430505412230582321370309995790546574334444827737509741284)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [165507384894864844945265952432606912514,290164630128293160446369795,257528356446190116398080004,183777976041308259002785797,290164629966060217620013062,2416730996874286876269943758855,295005647258153567938289672,421299990798267520438967607647721616119977074679173629756432097289,3783299521305122776650426032140,309522350517465499452088333,3451189148037917379828641320286399211889871235196333633820969285459982,37634672962157171810320,2387028896198043255503705382930,308304126439840662987022355,20447154954256502023191889649475605,307093872112330767941443611,3451292825471924943261853442009793960296264600044567388788333617258527,28272990834496746754295590285168417411622673945049967819157393129463521313,304670559425987830271615010,15542774161088664268239606097402234098346673914313966456048612609822071241078180061220,305893801810840989211926565,289508496070556144078967535318263589296120249498070255824878919950042747805735,309522350535479910310223912,28272977366041945227310782460985198001168001092095962259379261234134032426,290168910637725959495098412,305885979634685230510121005,20528175591076572076824785174667313,37192959791947214528563,304675871025422751275327540,276876482852898320895090741,2535609513290716609567498674231,305893801810869588326654009,275668145761639055732285498,252573928345834637301749856926650245179,28272990826260987453818780728593616834298353451336567400514423105027743807,3723878398533872699523302989888,3763492480676610742041685401665,302259497341767516307955778,275668147256834132020076611,304682957223349409549295685,10304702164991035066639934303805510,10304702164989264179208858186850375,3451292827882332009650338855322751720559380763707236715554150548414539,51428221532992371474021402445067291011623064755699622645506127,24340010744287881575528233358893137,20528274684314352480884928457842771,3763492480381246631096749006932,301049243176385011509764182,51428172493134332970135985105194913924663153557159482554753304,1350403942564537838235371818387785034735897,168167626293144642125350187736642232602,276877220794718876200476955,3723878398533656513543022616860,1897368295128907773841216187465234412243245684983747974841465390855611742948335909,3723878398533818643129607954726,425574947808184233476792615,37783526051396674101545,23319422840687685443883,31731822944967077962029,379619974628471217819820334,5709649624617486269012535774159800679548330287,421300392532778585186491880754823971288333250583783705769610748208,3451292824065682550953985756663326434602814289121043893429838166270257,3451292815628522169847740639611747941405048269500526004489043498148149,696967412583883564673603673563081403015478,1897358345350518378862136487640985415237914625282465952123529643187171680030990648,1372170053591287854978164424986001782645052,152214456206952561939174475619861995841,231605383173952464286009421299005383133155049089954257629610808051640289141059,276871612317917347922944325,2476164204180808097878546817350,1897368294907930570982911534027875121799240178861461859109515169594209304922988878,309522645521136743473455439,15543011306906035562374902587701772377885078461712923854643646290848589235576957051234,3723878398533656460770491015523,187009079664240866114691959967164009415593429880508248911803088506000710321590944445702506,308310325320554328553398636,18499776098214308457709715590521197,28272950374827477219145730774040796403143740802390746549847494117022409071,28272990844359930548219092293401388715719233454849147155612220773484110237,3437809550482338653506822246139432825562087208691113074775439059329452,11285538356791663471934024223290819878289678768,19797969280834093634738913020617137,1742397268800961880795290154765299259187640,4697651889327233722956566359708815212394246900218652328279093624172382422134408570295006778242921704406688196,696978714916436845672630346131976739398085,11374757677786755202008910901901701267931210190,7356864657108652269365480748969000631875487073963955331537,231612341010509435279226102117222206808526524653126190380012646921488571310558,162184964348592895055781212849294811619,231612340606090489217278650724710987068571514630501773069664162140292706640361,55319334010872518631777504473447165703410306467769051031968754298633552530695880838540221038863396944341877137914,1121973664197221796959767873321626731123313822362206763529773486164189745006254635979065886151575135045871292963710025243472052108982643587228159]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 152776733018541894807953050015543764693273230084952013168120086279878926759019548333549000678918474199649387112957755994205643973542645464811594380838119164584797667167817688612417848267381531081721472453021373550836382798903037653451866570137533801517890561487275704315022958283386432494865762696166229633146136998880160538267778573648929397822424917122827259562654118178873434015939735689710936804057313947401304043947653451962509164915440747011734299503107385584701125141426296030795830522339927293639960890375497999458874353510216957267179697606925434510628339501807819138449781525971951990860391900776081589701561451625719538098360431662352557251389526200755792282961151328858848215198515872849500104671831012588902286070261607292354429803127395509748614415595039878003362194768720182131019003776655155298158727262364034394311807706866188690064571542486351620301460721986573453614974086798860680947801365319382073149313004968386415367977342182443268381772227615860102489691325039379767850381808676967831770722691931655972276257039923128040131326760679151266461519509698123197229947094797236299114105177299947433063597916865716360606492128138999644181097913709454717234173343328223943114801851757161937356591393018046306127559010201023211384340329252222253576749773916423750667954624003913779759599905063012677930904020024760984127449182919660017039531442537683458537247464501814131735062262282845786979752310241316863642965717906804560004802903992963119751984463355837942786301630787605257290219822968445897476641650453290467401911834484690946967436499496379865729407698258917305321593753559595892074294682650974102144863012757614746958773980961026178602193852143508307424204982180292902095974539165829498140376194277590853354351632417962495412965705010823640456081561894075361422599951653198556688853748198684647610224360312599868604004016699393259746652393799066823297640228590164071677823202965822920388713821111714562599369041317141903025255470097484025259215976090073495807846822010662328454614737062128447767032056534499965791808094847240304907305288757593963827309548633553208219187874134539715002271038028550436839488241747780074547334023496131267013665818756160656828316718874488034672949618313387768857520078753611976556449625572699356505302603105214315050226809413535670000972296884285095671376986553671287900460035511034998212952301535809893389101188963413378021733954045234362081027698340700599416511921423780000753336186063992681181137035536632226254402247090264765266246563850017527629076470838047092433781847889604258979016078559634429541560769754274970390007446046875521730300312093434775118857748615806254486192607601320242437086881159013086627528997367144599908671112502003557054775292908663511481541815882192179623297710424225740073171937958707267323039726843198044014698672183374394110662444396903941218237641795206505128324313637742733708024385475890790455617543302323242308068081864869127750383244508566061402917670957966242329965133099454138030255871834821591614105412439830290059002495805874277771122421834735217170515076994698597337967070097969818305845724638647417281100666899878836391767527462237767890)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451292815628522169847741487143519966879438359662692853501694653145839,11240882419886666800483721440231796946107245310,91354825546755280050629423122611696372156126012193,3723869934872039289680519537443,1897368297558214649773544471492813830410496352201578370220553739516859509503861552,28272990780186056379796895376856375190577514298603695253189439702852084659,6179704517927900494344754926570709993072611790208325559231,231612340997050859330659381521226729214964548631288123948684207409149604963264,231612341010530831056904338301108293668776524013761011761947823643175687201743,1306833175656438545053828781423706558997461,1897368297558322487911494640642268475764791323982240088610463630185638474925646833,168167626293144642125332160143993218034,33650734734779392107507,151544324422982011131659122575515362292,159519692397690298033558160666728604661,139936807325416752091146892256821084749440202024892954250821177402506798961574607855220395201907211505799907066360521959483508206692652196863]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 586181820328789730568852351532184179957468181835220868006638797354109240876650455047710866504971958639806391327228831209922878883966706309880626969780409112734426036146354690946072999082410968511547932064821794720536069964163899979871074365719581470400793913339806728818281122924442387637748891336541032310675495247612936684303059673021836584020065274825223922770555653367442472571581905421730129791290737582021676747281317674512065314845569993797917414192531253689247545320986861626599838619307698717750530855976040879591077163510451381162729934600637518988177118386571415884439363347309514237729156852435910125435011143369190899634058284730293570511586283871527121112191429739678151916687963489697265333856883502577043466548244180043793190305742138103267066825013288889160567047055802793670373696647695427524554253837785794419528557737206989255363736418926059799434649557882306423736654749160208825961316111049148992035770802181846858094514515966777922863209970026424849638879264616352084669688681312508609264336982564722325171239933174933516926921113327110206546094205812487837761931062832807754321726283203147324368200828663181605042360764359281545447948513848082075372494224463161408319752015149322578592890401409053462138400673540513692007812021980888706201360102329825986235293923013418592063931576433393837498407788251095947628720664634019036398124351396287283813559059966100038825750227748761478044045542620187545917026808380176434574526658921344959827438794222371271877246491381124396592031566940801561855319475977139877073201633901815629279780274003894658743840730205299403767820572370978284563387367235816930082476315914759223628558750356779446744236391617195416441241351351027980986860808159572182603025020061935532209501882613470402128607426123607671649588810259448029309839117581921753341623073022154278274817776112593402611926001806484595036831793477045265837401968165171163312255425360125496605374640367998605861520462251184264796263063687547968336313008026053991885964053426393881174433300554186072320769737463062879721718582925963158374629565638500337345301029369172298542953958529987166445561825329131856607172598819495561049670842216061927680502546760275684954260564153904743771374853250716954414921437503616054636137016502411691162182237630569655166420022341943127716592869153571941307162334511340258118671848667757705707394976773545184562233182299284891166499951824652962140929903710072398579690810600811362216078972698903655435859460846766018623787375243677947555725572236299883723417188332737204229469747647619415033442971084962650407745085391733040850149050492827742849636421705652753680228129467433180931873083253241900993128066909161166013546477624600770143269693485450505198105051347392570678930385302007492155905143737385825750737847496391308360407688432340780152178983174444982238652)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [197400175209253154515704488907918058584,421300392532778585186491880754823971001131161469575481993013929057,11240904201946077245576854656297719891614704758,151545135966977138335905973701822424214,85080734143412216007620714575462933717,421300392532778585186491880754824214706959055346677919734205162741,1238086335986581322532868072708,51428270572848948387022934662454098018963976899687554065802565,276871612317904150830622022,3451269787604751581785884282413725957353474868082063575161934248322378,421300393734377810421932233752042101380088530210021660745763038714,37783526022810445784573,170160738040838450701053069829374879231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2791946351905449015939437479985266896864288416259444774356988084131420804665674378031003380747705643879257370828983027379608244012107260099399822445666115059310201771287272469629175879923635930490518425665223676722210503126438235954682109274324924169073200091717781842640981829593650872567546926002654239252572329611995603027602305277277052993281517541239017044624467748063069062254226236960883094121975245216602690952352077648356587698194439647179227140778172770206387644363807229303570695857877166027552251356788959005396877657343514419049438359791351792456672497089717330185408045929412705632634695384333439554774147416878562495109262824159878954474036406437405416826561383324381002572477888006166227354581270395396943340565485116727470023443890165097132809551377728662233352852411506343330775098325425141174567632796002610248722302382868051989435645686347378772297196281698303970980834572633328308880509041276691272329992465025404410883240645250010539651032454488961431878479042751989831572385020669431702497856348867114988486103507687292022088409276859827699950814571162654380150655106360723099945220914590283247212947919630405576189928614944549937675944547853750140732806685193108650233512244652550821319498608974903991575828730493120779881095739636091462889148076751456837725392619071402114513820436805868921317578591820631483900302469043495811840615404748114508863202723221003696428676129154206481060077676077215141946856645175118731094629841149171125157640862334360342042582369491370835686203838146718922217203536609190065777104987116669812046841001847452756441210076999778690902067817294608452143980148722307431842504414595938894901146752906053267437569000653536439601862984493820173138087184251203844276008420592675370047236368500286095424164253411108316474666428803155230728597526703446607266174235391717559745406586496763845805767084785371882568148393560516502357665855362781383020421550122150928432519965259138850523043454256764988009579455044394671989183118961604349310132482642047007677638295470207807591213200281925203549925738159514478483703308165799750587965594011622496258991779675188943366282835084223791012132065242372563599176843301588650303792748045613690133417751162349023344186921039174688196749881679081525434521096773591829021080613070759480827348670589778811189407538368877243426661101255986334831243099493758088187104370717799052169879414816437986609833710880632967695807235797157593020669412459331877580966617801182792881935672317738620496576171082182998586413798709843939910348092212924521328330169172609910211984961029450813440865464636062892749047745271550696859740358690416003400061566361242654748738162497267925347848270637856437755344356812691929132780102126697612322962130359637312539706440546155585246327321908294875808791847593269130175370418803003994138977410274564336836657497883754168574288437400771202557146832135506518748054972)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8632032662754649350381294218427709128236454945994914571808,11151712103540825691087999020226725076443997732,31140950614475461436965,10973240797101630572086985925557503430237103682,421300393734377810421932233752043318324664749310247097580840199778,51428270719528541311271024627934797075742477249216819326002788,2476177509301538271429877999206,20284846164661863190820631143327336,309522645521136743473456745,20446927153929782092425736781866602,3451278015931056282727606789264668198998580358007219633196561633027697,1306833177116772006283714863721188244235893,19472975300166533287449279930705528,696982703249649497591336151901919766652537,421300392532784571862752219766362405891018996360910019306973996669,28272249347095908731841312039084006209222910783507696398772098420081337986,2416686261453242204630790317699,3723878399419406447471489754756,291385954213817473924834950,301050276248127125394171527,25962752060549764190501019967268488,37783526022810445784714,421299992220599980355499118698270044967229015750860870350256645774,10973268019690984247164062995526097971694020239,2505867516734332337680407635600,15543189212410634680977798786777429971364400833453376466696611209613949069443818497681,37783417923224175552147,10304662507381364878620179015968406,84415795537810231953065727845861959319,127326405927638337685378367155589854472816756413045885902273588052403394330851848753456808,287759176754980183470483113,231610794776716212185749053978796079699102426706587502092877759157012838393514,231610794695811689414873901542558091683690044465980762896492965185263173019307,46773717442720456406283881599269435939670615860925,421299990798273507115183328829991248284196498300234571574552733374,421299990798267520438967607647722914194191708386080762380514404031,1355848463355920025909220346250006740281025,231611788816848888206940892561828526219650926102240558649444616176327455581890,231605383173952464286083073874975862829691000966055232284981059075668374890190,2416744296976998177241828533967,167502525477800362327216089487285266129,3723869934872201469844639753938,3451292825270248518110915546021274204071400195467811381696759826654939,231611678321574938978628374631908579303982176010643244395532269523274702956253,421299990798267520438922995264301940712692570862746431926047778526,421297379523945599579725239571913147304175243445025059815455369088,573441372788373220366231037942428962356272249184781160076512927538632301127254548134406121759857458456455,33502710378242754946952,20771574408631188199626007185172371,200734199076580212396583006721636804561,6277859073851518637521905587843918471614440430100082305017,85080895838114635156693484116245719037,421287737797597336404863442417772367630482896763397719387143383038,28272208907175506246838645976395774497028784323971554630989635208010967039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1831794522167179397370947241182686003428005830337291065804435659035451310160545554721942377438244140777966967239497405756844876461382697162895335516946551720973242350190310094731708003529112827984301939615915691337450109688928869600060759311221832552690649063495040457572833539243912818382086670081303367115928666073810236514283651603441166608343176446982381789534479597296053778423570751360804135075587970545955436487037633216229716815974729637608665628755933545030887603166608150239702432996648986982962369917981933724606486296575762597167045036858705200278172228470061819479478249325270366818205043629793402802227946189746575829697674139483108058739507125946118765673811884297624174846092704437318835508962781304503293345151488975460445558738572669558479894542445344747446388686607432355604927442144524495136546915451814296060252256858552391049085164896754967540851568584290175156231573094241154355764707081725691345081316723038001547619659746414847714681627875229127111039002076849050996117888610550655605126715464147662677615474301479849752880066295488426346254710713385644259006622754262609828805458862230687029287556892754721984693021063869601336356596189422810028627337366875058875927388779723209895913670886206821466961636383757788325719437127612497678401629009666903121493556349579742578163054439172363855118479572888388852876870903224281897174345389152753239674914621205611026398604972060339025157508726006495622333677438268368910026800840190205145599725244039409309295512661262576507449577828845014805459121546816542779831392692464390989011640432630455816689626528504133281234997320605901744245759348348208639387784699147681154676984870295004915815064732879376356016643522877262853086139174140103684159575817419068024220409062702289713475987334348495792819179571105080888257089105247025329737978697549095564826318445653022153298396551575633159666237751207930812357472889892698971875032474657528300593455133560253063099340766680335885773254666103776352993136764502940899528213003028525745478560791398840711676469080696940773342101873294841895078429832176542189311242161040975564408706880659942524056831097675136885273082088321215010295852781771715996055781994889998787410445394515588603366733094120227524216648572090229917667557904390426359709550193891046690612613024809571196925293020154100516992135877943436963327025065108249219370875937658769226434792435747436894131729853409580120046801324058232881314203812339889563999499397436042931944653351573375232937422749229665674956426145648724761543789889702145599608885038138718015569941204387768566846084017447218759111857461629807375354493258036688070082205830112508255758974877187514374165528607951127376264957216846344487936971080306859600268212431158335260995568527592450295031479177239148996926604818288166191388480527641604470424713222799507479767065378275170777545782307541232455045816697617785679155596083005765270159395090338684255414659476251386601287721476390473749997013882785908942747276895363631185301706147877561231639312473062281730836214758795628082085738610781021129820240204027973)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [276871021986040802896422950,30832986472322295404128696368670870,766317930897634753645608075864264354957751685591836875,37634745028553745443020,25962682755250377431154673724074189,1897311298961018587430989252859202839029014205916525263735736273373161857557113038,257528208872237526721669327,212686865038518680231740483573186865360,459410260233473144847771857,25962722369331634563323470496049362,766317930897634753645608075881191235019849748712434088,309522350517454505678580137,30107896884559181425066,290170534095339431124183467,33650104151658129172908,275659882268902548737272237,217631442927400348351375790,34535439787401395218863,166172485690399667443894345171471870384,166172891338591740477356867312026036657,5284570834499322997091139552698735629809011073616380464293039676762546,5351970701167199596577807090416284706493103934672731895495798702385587,5244130914498597037399139030068206183798555356982569605571384261388724,5459810487835802155756475150764363229187652512362894185420213143382453,166172485670591416561054809473175431606,34535493830598265842103,2099763938070932333387689929144,231605383173952464286009409320903026686302256785312924065230668666083184912825,231605383173952464286009421299005383116819501635755542473958795979983892163002,304684728561435151879809467,35422018535405177448892,1361294976367178526699416910607175887792579,645089213195718139293351996179045120074585539859105285059566807492,151546921036939606610116493107076180421,127329077438297772014430432361548469796846353897158852038953402216902309533899837043288518,34978161645170424457671,34977837320018503051720,165507384894864844945265943636241459657,1897311298961018587430989081177791144123879025161062104196491866869492701352339914,11240904201946077245576854656297662713785919947,10973240797101630572086985925539460442811181516,1355848463355920025909220346241205811980749,167502525477800362327216087286110661070,30506011848043778176258150432549327,168830536261553556796081254883458492881,3763492480381300654498920671708,573441372788373224842140165630508741754712482506168720980618284714761758091430340172841594872657838254557,3451291170123964848641699332141668308219160498857342422894822506277370,1882536956050637677438814619225976372122711460145559988055898719829343821580118527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 38250287724236294603627983335958247802655160476585186468651207675140397438535544868426482116608540600308085792251677151034204572050552877499059440094777328890080365212361062785761799824154791933331796564015457820279403316841234630512972039622752075280031339174043787804449843367704683293959696935997561728046335208559450942614094866451774449507845536535317434291584408337204759159743898578075446855066517600282080097797090949265257637951721719068662507804021915867637076172419488974074436717009957142574428494070263340349326022688291095459015704182511864903524275796421843920338804164810720736767250183971490512851295896666942139405403361851290493721736394642688006060335419521793425518020294586714513220344105161905560153607682310379353766831590997476318962011787541805473428704124342518884421141965669691923673840307731771046778892256275917572372074427877516645243839025528729973787139988781570904774562140925155841907070526638286540001292303358249292629476889284588959918169280899940684684218837416551470204826653911419631109032600049544868811762263186559192184640707908004804384944789000771566391317129557644196207551937269480245757617313044074853584310072321476072582049974657087918900634932015803829214777418636384761894502473059792806581799096854781641019920590875312940190458570501825680452094610943008422971798787265511311331672971336578533509964798043730530792994047049023207435302417177982268990320382569198249532241053564002047764373639191782033602793843551310271526158352343688194680407755977887706808056753220950245945047580003393978857243489855182700696700741302135749424555874213908332015691594568243511899487832368867352313004762880103428972943652479871353337164684696339723780211634260972680791851924080049954580400162856531991419926866175938409922835854602494295088598962526231814476373842501376786697860208187477274003660752933966160336394243580469338067569225312244133962247349253587786018527143373885605008041292916540604925345355446383055042412430749379680314695198573851318954368342966408690843483599832771830600045111628591268027957591911723829269967137857720000356000001813858906787139985604527316935392693041525552665811430227076911649985986977170886132046697500790374799788576911786839931360705770777608873781537349442762344535820680075441832941076919197308988497162142013941562943551430268797322465734247649888681712962934674331205047345392179849478852355222231281014389200493751618307343570678888326849942728242755786653846663897073770297923271879261809195567101570326007782397212308424153019247065109041875558129747432566502866610924249902070177368342246024862136973846868875688108555177911614606105205200341846766416602987814842717956530852407384585233050386276122219443553876236420019711013303879721884308073889474496510775099444150746287784472758222233024225888074961149878475826831945691428321254826314591037348782374814747989046071765081543686689569849587444411590215037421327569820017461218407353932544756307031954409507490183291438762947704124343217205004617597)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421300191665523052812707437996934519026740942210136089102616799788,15543233674762987713670704037235039293102582819574466431186033135165535540259010292269,25962752094399687247816815367072302,28272977334774144369785525441055883422774414459342209718986059619018648111,645089213195718139293351996179044876685663042484142509917503138352,653316735982324169504126842091831629210576721812310409234246183473,640152699523754521166887088631372825170714834887241770327457311282,666480772440893817841366595552290433250438608737379048141035055667,651671231425002963461971872909274603263766561333814239840388950580,640152699523754521166887088631373149728887410274379180796948687413,646734717753039345335506965361602551748818353736913500250343123510,646734717753039345335506965364262224843441281350408675089038879287,28272141500726619175538257973743045249792755935426516685835064490972850744,28272141500726619175538259435913743056252380570763685655233614859757070905,51426725805370768604076620552703974925563747256475039789034043,78746241845180436925458007346074843759102761462995947464075836,1556482494999211610775207197904731878111922131509776510974691293150329603409505194647546145341,1897311298961018587431592541186796154583334218054849393392001794458334783207287358,231605383173952464286009409323460833022934451313606213889254628006226717223487,2786652440789950879137098192679345748060843793757220395871660639194500339723971137,1897311298961018587430989252859202839029014204586972709778245308551926892653881923,231605383173952464286009430280664230524528942729128847122554714511470891018821,28272963864676248741633647853491510267192517572968305284520114166761957959,34535439787402737396296,212688812456887237235283544189514459721,51428270572848948387022934661156023804330269992554929983498926,1897355626061905000292623357531098976556296772593223474362866042061729791231306420,691534195747508749200483786718525394955162,1897311298961018587431592541186796154583334218054849373575289169021508594208517019,51427510455060678906149188921030557250975195097950326916819870,3179184782133839126515875097503,30830530399284500837718460707810208,15543137322174362809323078079330678838936824477838865812462007596946643067382642158497,1862087915222774162026475924395,249913362270612562563849603344550374325,35340392586737810556514591713209208414729745842467765450906743110487681980,1747859068908331772090998267206645454908352,1897367392821941225779327310657213176543634855448666400059946966020504376379878355,231612009632321684988022423555521954713927800319534684627088584275071230454749,8544983083298916925697416428987202257046011874740519650638599699038525831146088227790904192052219,1897365582907979243422281452809802607317077366538242021971976682200395755190922236,2446396823281625140748134198271]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 212034422414333900708998754391537955670760933573432598504998900151425524232433108973525832012532696741273847075548579138536385020122460997550350526861545267341454081642489751997951769854007647483855547313937887946742857891169469784933707992830324409838602079572336727525265327255946166778802414278877695449359914335640333537506479562094048968947114883373727081315790889586801969767129015566622215201696250747056013248867051222582406206549144045766563033064841070356226473577334595040317638467385377241758304537477460603216853214309172376598858071370827024002344627119025109616911178879454883866008878039770025270438602645155150095792391892352733681635569777688925460464884668376542564554549580726468397226369186570243493128957468573699480304758435123641408042990053504764037409424112905649929555556447952799166581070845522429826720069416520227264396253921247394742125417217548740039883584572105963060025142719234555551561389558807401750130029127384150860895656555038713688207456179386476167693452842879845174328291014570830701420502267355776870075883733380616839752732767421326162906980040333164635717238999500677790885897639354239937187467895933634117664944636809056454838302442719383129578402703259393280498200015215736474104492350665107645044004479406762956228100615638221533994815626205660941975608849620962923635101201514133367257976756474925119880719838538697612954424644197142673552923487326679466170336603477004450773577396330323168523840403110199071827616165560971076962818964162471631026957963531373498179112334027620084617523706099224980085291013569593976017926759972808256327444647367293913758455789882098310099498116434255585052512226187919353850444728780496409339302676226217498729878392754142784492025729954559257133262165127140821931031617134137622602209373380575356535987519964454781610797202482334835915209379955446251684452253478072432232992260663843729217261266144676583493769749609694823697883338554046578491274663868237547777666026851791490859852318710429608510796951411837912917722263058345687241379193925394674790521096721035528431496438907934330659853535256646494230188046153038874748665600058181418641612082071735621919246375073737219166340470711223369832452879321439991398804541270759981529000648002855208143319344147689123673047268137684662983481281430563858545898610284035367172635148872426580429941660449072615593340024900592744650619536106976650630807079214050310375150199479007493659485368340428161974195247028391851286169079295725178632513405712000248919494097279416674297195648604044431936926898396361663040162896561284857276568176090517372273857775314621277979569099156983585273725148620537632984264432441423650128656830541047057216810570297051537668042184572367433934451239485094987150095381880419324476911835095412347458347976040721235704467460711983644173294130734658691897624228478572978851399716125614907139745888869775601873183812116560188868606907018508878977886957597980015209734748451096249651786938036882086048492950304921214994247939945856)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [229722915021074664740662280,12683955004161013075395652936917766688018715207705327178432363332567430478542423454043050018253837,421299789931011988065138552512393446792058530156036215885490203756,231612230569114241369547322560468401003291158245645143938576205094702130572397,127330170026478197785014459876301276625949538372750943051154409306039498344095670403509408,127330170322924039188212503567933868714230739021720897697429824948138867335944844795096228,421299789931011988065138552508405519188007571488769736756194880842,1897365579153186584665589467544034157281025409138988250194879833647510050864803171,1897365579153186584665589443018116999843419435139238769224877814440489790164872577,15543233681999330224535416221354655203164329070682047248448200834677395033267089878402,28272950338619747529411158606679952772354107664618691135737314425277689285,573444106851726224259204886800726903286066119606062433751804844029672225872094167437064751341090844356039,1897367386195968165218519975976476234138654896545978377302745577988720475193126344,257528799204083276832157129,22828256794951277601891108394429200368114878460486705033164498524002069073737445846475,57123455030340082777111285078087789269253303006858859314671362167274061798622146018875264100240960169433296186837,2582560203310074063939928162603877735773577292800725592805353443051955745320513356407875842455653924229292538974685801968,315253931068124276751124812023220790669708314612293922317677972266667571475721385835720154400235802700389575497264639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 11318245822527967847243190737608644323429046268911212842852480178852978747790636621221924662923577721770918709534317927596953741362679959220514386794861366363690791465043988583662149426370265601232753629732176256276919653574644672382157344663810658246535848109050168258508916570003773763561688553500575544208716623508118826126969238390564680309386962314688240630454346299563637687032354187640708003495014993858531951830859383320206576445209106048080234310830249789332641327792673629472522935654629269684028925543675356918193172387442963109582307915021575539814714925617085491807078520068556079188766988804008060956073956083229765356368282059230616094442081639953029708324544096048787723470116533825227897278641362371124910957437542511213320500400999379483842698416280233005730056409164922092814054473396379531376633286962046360656707893259205316127921729630842740109546167223163943732055576370779409402033771381437283759983068963873795157024427661760098640197969913325564891838656365929426430515885364048599617607141253803684077333832768818671577790928387393636559008799927483327616927285163813029052392995994685697895907144277593366203200533348092842241805702876923913412684160679380355079798351508719457003563709804485930067025143992495351098959517687290071923405644609300631746614365553112049813496401961955711333836389613444942447710348319634071218409210041089264054636681508612876637335013739485371804628887354840528002912241836220640668712990657224124185107913864575342995988379476392362479951973235298882722347749110218366349394985126663306157404261102195690047151178413651323062253481224168813569671157289021017277457313219724238396133765788104687000221198609515708949112121584248722330342692391153744014709470013137315914438577177267097438163098783585671986286486007958290530378738571610475154118130240267512462862895650933873136397276249447529565872532940989598822093458460136355427629152222295198506258647536896713058899798894601945994985179812791878598298835503298329130485658306096591243119118620132283789833769019337757858601203410387861083708502416987477256460197128013312967634452299540945624449803270232045730159795275457654624004263811507109241533873672387226792241838165137195992969202287226983446216354618238481359023901242574287442179679894288628287127896942027814024713136111506587683378194867508012749293349292874449873958558286723519779860261995425591378207026977440961443854717903973983130577949788238721725600228981359963009027194015384871607252082563752536035123116195152346029272852511979300570882173756010072644074586858403961747085846038485592372827277119877187565465730538556696002803730344019077346882697272096871628057002429044512633165452481984323664901299536870698708932994105924205190236999999964476622654075886770894454126732490994186871491672808964279732704290135282857303673740275036220579835885119245168625)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277676489913423901881439791254928566712091331514191490882,196735561181635623213185189871042637637,11329998273769373285873456409504253581789671241,2047307549851606683903408654016720378572618,421300191665523052812707437996932328476918444493829179315055243083,3451222058932557357987927708159158921918925680719848998350552606617434,162184314865784846490311425783475122020,2535607095586705468466754137959,1897311298961018587430989228324306946550112885840096081291529460952697090146742140,3451243450491802533666476302763044201612289676668374832666619883204529,651671231425002963461971872909275171359419274513438516956537728947,51427216215916832655488367500211513067711039910879747761942514,1257898209957242648199701639163,28272141500726619175538259436003011375914223424422994331592509384320528380,8544983063403801774119636625656474680641992632875923903405807890663381499562080345461352418947071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29145832112894340064631203556191738004424502901556170504181113456402521149275348273496687726162749316058236378250997662234212693080487179828000570447972916551981059295491335614365438627775588658778262253271706964097293774302702069618658628295495399017066995911912114249362611153189880885060675832910590017713052158884992449875258738012391942016051379827511857606434011630025014165918030209463464359239132543365324747140063583056246301702434038028564425873265905785217060873358689002199890625334539446519857700849609565986370649448375089795829321776080284514383415930166992585249363237259698503029141591760915542225116030664902906548363624548854407083904065849948351764584664453282108108297700272018254625344397256105653159345005530816032324545400847712014806544227138255931535107812778714322069336618108470589192230237201399582137329584857763845848279294789600776880523986129641645976851893067707554641956802203871196240543034289079159737570617049265868639872674032974317189761775048461411778430570658429636596524247868678999706644423571560463854611211938647851003197000983490382517544063186492494438110918104129050956468550170102886615206111240798437172636984577448629299500812847316878050162086276029641950727455028837932669255723538256204713483294560478723282923093734931272040816119640247118388480015621503466081579700726248096242630521269866299185465782600314353391859065876591786163544074418143165178522276838716721395999584790955250097487221370024467799542672653884802132170671376620801160352015622959383698110402293406197329934568923953768917024392758845384476421134999795028513336881639620192242085996942534591104451287871503407958316160379837040356013555498215230017941449202426406727461948827142737494963817270699378505149282096563732399947472801855415401981751879465796374975576181941039921572000833164021466869752475919398850478797717865722217381749735274344653662585931344310336168660117759428685485736043283549236586694448359867244408541797626699104268267981415096515080748196176853945620602995637849021440367283888435284760726268992045586663861748009271982600775278420338111528136104373695723775844694467778485314498777973158872511932279268378342439003223772847523047064385930065159369158269718074933294274915399349848949026317756098913667996890699284975612115994842357132350394899134231021841992025027710957231073869741787063717121217325036600115045530874465162314044585174570779150939190443882297707562709438303051832332430746271691007372771002240713469799043429961377791553094070680476442234647213887399423702428819497126304031891515319049174285678366033229727238629282716422589975128139505789492808017311185948804323226898695266386113066891967947337556260278955560566886382676397658722464743801891427808942937850038425899957830590095156375772489457733701590448557234931059251704960985949430220)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421291755240790693113760717472036104453278324334797164394388041741,245252951054120384636087392799660191759,1219691643706667359883370255969725751144469,421294366515112613972958533052129419142109480371401936914739015706,51428197013062986824357732795884722697031519841173535030423677,2505880815361123995161929887873,295012731564574978445979839,37340443892466804994241,421300193161361421894398451811582944261601724940908996013105000666,28272977366032101530220401000933521214259689584357744221325625953243410665,309522350427393520863949041,421300191665523052812707301864046977905524806159339714401344073971,3451282949229895757889055804952619174554331913733358126148697260470517,2535592584787070889605378650359,603951599262687988239477766615111438619267221230440423803279290616,33059411797997385593090,421299188530733867969608930176254425294457695432366241488934187277,19797889998264751588655474400473358,36749175161640532422928,2436561008569273250905637695762,309521760167592153471824148,421295371390864625918012821323579422790390468872674916429491777813,421295371390864625918012821323579422651741184472712325640789864726,421295371390864625918012821323579990786991053947994166745264730391,421295371390864625918012821323579422691355265729844494437561839896,421295371390864625918012821323579422750776387615542747632719802649,421295371390864625918012821323581369990844102261582995158352179482,34093528557769791254815,32322316867520503623968,36749301304219056386337,305885979634685230510649634,421297581347601070650407817981046278075699280682691413933007221027,31879811257309774590244,37783489987423336542501,302267762221753456221335846,276876482852898336198144295,284125610047548080298373416,280504588657459513487667497,309522350535453520957976874,3644641772358171363414600102187,3644649025913053013596536549676,1257893372483076767402978750765,2337507670063300966395765469486,421300393709747133558461370363924911440256198738037657578842796335,3486192698523052831414101717296,421300193161406319224697257149230161489373330098121952858404204849,9817855003816565987177447614853426,30831778362528642248748757804822835,20203538195173783657722684865163572,24096701071719736882810317157216565,28272909951364128293289596512639524028099871209929292311459252142198403382,85080896313541645765783302704748048695,85080409535713576567628167586161635640,28272896474673568226095426630571268413035845952512717016914308186569093433,165507384894864844945265943631678058810,10973240797101630611707111811769702385456689467,15542774161088664268234663758506285288179514390125108932963186713324532592352684847421,156867727846904408840717657774124085567,1328619227943772031500840053561825533800773,29856974740725743986933940524134734,421287737797597336404863458757973255738397952085041029139072463183,231612120100754164279045939590923077892310471344307245938358352848414518980950,30505942512520507894598563736072535,28272141500726619175613106590344468949816746171871234276437481899963625816,3451289534462001131231204975913285552421102965304971408825355684720987,28272923439556749048698839424051333767046015215889438010834503085100806496,231612340916116711049558884678792670941076261877613560064731394374982253326812,3451282942601178242611487709796656585959561388808231094780512309260766,3451282942601178242611487709796652597139650112802406400412814809149920,28272748148895181748689032574770963542599104827540317671268076504390480353,70000468035449591316523826986212031441642621267255824017739212473795804794389739188373536626376094193,2582545428309265674353406974956414225634567911133361775789379465140384196932037751872298881722453609072766294414141829631]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 223533774618559304319423263107947097673222121286640216110046064839421298628088194012833419547151355092226640406449789057545094436010452117839657943763125325428183976186469979379690471823806594315635889800082782334405998658724370178682656535337926179688637431253530866147103428974501970905759188512840934304079644955234863916926943301801382312640047409774694087037789606582443804102726828342274060755676688517934762549966344128051074555193927186013036604639328371464528911226205602724134951843021638957578738024609011259213585868339564284437554328822392725349034731460014291030145711061774520159857470891673732780014574981681308614025476056565223692498261756031446588038204287671254767915639340004705789863561270738504704799666931987729844849915409851082573849057734500279109735811772747321740353496461111434304258170480335818706445366382992121446323959138768429463177783800881874853581674676781204790503170299562926621748195484811350156689580187153123380066656170033975937556763224665844756147608396203573028368832881529619551307271238638060956903272431779946938845917802772827618730699199320146020858985486163156069014601002783979694505595919966807098853668944688284846936960052131088854241752511078048906554007459262263407808875618213217388821586427523800104963314416476636479887063877738784775570166416752178279783530029987129815237019339421545718439424377057860614420855284067917925180112959940281836446492320227579116085891618034793150414805216291901132332051870630734332995278544258660475106782082359636558887494515544357371497008831013834331795582083067768138443618532227697354292934145492628643769676073781582691859263894840814983572013115062801265906596961412920221259279729279224353379017063420902122428820213018062445052098517438389905633945355638521212132453232859187396952588107037562639219473569048404475251635371222049516424715805267474245782625040482770786130826959468775263327687240807477529411746118096687472534902426223739367119291420283291434107031215041427537169276917178789868119804690343729442214458828788282574956859830932028270495457109851515310008499658570504973722473494952334334723464164780422651347557380212221303147232928257384650422979352455475239406915739076592856805735235054102308844755379052406728605446950409867811703032763844900661725258018955151919907959747705242096392219399395428747588520155284411626123491546860388260787793701591494129097135915071325017649878150523205079576466812690090044046742291208330827790841073922792305226150927524543141984619335514728515149919663118722420555804262606574148651634508992483764444420866719722182463697559579789898339320657838326945512052786330328192048333833736600307811298043816606607945913629878674555876790817754795300425859817964570414671092004076506617952389124944940412819641946970137797273976249744866228611799917801696801696497765784899829491630113560674298861672880070505916253508553702725542598493212792703284321792798662006626797294217158286931496928979671875313614084455784135323884011161426901820064965193705582416521488966478863093372824232630853990187392098206319923721359331757983667569266479773008851671324099390997246)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1238076662218841188254977274445,421299187329245390943785120824786693986773692606310698271680410202,231605383173952464286009427286778126277947749732482639369262075652293157368484,51426725805370768604109306935763228470517931733813198167388956,10304702164991035156711926851220253,3783299521305122719464814523167,20284846164661568042922043758981920,231612120114222626513715795895088773045063629478695552888578430748952636601121,231612120114214398187337568092113589319501128793417313213459266828464787731234,212686865157380271538707378892490715939,2416750341606096287780224250668,252573928385564775880719306025218257709,231610242556107237178664869816288731464426659544466131284178365860258612425521,280504588423245939216593715,51427657640486404531007424477976003727152250846780994477798198,36454819997761696740153,11419359168845833832228054755657261268648506176,37192960009647294952258,421295169984134743468096369371377722461625831859553580997143343940,305892030851352330064147269,6277841117842580801457419299930709359412041632997111149383,421300193161250673684781804694734667567896458571728968864045642568,421294366515112613972958592939829314824663958539625449966646768457,28272950374826673553901314324104663462204410157268466449884287833289438033,51428246052920294532801184309576017329340135906790224159322962,421296174957978442649980493996265727685557609201985090845859033940,421299991999890700417128431834566352408728019362450104466923238231,11330085396688642234625762628115865353774740359,3451289536271081625961130217014521742480401654403736900776855881036680,3451289536271081625963687844879850822587258102860990396061253762986976,421296375187667937710802971391785933567358017477015048558841082849,6277841114919399115386846944700300210513132374828222690276,291385806531778500171707365,11329758659151022992179987726741554911688405996,8478204962463296326681906016085311551148654213686709769957655026088051323806900813022331738698751]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2919927381885642305408114201497099049860664150660703763045174052389669109824460367226160742853040681581954502285471716689645586538195802555533412779976016792440654082343687708583197941017674500512472356716512759835196042532195609629257921362102456429020103846587337250140522340224796242232566461784847178572996609353307744732260473422104086296126925212115265267662466456396467574780659847994624403162534884213576604084261451681183509913404331009693018723648068385015275494545486882375102656696013717120186209661093735222851383462176413134386273675995269095001313695467718261485964426688884317175874499841330044494907575041642587484441375662106447858013935399652247583639752373205601332351798886351840084368470962260212171842599443096386683778269109783763794735824083839576180860025322262989853357011116568691037946921422215816258319566714143970843859972757718631274590829746298259089170530710696098946385863313800955266716692581832674534400063393369034689561228228182929075890714641540305924115164828875656653658015275383769362130864020998228983224235792897101327352940453745330973366106800033186246957370893015975140837527473459311981796642945714706734312340538362391805356582893309333383011944280560829300830402482853223765133511816319650433186233925317792086773325622616708953308794839813395065763952769153650594597002949377208387867422305634037142370771073667004143836934451314262333197817008265470268535596594041861453023880453914784601202744518053446801123661217158062952116132261637978829852118614809425758882931631850273685400808795992932345672947805720327767935108514054176224305030095483253734176983992900972210252843530063755102205311286601776109012172574738387869255036495818342630804697007697671423423350775161610258637436059457695215445723380745262405037830231624201632382014859815640251131477529647664834330162172994035802550806087533849685448930691261700878088129128425931424293789509890794790641006295287817394070284303113040090492626514210881860558340463995505714029770868527861148148497995341980110952342452171557592942445410792919892222328412544461487208170600565597077633725704758197841747246515508722055109839167959526585818579943368862070270847105434221492664460254187292506720926126696702071937631638994818403006184553629005149439718697376098221230098406538657737800274889047426718382020242627975669577121617666556397624271789231293589150475384946452308498360945270862820476980780863578414368224656806675011229235206550334678006884861041448665982525019706569154022267849923663306440167967770758149138235075510411528554797851433439613487786078805363395420894413153445874281367211063885849812662944074340815019770466285932029895487069256051294107104766745325503444539783563143206956684252114493745416284861344838886730611322377816895835677711827699754725707535849453061426893454636619043618085027571058816335382559647553495227853126355345195737490005290581854494958717570702610030976635787237824922253432342583156064415084)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51427755732175102862546447021028531181384509226125869552940072,2416730997464690779610332050474,93547390327502673548767932423961468300124003939468,2080055731869835063316160683557780145878159,421299992073462461557731977121553041154540929220141888129010152592,421299991680996924964641818622752097898911356460607559065158989003,309522350283216752083875020,20771713123198322489190257431295193,15542774161088664268234663959422589657325684374868174960523155178840858725339183887578,421295371366377624896226076241359761676353029906143624651523142875,3451269786198582701378242521782882589368266860522824224979698049791196,10304662526724178028491842681877725,421299188530856596839076008765911339037592313754173172015180985569,421299991901787040558885515386220293498809008029856757848388580578,1897355630479575385575490877948540121403889557088267605714267802102364587942655207,51426725805370768604092973382637692248334108243454527743472872,15543100273229708497855277387884334691997845934711773930447129978058848267364291491050,5709682305021128614982271691762444252172268779,51428221532991640678579450578132953523172971731054783355434246,1897362868810382410797856727009333539594394918573167433357215931952482197720446221,3451289533056690559076484785153741994926268591373787177984649644127504,231611126074025770993189602912200944550851009232745543263009485088373852779797,2786652440789950879137098192679345748060909136613030590592934303041997138148898073,36749301304219056878874,231605383173952464286009409319441257434584453872285432167901840438889007297824,3451250036728808157997137489309922498493134361194224766175104212055329,421299188334685194986829220139336994976203126460477542976287847715,196739293224245370057611453910075356452,28272909865788852163473314261188455939369690910019338268876900729432749350,421299188261089483122590093939285751552607582106492959984051991847,231605383173952464286009424292160825595275519414808155330071762473071173088556,26043881732821378181807250561348910,3451289534462810363707493096659516874141089994395782774081653796943153,28272909954657347928665737272250879400140340646505447037992960166162511154,421299992196062099711747355132060589613668749402650449107934426420,304684727138066730312480054,32174923050122514117946,231611678348552993829870688748916218355454146751126478777740018713341914428731,421294166408043714268879951036553593788403044127305593148379411772,1897355630921327616376874822461653621735794208376284636163242851401315781790577995,421297581494720652073472202443081781754905224725366083659135628621,309522645683349901532935502,51428172570962218384315920491419916065482453523167103492732239,421299188261113437499979768179607601739602298393493308454032291152,28272734691963934294847304887185267660829813327376281692308815779264902483,28272977356166507182063048099625140712002298751466384814170757970632029524,421291956108046225487545181995371726830891090282422263613238457686,15416493386689754228425211498804567,31437053287174132053336,603951599262687988239477766615111114061094645843303013333787915609,51426725805370768604147420555511871613872305806400219731899738,284125167235591924536391003,15543159560588649398034319655461750952059184470662426052143508389478631958303856309598,3451258266662247107533546012550031054834557569452143099543644661527906,28272640323922272889317362853484149439598733245012687471735595296388724074,3451292825270248518110915501408893439200754543624104296225286417986923,249917580774117165003100735619352638846,51428270755432886481758575128981200445513103776437701215958426,51427902773919140573696912039679676440075224055216102907491769,4327492737457201632643635646570099052834097696020924133895909835453891,4327492737457201632643635646570099053320964676325280065669874223855085,290413121579003050185659705071224843824956331071283013320861406048986600486399]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 343031684090413388008166565816577555016244927229660494178539248883607710864833248917659387591958515138731818862839825596548685116424144646128449439268889503296090403907074229441537793621860401365763690113304395814875790992659756617959699735851714179808648423797452698190180959555979678625992885424745838070935407335765529826749928473620248541626250596543926111282515147966864096536637548755136182439550691693047220749397072333982650740290382882407534608184832140750704177759338651301840597424110698912646752329492350482651299331951076372604381277889102526245714233733025214518004439316665012093949383919624901867944524160244835742054915113156593143116588913620497789583038518836241563390783121989027614004931934817681463196061529538148951900986913521126954411233593384939034405347946138039174183596081419501578153602253682455666357260082953623844415198703856810367831467366428064328617753847965898937215652567517087973962463940517193671583502000453990485552015423007930495117326109077736630270480889845037149507983452006803995461864442958224053865930751174859614684492574984798892939912215279875793215815014166693046447743798108757251074858043815088280502674943916521906814178841923421390009265984130273955892057921392747439625165159060161268620402143067879693928741312987985376541898770864479911202199393085361206783165345877545018538321296722998288918572054706279658956292992706979577595245298818935506473501073503220129186795794468551038177301412143651780497394249853108084792437893748969372473701165870438540210719574377106171707525450141210117456621605464992973368265880699418400653616800405797343133230076451014824406447115015468772791369278046870880289535910334819148185430956696117198119930443742659480800442520368780658222231033839254802536252287890013641744123795056997362110649885293217612661789268259453003554329787637198902338206598177042181034274663877926694100057402812666601901999261994244653335395165981070685383151719357125560770734309137141002610819066316172764288201252407850586150312266239544414846503396275168209273993541468322119671788164523567897885487563465024901114882425193080135040182865294071384218017483581376373635122662086792038014016036383204062236950834840517114556091365216146222254025871181316606223347688570267005274351357891946719811497839967479651971068815931034445565413959311836713300167392103492996951042608611426633235514328220812068792442649734262815673644091810797334246076331187817339531844310388584838062281804017623213262873303328426819907392535561428062170794397322527402307657152994302974050801630001000609594574995794881861825912725081555663026729702428686212847515468861151238112927822913360647915041661943697792619277790893357081108641165995599068839412715819346636990327795142521031537683540209324744021770721664583472053361993704812870789400923510948173961077531241537127413551579318656018846135526414596143347350797353920618924581656051711058743196108561991922305687848773314058736057549794663748196390027646985312118889603684696910815695188776462199904308191377642720456232196842613502883083330390756)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451250038134927986581061688852606796396520448295028185386957818214008,6277820162831926339562611332938989054727434491377944016543,51428246052920294532801184309576017392206197114244195918198433,231605383173952464286009424292160825595275519090249987590387903521118380537509,3451291179967367622055811287040626024453445856334818054946755141613292,421295974360406206142807185443279429452115009763435461226422777588,421300193136730745030927582977618899019498387259204723041400436469,421295169984134743468140981761444349213543703307298067413331785465,421299992073462457173227065128844286543486431071292829161212524288,51426725805370768604076637168297865756647133367201590164600577,421291956108046225487545285445199198172453974587059431418631206658,51426725805370768604076637168053922228548644727010978041706243,291384920799777601788950276,28272963881132700679879574548428523552388143528547271293032837524854060805,92082364671494876976240320940938712678578795755273,51428123453277025261692532260652713758794709410557090409133838,15543174376547986092003918329560069885522759601878822232045541457386975106550264149783,231611346997303791012611333247092315229237573018427156843253687814146562635554,162181069680248259861680213201934825252,28272909954654535713513528281810244659412655515915887661154781610833262373,51426725805370768604087528862576456995724313843949316581799933,3451258266662247092560096184274189165346033678818043821065278543804414,2079974652694362566906809013118954735384575]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 930739358084903567504702052448689135025651706235367511595546171942146370126730896391536882863977220108355809133332369073244868463629812150688940434716600398610063620278952636708586308508459669890317732557716145939244989056903940336459542476691194471473706743705500155410056917330678397979530331950875642116227081496984886345294848353486238938854591421815631908452934935788256509224317831285718515998425713813902275581457814119505662013305793908957995625022152082945252783812884328887457979721751557430514504810844658604086976696859562977744278167739071062678227750944987744254437351691265122603308807264499032706281023688119004160196516788595179727957737590239881565163419516567422283573912092872036456891647815282941981598582975452285229426910392856965193216663468967830802399781308203356256609290428598732186349895893555864156421523887610953868785665577575549492902238901813434115732945409744582666760338569882147812743620997739614915791216135770239522909283528799921461165317183677353588380812527800987927847976737518580129495844640288353336666766611937979130841372480536458950630149078967934159919253797386545889995318860195475106340623460344502270644858091595608406317546392747951681292085381025218117911013179228543194916557730802240066285218535691956227361597992734794851723789872888951861849004373083677692486901816345637700663591786963317501471720754461173590630412407479600056048697741814912634316093808396999257748625989803016873409762629803761825401881845341425076179717107073399964488665550570629542730917452376718707898580094460780967013180081228799276818452084600324631661831122284451498732842537962065635239829932823675859374791187032891271209903375543422105426698473316594313064817702522960761403639256059509663955608840170814523516438031007296446611938869612709502620985602294387572462764474600399486193138038730752848380184464474072304382902400805843600872216671876599075892365548588756297417434264114115557305100891023458462483317161704437932122098011259102569941930295587413417710158557392368820741619146734848028579934645061511609918781851488885403814728539086960100392725815558878427309312588762341956987071569685543730845383729155138021076311612509092734105573056014224271978281215281563629387268567233760989882465295105561336707558230246735973878657255792229140862730849647747702649292059535586205917530698127004466096225011970892756597115902931103442093056353348535607559288011597741696069385925092271902062878013045176811828227531984032305771233512211495223059686036481266720854355635300015356314427752157325510620071083200128045773182190149710773856742764590199934550219449959150436362136831743937633247880901805702012363742981117468726512759726309221401474577947853284027743281624689993922727278407307271667972930661174620219119789621977290653886060691903268804929813995068823122834193800162693035553240579574363879623924909112110343888055287386765427281809543845605)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [253903155846479804792728539657283778561,3451266495993059614881831742512334848861491088346062295365895525939202,421300393685355912046343312419633639654953718867639444933633292292,421299991901804989991065983461643449495493194441091347325549197317,421300393685343939424930297662927715068804107077142423534241232902,421295974409556811660132276018952395103332789620462402514747045895,421299991901787031058946461326584562616268776755345815226461108232,28272963851510605271382131063682693112853076907330312103138216421503186954,51428221643739850295226567424300227143491985669254035532593163,275661652219459536560633868,11240729942145695721802961387562934192019781645,421296376094917270890376070937790198730120387932895328105472636942,37486108081297681332239,51428270572848948387028380508011019056535330381599526387365904,3451289535065412106359371623958239246676118121782875574611400983492625,421300393685227204904607148630191358698832450650806606415524706322,421300394028506206058566247447974012077098214394812283295082919955,28272963846570876889640447738656256419120856887097484763542897326264596500,421299992220546103559051343865120744263533086948043552640650360853,51428270683597158003670034891405095953385861468905945407862807,1219691645897167597077750661756028890036248,51428270572848948387022930673228300900247498953037747799898137,421300392532778585186536493121628783209214472165389222672948181018,51428270572848948387022926020930315653041943789713036818692124,421299991901754106350060670745643270004357344331479006378132944925,231611125979656081416623552883345340611102450325142463261017159864534017423391,1219691645897167597077750661756028890036256,3451289531248639973187942330326699858283399646634785902269525249669153,421299992195972298108838555726210531191454886952907130388448458786,1897351107351089551269919163323556511910581786686584376320861481101580216975669283,3451291176752682363919266579798531959116307061736402096519052327303205,421299992073378641150273954435895731312504958158656511313456314406,28272640300880387757757226574582457653711102237921842089969798979607509031,3451289536270713764175059985361043033089808294737768294025185008203819,421295974360472057022125027213838073036461851530298920357151553586,308308849310788272138172471,3451289536271081578061144625901435283051174515725300401748636385327161,231612120114222625308340608234492320568010041002592123311730121645853756012605,15543174375641593264689875752528435042607834654545317819920842564962111585754446477389,1350403942564537833399225727999505953962063,2582561437478980859128708028466845044886475499109564869609988049674256753067918300717043660095916945948177461205598648527,28272963851510605075222701832848919246307727540406150385972164485591251238,1043086765628434850979257813229275741994269719650719369616029042961574115868019014926594914601,6277865060162225144900258793872599434094126417627006810411,231612119844614931716526765225152770564089711417166641812237603963573839509804,231611788776469857700599241116177752783113154522623140118525650313816721766703,28272141500726619175538260166843032992913543668515947188612601271987124530,26043812393671330495384355800758588,421294969116879211094311926620132057439225732443009998936119097703,29856974740725743968921741038106997,309522645665364082809092471,51428197013062986824357718174133033456800333461819044987320715,6277847101230105622765201691845420137755378192886031890934,20284657932486665673483461647055354,3451289532052452373094179630834311320264237800006573246027571252869631]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 194758914359216240948699870147267784765642146401929048806672224725466911432185339621746402215818663928629470206669582011251118963288587075197882343661150564660327839180053881252837690578201733617632584593629018052740310592692760245193424676799468636829793888997565913143931209123426224055049346820516467919375827165092408203741109896850719379928541223579303700723081409776593038223556516588193059299193246083527143275537147182956495357485194224478736448522699879203424035550159872034740247976887093413043698969877245448264920634740206336651478436349717812140346540191878501377856903922323260842452695034695021224904747241687089166270324180683558069354993852949141073093408392582924772359825781055608605396449573840405475871341226329877991627254707855946886692873631700815306275549676875424457617620634579099853085918190175833114140120265076502474411022538727525019880002787071012795255716854975738773785660914921050430259433717366970183693633161696895874297388481221140433777899763250888130247745054410293801464933543317081436536339183067337976377272498550017219039932925953332075689042679215148563861624688555904247463928145355618892223617898532859069779502289107361443264162879246246054050678190545985907807135376539673286813979415236566477690000129543091224466772312161097369303471780688205263058374714947983052471714890526748357306589042658330358594115684274837162584826125764987861487509579797741057432828389270562256570060406087722284490155703894381671793862611535359261632673059421019684113474532914423075984183560238895354625404845841068344687324477371622108192618120280253584229390983437188807106695105114941260241075998036885464472106445503200024510714299920673789184880442528949701547995807994961423950196508882774294101850430821990173832633622707587975854567068025226961697225898270749470952184067160579164352980121086135567796160992665581559899894179840110785741424630556821755821414580426265995407568041616759996577657700043733588724027493442574217610204124479906830736373196466917030187194461127770857981075757716726835086546714300591358454894669112508460869275457188749700951051112987164333893970775217340994546335355952648950882453711666794683239803538761439605155270397533089377149853858771856575048762179747071741071331762420551144515261230492223679633990266694474143682882051709087395645399889349123111100952882080996986520263954485865663413986946723226971759031846915072816302721982761148796333377872267178729420806396096604021874614033323250314128538750242748258919059872479635753681242211484188454207903468165141972239117768685895485723794589334012136310712969546221357109533130015238061455082402836098069084064341362442569864088154192643103602299014748462625988137417558462082671275648291564696249180624732441385375870687657217302700019725649739294635957017027750850439041309561148133199800284265680381997002542083704560818345409278821753585965309777857883875840259934099868338657223825750706538550048632133260273456038176344973128226758940188880394022163839997463961475233131090192467407910288051082125760387869635968965338073917)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421299992196071072235495927469034409027189184224507556933432949255,51428221595849364643167540600601882545044823681168437964356114,6277862067006871891211082069040041177897965808934353549897,51427608534775294323036107237050463566204859421929093559401040,3451289532051594064842719562464198226956371347100094078584737707768489,1897366485656158757525399539845690875754361857148127547870248072410001325752761076,25962128096456232308585561372670710,421300392532778585186491875297675594382509540007665737134737636191,3451292827882430089364954272209685989911384942910825354473067990924222,421300394028613961112829640867669953168817197257510928424274672582,51428270572848948387022933996298290344403293918335960880167882,6277865080988801888274391897098147783767502666581068921853,51428270629720361645103629714744705879020993684896290540796927]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1180521973068033711171243906242396497418838368493512831529683184302387020918450233977576042891492571924432779431324008357835138058775509321799291582092880052182358304364015429522816831091183932219937932984731203566467787009527079206407506984529228625829174934025391881118215686851408614939516977054998040268921221908826218950479146509756602989418386294114724244673496639736135814548485275915809013304761092758099872299211989823474090443052408485904501767766993297732176981455050318187056457535179752380526768503976321605582618831340899796650307981363156177524187207274533032130637737035536706412838832623601485833519902748471409548812030737101954285907900983541962409018557501983225232472930221186993807997375113552444477019989207030873746304596152925299657524286915616028414687793356009227065980902298235260849550482299309190695204733432429611939160082048499384990423219636160405950157542359808880629082245187477780225636300815062525017551283777260596930179362540801958574879543436564217057822326827686548367194883528341370793572682111751759364657722726515184483918273281764876345012866216723971204099700023769247710925972219825941243317734355442573428272047245227507999436412131219720096130068827960580296414878855389298078033585540025397509104710681476728144310025273248887253754027744346460489356483937929127561570402545598243674941525125964118762462106900043537223617402350976918911891341376068522998055266593223448086934742152489484674551592713403675425583745914292116317535147961044039211616018632847991902568308520709006746154859739566529865191476068839207966534524223280557834406769719042867125480590333934203449286124757713439389319246279676555616370537816530021021975985711348130568189874257024162690557927932673533201075376282873472989200877606497158862203967683594781179575945620592365843501867639673429721808864911435004197140652953873655754305857695670797981621005126895251666396960335703147585087679977639987974797268134831954748956177324852400127524681683289727768280142033940066154216983609298776763723156607434615791777937449705215163801621530545124762017864512576177143809257594989903506925534017014871648514249308151313531372677961148569443919194483647188163405631819500867066902211731555067232958765541407496737284974294393663659969294230039804397505173098329635869443426452138004880110692078969158313509076372658426525462848207550271841483065059753473767743965109343140066677128645006173942740840214214051881767222627615116772552466974522089814199709821485728691664268378561938512890412562724525826117980067844294316139723018371044499926903812350028737010668856580508057369053009725338852922940805519439396786569615157429854961487475947658346727150125126055217830831540522016053565625545720997413450665761030619556195603920934850391330813556309451692186095142982809584500910835601573627957059528805298829910361972016766)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277865082450303525605294815301832616483785686237001464956,766340949726834124133332342546019687196006950781238417,766317930897634753645608125449567690858875170015067282,6277676489913423901864821357480066895031007321405659200659,51428221703602957360300350953923157891550938154361032492891287,51427608534775294323036123854996559327472423467231291198323868,51428221532991640678579452572299465812235565742543984856579440,421299991705516853618496040348510526094170650423248014209853603234,421299991705516853618496040352498210081525398041959435390694636985,15543226265878638347687413746074695389323679559149972312078454748888237753374574820799,573444107652863973151768933502153756291687548979378556821493387272580651228184082307158638631139501063644,3451291182377872828023480728574888327731929963299756873384176301030911]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 39440005395847163916721601039747744737843137266270556374555391481086435736751296323540636849438102935934482669188968043120193031118590557573043696987325555238537117112143577070122642644669282533732402163074992378055148150386427510152788754272648469039843930720096691574230562554091067552201352290105531954738377799914715486533483060388607190866698938673167257391770603688657834268760608085986562746505387989895792944835178681181207184879957870981826483871026183084584826418281772879416276200304660679746777841672840133202123701527103758848120139112600117746953802325961128946557075123649116818514731607757530142574333593368928292555963583885331445766762500920388111560930863743518484547850926510801955349403203530906457088473250408395916399231755761730879868113195005814913593218855600346852373356000922003431248845333297147949442336629671695036944376206658017398195679927298491656618418688809916862364211111149955858507684967659117118257936968653698882351401768530544412738554231631554645124355053694836945348766069583673218705646791459935969116674025816637502077907700802413082793182068274248969237780442111444195742919984229968872522451368864769142001132393026963949277828105471080220442212296929165794462881861479164492028080230681323949325194322196026222359153439926806331713942062462603879094580497886357960559175952690037547269665303600947283624442174690771097008922988230954223419756917615838743041584888352148187105205099078243303258597829638675859365603509910072598850801343126450470793650084777533217091951750807918468881290663484720684353460505423180304534348560679442949788144409755612136415209070958048110251473920284783028171499368048156866719616839673995957231088216560960311947185923234588360546789965559554935051228442340669166223060911045443174339203021452515549259622346520799738432320959709890291307138973338274525818774183825561900975679273080515870002641198726651602865737406686676579754096385277380928493925839416319236371904070268978946859183455972018112266864055015496528087382629499376073742681400761711300185374129415607787723520151196793726400168007336378621127578176374217768883782304055338450203007633188191278289028372718409367889443547078240034499755604742588286371292939469743104015547925641205999557318702578034838981783111964580211276836401381186728057758895321550269908815590945501023521261029407347753782100839935735225443548822783394306076419842268120463983411722095561612425813522703544291565035868358004907973624933328978365983871385653909296952005536012066387314178339726758815829175906951981847101431756622632409991830937410464906903116018898791994456297940665301375444029902345943923985840869071539375409064921087745717877867949901064254132171733120235526959492436869434624334968603835842889283782875559898542287923277988357654422002678943873481191179916633065024124227530913017930610201929158357984050)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93544669299027679888379892073274457392303672573680]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 241 s23 15872 (Replay.Compact.unpack 241 15872 4574716208414766218643400816175365690076398382819503537359871021424245234311029675995867502470854756108047181390967297542597184470462491749361592122962478335278306002161170519285367722460989487382334195529148613186171269260101070325086814335146647722727188476690092214156280227559694226047383852401029008727452357789308763876561857573709007770446518709947527540679899504779954570179570402370522557746121054410586415564218359834352686585356032212745259118527209467943055672814657240085584983661709393828502722372296396138415977134763332451183615717907746953721064495046145264378814510251367428341057434482052459711694770132970865832876528061470951354399332096079746904975214537295857853130947322445506441233710184276154470854989454759359598132974672124315521491872828620651272950025363267959321213484102839284906190276438131453300119073183369459585793375675337752174540552478595858425215607730563409250009440927488546630013702904476718861172155244480825754674812175749643048444272146914454873539572254932512310870808010069606786617193920632038297880763191773215988037689452462961991852382936612997387314911024306195248492884765197000227106888255920695274092136060147836810882917818450842955570574556183234075281181058133292809036042824415849261001096077398775577824873955632154282829703589838814510674967290730118496597438883002415194151000229379568617012938286635247648403844280742817676605694890617445924973270588723618988)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901918086011870451789365958520253171367936 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16112
  rw [show get s24 16112 = 115792089237316195430448824996185360901918086011870451789365958520253171367936 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901918086011870451789365958520253171367936 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901918086011870451789365958520253171367936 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901918086011870451789365958520253171367936 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901918086011870451789365958520253171367936 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
