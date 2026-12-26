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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541666230281)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 112709673787525)) (.fork (leaf 7527046286980775231620) (leaf 1171471)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 44532435656713) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 117108257235077) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 18143619751945) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715631349909)) (.fork (leaf 119309428007061) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 18143888236557) (leaf 18143888187405)))) (.fork (.fork (.fork (leaf 51129505521685) (leaf 51129505521677)) (.fork (leaf 51129237020685) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 86441664369572614550798358) (leaf 122606352326811))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 35736342732817)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 1335331) (leaf 23642117529603)) (.fork (leaf 54428443107331) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125906229436549)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 101716705222823) (leaf 128105521160359))) (.fork (.fork (leaf 101716168319113) (leaf 128105521160357)) (.fork (leaf 6789194545579406164104) (leaf 8560081976655523119240)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 1400875)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026184060971)))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 97318524477583))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 35737416622121) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 97318524526737)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827363070096))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 1499191) (leaf 135802102669479)))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974297)) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 35738222026805) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 1564735) (leaf 69823350956091)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216607263))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 70922862583841) (leaf 96716463925156082222497824)))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 59928820162635) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 63227757764691)))))) (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 48934106587207)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 122610110881991) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))))) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018385)))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 123710025212113) (leaf 123709890896033)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606435217571)))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 128108474425509)) (.fork (leaf 125909316706469) (.fork (leaf 130307766132901) (leaf 9003074085041039229124)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 132506789159081))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052578913616040)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))))) (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260759)))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238713)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3162371)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3178761) (leaf 3211529)))))) (.fork (.fork (.fork (.fork (leaf 3227913) (leaf 3244303)) (.fork (leaf 3457297) (leaf 3490067))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3277083) (leaf 3391773)))) (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (.fork (leaf 3408169) (leaf 3424553)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359035) (leaf 3326271)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3227993) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3195245) (leaf 3309933)) (.fork (leaf 3162479) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3244399) (leaf 3309935)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3359091)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119)))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10604306462) (.fork (leaf 11678048302) (leaf 647175)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 647179)) (.fork (leaf 1695755) (leaf 1138767)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 95667712540696) (leaf 10201194520)))))) (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 11677589550)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 14227767375)))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 16913129596)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [57, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,9395408898,5100507139,9395474436,5100638213,9395605510,36243148807,37316890632,39464374281,43759341578,39464439819,43759407116,39464570893,43759538190,43759800335,46181904453649,151735020720146,46182978195475,81367350284308,81369497767957,151738241945622,151742536912919,310099059052568,327691245096985,362875617185818,433244361363483,327692318838812,362876690927645,362878838411294,433247582588959,433251877556256,50583172648994,59379265671203,332092513292324,340888606314533,464033908625446,340889143185447,464035519238184,94568470122537,217713772433450,367281180872747,376077273894956,376077810765869,499223113076782,499224186818607,27651248176,19596021809,27651706930,23354118195,27649085492,55572729910,57720213559,62015180856,53959954489,57720410170,62015377467,62015639612,57718050877,62013018174,195732667797568,230917039886401,230919187501122,230921334984771,195732665831492,459649822396485,477242008440902,442056560644168,512428528144457,512430675628106,512426378563659,28725121100,398961164933269543421546574,58794086479,63089053776,55033827409,63089512530,63086891091,34536232497912903700565,239715280654422,204529834561623,169343313154136,239718501879897,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,521227842523233,486039173369954,521223545458787,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,32174977212080062009460,195736426352757,208931102888054,195736424386679,490440443531384,490439904563321,208932176760954,208931637792891,490441517404284,486042931925117,490440978436222,481642737930367,34536448719079703908480,244119770468481,244119231500418,512434434576515,543221297156228,512434432610437,525628574109830,543222907768967,525628572143752,244120844341385,239722258862218,244120305373323,525630184984716,552018464051341,521231599505550,525629647851663,525629646016656,516831405510801,552017925083282,31947657363,33021399188,31408623765,33021464726,31947067543,31946543256,31945494681,33020809370,33020285083,33019236508,26577834141,26576785566,22281818271,3664450022650534889795930886304,66311590049,67385331874,65774129315,65773605028,65772556453,67385397414,66311000231,66310475944,66309427369,67384742058,67384217771,67383169196,60941766829,60940718254,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312835670199,257312834621624,257308539654329,556419732115642,547622564827323,547622564303036,556418657849533,556418657325246,556418656276671,538822176313536,538822175264961,538817880297666,279308438048963,266113761120452,266113760596165,279307900129478,560817778692295,547623101239497,547623100190922,560817241297099,560817240772812,560817239724237,543220758712526,543216463745231,279309511921872,274910928015569,274910927491282,279308974526675,279308974002388,279308972953813,560818852565206,556420268658903,556420268134616,556420267086041,560818315170010,560818314645723,560818313597148,552017925607645,552013630640350,30507002302834934255472677865918689,25962752060549764190503218990452963,3723878398533908715133967536357,35421856170492501987559,290175846307156131593326825,33946116849130403926252,35421892403824187412719,295012731564574974149791985,394127675786517427570020596,3367337155829698736959615799541,1851340786573205404646491160354512563736822,311907879299243541086212344,23909610725211147211001,2416152827,4026765565,10469216510,36780085504,38390698242,40538181892,44833149190,3490025736,4026896650,7248122124,11543089422,37853958416,38390829330,41612054804,45907022102,129756600832279,116561923903768,116561923379481,402469848453402,411265941475611,411266478346524,402469311058205,402469310533918,411265404080415,411265403556128,391704363136410020340699425,391706724319651455163306274,31289353326164871090467,394124871286943072905269540,33945864629959086248229,191337842970918,200133935993127,472847183614248,481643276636457,468448598135082,481643813507371,472846644646188,481642737668397,508035851194670,516831944216879,503637265715504,516831405248818,25962752060549764190503219527389492,2525699939344351588937154498869,25962752079892577304348280902127927,25962752060549764298616001279267128,101210296634,110874169659,37635807919851809476925,257527913381994995692802367,2079965361398734984301899256129,111947714882,86177911108,110876397893,3050432971794649084212494340422,139587144321126226558567657786004550357399794487623,295010370093067964573847880,3733767402735228284338795843915,658865096222756303902982649870322852565325,114094936398,4209126706414113260082641113423,461828554846805744978694481,473913975381508598435877202,2476177510334555939557612818771,494455678061052546466845013,2060145022143449308805405741405,117296390357397353511685126152612004619517305622878,2476152119350389026210031047008,113021456737,82956423522,116243075427,24989077512599129068293972283920742,2416744296976998214624686018920,291385511383846930658562412,20771653705709708026163038458679663,461828554846805749273661809,295010370147117758516138355,85080409585223917500413821525277938036,278084965896596592349352310,3268312835528038054057002471800,291386101679666085457367418,3060342529211794655077981491579,85080896343200216257398988732896514431,102823137665,102286266755,113023684996,297423793991242605182685574,308311653576219430940381576,28042366043830084112778,102284431758,3773395991840173693419877044623,696981374102783336584288512231770890441104,15416443854579744614076152982016401,110337495442,478750269027835068952154515,484784271504135513069195669,3773396000105323967912179667350,696981373615926277934134157719443315626391,37783490022612003590554,301050571450086497807700380,308304126367774272855937437,2198811231504886504404969623966,162185370026511246986551563982979010975,113022505376,2535609513438380717716632736161,3783299521305122794240196153764,470287788290532664729211304,105505984937,470277161668759962972721578,67797605706495997883648211980384342446,309522645683378482124132783,102283776432,3773371812585659403319760785841,37783417958408813056434,2416744297419774144189433156019,309522645683402684265075124,105503625653,24015571433298488652639064568369590,5397335743342004877772968070774013826867270071,27009186215327559356856,302266581756288517379789241,105505788346,3723877189608053071708579172796,309521760077484981921518014,170161387157184808187556202357419348420,461828407236833154376339911,3763492480381354750471275680202,309522645521242297663721935,10304702164991478401066422056653264,111948763601,301056475002715806500065748,309522645683343297752043989,309522645611327497235796439,309522645665370692764242392,10304702166201142054406405964435932,309522645683343295872209373,3050424501049752422387882791390,37783526058004213338592,102286004706,37192671763905632932324,111950074341,4129922732009881355041239863782,3793203041324257920268678074855,102284038632,309522645737421677652578793,3525797111177821447951515521514,37634727005355653272043,295012731672674566863458796,3723878399419406515654096589293,2357267556681259363553881133550,1881880445346907620353327534575,101211345392,2079960525695456527984223687153,2525695103050705262467712061939,2466266734841771506305476989429,302259054529800367040696822,2535609513438380752900200043000,297430878405763610013012473,3050428136091370625695795515898,302259054439693164347757052,3773381483992360453135567819261,2535592586705838537843216519678,2535592586705838500459552739839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 31698480417399898066814660422938470604914098048402530768076937119535316449353642663706134157268110850089355653475597507164772429104882827975605269602976638830083234188144862189738261201873909656921373120559107158871900512422466139378612657053363004940204759911980722780403494529977069220480481664405600384851804059761364083644295771929453548010594327953241705072810566766186693626596673490056264645429951323596368894065824776784719068631560968589627862650317151187014015113652014756088829043703505438412020762040149314888468514844830147013203930193467391547529058258966850642704369683555561327655056688717819738777551465143064169959389230586936083244288330226411711454975430532906696900507663128227421641171881633628892033802308027305274332287800673972675246109230405046266645822841382847021580776453881447674037243587995724170207653075108498543361898681878625338475842275495542317746475495275400637357277774936514487188855024047137565438908543880847966982741443548312332105335358060148594649469017355317400610947158879008952901788938836252566787426132506405772009535445697996629401323105435118045837089764249872330521120356534230748622420265125994747256997622180449618375250330506257846564957955460007195440487198811359551831486183614682118767730899381979859862670070844299816215855999899048890588632951879587869170469216755287905785434354775964824950480451020533481227223262706679828493966899130364940422039888198881630444148949855112017518052448898897228061340429759819152101290747311708270822763537022769836124156504415232701299370224553715879115906296231067751115753432244139301051606159935877580949259962788037399005657450373975449506443269017420940156618576912918633993307181165757737799304254003761175577646326476929683621515530145687288892544953151212170027387482257626617678075797715282798507429593955132595690815814249700491644357586119158352059798229513912681288085306456795187208536066049753493644001573880140486244084094646904052263155341712030825636681623886242640009475156084831901183102163968820984383477395652141100547327132796825304766940811074891677812532761069304580889761834574950211752385488031026754279692997501052305358258082536689919072229911753170419426582963019449039432143811830626233995713106975702333668107283121339872105170570491086404550454736326503111751074704262553089890599474231691319910599696497650102733194843477413374278468462658205415692175214912528005864321250199064377119975893171664125942063676451772541045793201145399585290651084801754041789884983338954524018153724453319230585119255911808932471613594935344407671895387387139255688135034151156522323294357681283682849286852630351657059303878977652693598848514944035460326721285165529370657337891339123427213867473550178108183471124220219430218797142925141698834486580264771479468506410078269010217164266866116872954982822487780698111506135329942733972399822321959564893293640689084866953029842785379715648915733424066744105792707412368706338276649979981473933790209442687918303548376639962136101209805384715719180810801658518794780408025271223540382545581327535674471345619457822723678620478735264677805875878811921049425973595099475592067232244524535243886197620899445413969965561525128724709788767106677413396388390443934060815992459423024853223857061563848329552339373184441451115861152214565106378645038088593043113270347483615015250964494641111537592893840905599367034000694890218547245903628005544776088325168082078841941647299275600109224898770909643158647951401625059696540488665380121184014826407520701016356970244940007587883122131075922301858243812757420508327053450226845886675556655240224298541923838935520972452410837266364688442364143784657485106035114989388421991170455359989716628059993040992193224321559437547371893186818854922093467463379648877576992752588952405057449594379980439179948541889648392880309049587869258483940956952797518883126481074957350356827628620752538933198871887217039331297706942435852677080066208121528247348205404426416728704015079751132624176323161009641264323787825327018891743326401251085020051119555176202607351983709174394656414261008186825589717580361572556060192400660643475975677464747209788274784849554514192597946467478661631464480353955273753942494869270711629799321436819792593615826983635458766998813600366770845460552614007880441349439749502222556324794635157286909080027751207461740298843275906255719785738003599271110423016269414402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535592586705838537842948084224,309522645665335495506235908,2535609513438380695726400180741,2535609513438380695724521132550,2436495720376259463441191571975,2466273982050450724810612576776,36749283289814641971723,302259202175839138057359885,309522645611292299977789968,308303240906033336071000593,114094805522,101209903635,2535609513438380711117683921428,309522645683349892941976085,696981374102783336584288512231770889916953,3763492480381408740881655829018,302266581756288516842918427,37488324078818037895712,37192671561571062813218,33650104160455031427620,36602664210315653419559,101212262952,30830530399284500837764638853993001,2505862680440595587326104212011,308312391481982579375968812,4120019211105230444888229417517,356638134624984820550341167,84416119848346442007584596206913098292,696981374102753626023345663105172505924150,4594126867935236666,24989077542822864908519858592584251,70456386216624323759461067773664432703,309521760131547963826410050,111946928707,86177124932,372358007887384040822149702,388074043542374220093329991,43204940494870398008804077117526118984,115170382416,297423351269384840449135187,461828554846790351815905877,3050356800613450062417428124247,3050356800613450082208637424216,3783298311641415349487571767901,23041411585044945912668983036088926,30830520495764186554687255288386144,30506011840789780536677421177148002,479948568225676996370371172,3724005336778148101696511545957,3733781910583041524623105069675,30506011848043778176238361639555692,101210690157,24989077512599129068293976579412590,479958604479581744309408368,400169500385016218778800753,70457359891139638563532955323616924276,696975387951878086046353748768250269405827,309520579431803470082249348,115168023173,3763624253738522702411986768518,3733781910583005487027845075591,116242682504,3773381483992360453135567295113,67797605706496000688147786335049093770,1938453072505124126963317885607733932200587,696982703574227489305465605738508566008462,30830530399284500837764636974944912,3733752895034952956850417570449,10304662541229516724192954207572631,308312981777792938081489560,302259497341767518455141019,30506011848043778176258149627237020,3783299521304960605267365434014,114097164959,115168154272,2047375332365407694500056957029573159162529,253228318989209752806616308309103350439,691534197451419366315262964140858274222762,1257898213499594034883698889389,195868859424670205243167406,3723877189608053071699988222639,27585315141253940271372237661835953,3723878398533908723922275439283,3723878398533908688737902826166,459410555597551108461859513,3763492480676610742045980365498,102283252411,3773352469772257303688145932988,2436495720376259463445486867133,115169989310,4248750463800889492696113746623,3773381488715303467134850044608,3060318349957280364977865233089,25962752021863695313052498836361923,3050406367162404153154442236612,3169340499331282292443806962373,11419353697741374890963803508266142262948172598,272041074794391584348345143,253892933046530587658666959617190630201,102821303098,696982703330828645146361929322973008728894,3763492480381408725488492254016,25962752089563983969367094224261954,2069166696128345225447508863902661367042884,213351479155282403686396023352931914570,111947453259,3723985993964926174641589588812,162184964378319173067663356096038966093,113021064014,3763492480381408776077034001232,4209121870120538982411681272661,3050424501787622185336264856406,114094019415,113020539736,110873252697,93547479296368534291049185352614087561294138741599,305885979634683029876970336,571742174032912832430850755511723606807393,461828554846790343225611106,249922448552422044946299815446302036838,4169536812676645655884194386792,309522350535497504375313257,305886274800611405442913130,696967412583903376551116235834102146798480,3723878399419406482655862363026,3179184781248341435964895007635,372366714822651027402134422,372367305118461386107786135,93545338321383635807212787429222617448336063370164,93545338321383635806727447233681702056162470302696,3733781910583041515824864039913,5397335743342004957008384139956039195459458026,36749283289818937463789,2535551475700600968947701945330,23192892666018256220451259399473086498426208563293551244894621456028600773337950786559]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1986441819489507412548043639513180099539825906479098866311779268878784833380065041248806727329825059939100172496614098443872118374686573144745820209530872177813854184973471818614733419710841932601729424456637998972700829841870303602990072606314436441927803970287878974944019197010927885104757756517361418833898726949065249090603859114773687927607329195561999053475424452822824730256918251152281146456004507414166002302889226724091584712906626042399828688949347777537967874165963128146105850200958419084477435875501659993416394464621294431090219552568079398442154508841453890967245882101755496537674776760237451604255209555914501281062422292189142629020471767277783933802597941019393182048080839813515364160705617885113468047985799138975632917995845134378465684819728162360212376309197245698728092855368899079742234292131058534905410002612973854679672521324302805948429247266442586266497346033482096100542105328231164479099689254561454824422308839645064561992542500395047251716183496039129808565122316086786334313250162930901341757672421901968055700453606837599458025228394958423600133836854684582720840261930062032917860826785465408679580823584301459140499435393669851055377926329461294505083964296356458114479058588611305670919723882405619967122078128380960915978173691730721675599924806143987616934193844476345303032855401746148874410021462673645825214221381219998474211653747889902078089015116137530055143113717193327029441294897055118330665979643807645102134761837375048188049061806213634070016727321034275174410481737472429671215301976481735947059106026557992982400746509474090630441496388452199279137608537988330425895867919051669240976131702752611547244922607200747305190939615057581833643451173646276476280836544951492367376486792470028296883834491123039012005489308789293026696279021117667753298129462904805043475929292245853799021439750546316100262052953107312084577840784037095760023830015549510008989497000552336357638271777303792547923512199686477747477549086670842441824357228507225428860240582977190911105245629398996128652695712806988577933753253533130543936417790347795915125697026145976965922557539302717211534466216306838547223627062740655030637622024895828316257651167374262249189172500027347146280335706340838213168801156794164384028184991436170023852862843899893900245755465495535893398499868862343885429958240032020282782965719558124844310717082387510858299412172126707615995504100881541174353557412529225003378305275488411572993927433334712045166674301620265256116950842579295833720725470255653630141822801355290010859196376401748177980132133127965898023196247604595131871312189597042613270601059190542625299683773288106013625300524685379751343547671255643550438968933588199609034470615292832932428229995553297358307749846901029615595525739866915941437651306175522704555059943438356218896496451246053946474284170867462213851013031889464190420240532205826664165552806794382397004714752737499726092248687193621997539304672432572081642146367894591792905344305099523716331444681361382623716027077933211087114836163384733071035712988604404864534662407742801869915772370890610900315363331039708262253010275841024916002048427958488487711360145440440413673145900924325675837455836732119595363354521950856566235534185970404717601071896187812065455545565728756374011906904)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752021863695313052503131984922,11419108681809525855313409085962624317172651140,3451278015931227928228014525113691039389564439768812079471292912145543,34831632655246777521289,3050424501049698372594478257291,162185288738393533331874391573643826318,111949288591,156867484428278604078075700368811660435,3624823851101936661010415195284,3733767407458171298338078069913,285340734711801393967174824,83086648750900355681845256572353123500,189424401348636873194902144500269454517,84416120135595684984141948115236295867,489630011036498777707058365,3723878399124258614864468776128,32470161148251430589634,9220223581589710578770566136371729792775702976441353770184,84415795448678549124518348053125010634,454574999821002989960434893,37192743583977506772176,10304662526724178028491843487175890,696981374102783361978372380764608531010772,3763492480381354750475570648286,114096772322,84416120135592052156078966266611766508,1383075034713844132492125139067044656780528,23909826915584906826995,302267467254038449236808949,295011108088938300936131830,5664944684394251874196858634077866552776070391,33649779844097590301945,85080409535713575534610490663407588603,35420667275173707650301,5397335738024768376079646152432002429725316350,23909718829193849738496,34684040540910610683138,33059484033738884519172,3773371812585659403318149387525,4540129834176255239,23909772878986988360968,32321614270791040505098,24339961183164980600127593654916363,297431911243254763545629964,25962752079892577412450068075025677,37191554706249824998671,3763492480676610709047746139408,37486702611429177890066,470287197922664710911759636,459410703171527897864082710,295012731564574974148908314,3723878398533872701722326570267,25962752021863695313052498836493596,680637185043761743939122031412482794525981,30506011840789780536690616122512673,1125473186451626877995780006771354576774523099680019756,33060384698677232178478,3773396000105323967916474635567,252571493743627527547370546258772759859,85080734133502650030519274997690799412,25962752094399687247816819125556534,51428123567027524616826639809567148932712256492085698783778103,51428246145719072950213014470044102898864744915117216468211001,51428246196610387731380196067278723723086953910181631993222458,51427902824808628165405570010502670196767328990665242835850555,51428246193615405322445211258395361222110785288704193045894460,51427902914614251363340938988661279552853654691140823919007037,6277865080258407881532116927748692491987514616553461945662,6277790239317188031322755823904857548387573320645818094911,51427510547859457323561002463471070750456607920338568339166528,51427927416582145507370027681698743457386455445224573941749057,51428246148714055359060886992995863609519318165767309841306946,421299188604413390376393050866563464048499292556543364158471443779,51427510505950166497857830273663719717616322593449963833693508,51427657649470620292678408674897786567649400997053351011980613,421299991901754104888514410125665934053128567145724644287551640906,421299188506336668185043375623408184418107847025377937642373420363,51427927416576663716585839294700534756354765861111990959641934,51428123567027525731869346914858921747183530376710473089193296,85080409446555291025279223808734008657,10385831803405642649075439992345947,30108185147923100734812,32173968282603196323165,33945143970446965806430,34535439789602838222175,31583672463447323907424,29517817253581004346721,340930363831959589640279394,360275538129070279925765475,442483380261475680100226404,319167042135229309839873381,442485446314837330271343974,355439244482743809409619303,423138205676134613663028584,285340291935918021595534697,272040779628476411782600042,253902021312832249476519275,406215605402765844656952684,151133585431458815287268717,279289906697023172663088494,421297581372121007708922294093780994688723385307297678871778727290,297423793973223807016080764,1257898213499540007081870235005,1257898213499503969488221246846,3723878398533908715125376587135,3763492480381408787059264886144,3763491271455481050856539723137,3783298311641415378067088446850,30911660032861337989466484223645059,35049271596843900279592537636476292,493256788495342665231177093,493257378863210619048629638,4090301396164705704361229620616,4248709354123799555275068380554,113023030667,104433423756,105504937357,105507100046,475112864947218479671547280,475123491568991181428037010,106577565075,106580186517,108727866774,489619974782594029768021400,489630601404366731524511130,109800560027,109799904668,6277802213400281089371952911887798205240478434776243410333,6277802213400281089371952911808570042726214097182699459998,6277802213400281089371952911669920758326251506393997546911,6277802213400281089371952911967026367754742772369787360672,6277802213400281089371952911551010812937925025706390427041,6277802213400281089371952911749148920840515843987541497250,6277802213400281089371952911768955961469081928385927484835,6277802213400281089371952912046254530269007109963331311012,6277802213400281089371952911551010812937925025706390295973,6277802213400281089371952911689727798954817590792383534502,6277802213400281089371952911551027739670431185578343962023,51427755732175102684135038254428231812573819382774353256945064,51427755762111772186031881710788318200587288902439054026380714,51427755732178026401038993591599547279965925121522004852118955,51428246178643781389988691440723935066932746271608460500964780,51427755732175102684135038253292416874769325839033306916066733,51427902899642627430884419170989803869193711882302432836752814,51428197138786473681545223973619046449998241905872152239707567,51427755732175102684135038253941453982086179292599618957481392,30255578934535570724273,34682797512225863112114,4863988760683451829,32470161148247404025271,421299389398127102664160571088986874236072943080311108745825260987,454574852247070182097589693,1198451700629332496592531133889,276876482852898319552910786,19797969280834683930549271726265796,51426627722661535930917931701327021212042655249386625974572488,285340734711818984811042250,291385954105665107338073547,6277790239317188031322755824231673718758913713219186890191,35569448322215824233937,51427216203943845688543974959536013723619119246364877368759763,2060145022143449308805405611476,3819512132756706774,2416735833167861145145346495959,2416739461273719756116578145756,6277802208284311729420261444396464950028601086447312606685,26043881732822558899625518589285854,308312981777792936201655775,28272707685934903221529319821454629827549934360663157694499698652010255840,256314706512447436019897825,183777976401605026627982818,167502525477800362327216208234809529829,295011698492852656843920871,696981374102832883205835612903788915725803,3723878398533872701730917553644,80271873517,6277865081720087924824608090927606090135695780902249338351,2476109802223759500195002422768,308312391481982578569745905,28272842538332822263704974347897677565172834127040018253868381672435521010,2099730083277322035382734198260,2436525944407211570107343934965,264782796933714012697236983,2812787166336308824630218069496,308303831273901288814614009,28272923436276186159383548588863845346861035608526196230346553331230348795,282914765478284221047969276,696981374102783355927101626065837685741053,2228558066273847025726294824446,3763492480381300689674970961407]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3577789426021605114812446537622207750026291756605857909975131421332053223285220630414039120863588646435394471743847380075584525669099369493288681450388952522131075433149060607247918142418266063297264980896774989184596846043025728708420361733557701379932565442061420405897104536352646861468601113040165074135871810838778883479095240457061341919152256705343802339891849670405821999780689419504780864097198965831676960277139001835693769725413388961821965759033410814808714372995131388022662508687556584666275663921747608629280822612433845575034341357952828318538256050117849190385941992593779698471879052988159331771247045831967829691518819378316554637420698082717205497489047941244441055443948258560141756994927901293819371743764523548808617490014168203490468041623127981055326735642457822909279315664016554351909635136701715297500670488615347705468559426564350928772845014468441526715758460854456402015851485531379630600820883749840966436301014300610135539887772945816743273191577200540310927695981152684970366643771412446734883824318772491307449732212394254721521301363425051758738254982046428392309428157387526124102573937234229491853801025415575413473783413669826535563809121921887808424925691270071197697496389265516096774842898696408963330378482018040332077000993606113559812106629165412418795416349361843007270154434879881283533807832379380337917489897977851095611279893889812693312536863757524665018295310653293777044694884469345324817559423071755976186319870433486329680641117307959112225197728555980386822489739839377773244579483346593335842167701108639946928880503870756465817827669801514948523878180406032389490178594818418296773665476864395247073646074834392830883894589867366467341607218944003127887481748948668633206940300081305923504444037144089991165738000846375979463371273699087116216807991665018343161543678190077860561992866318862990629480410809887498817748310968753602396548972430091819333477167054006083127277684178441167568808482718893789483278984990056160030867930208823666908445126595592285573665500282303386338474956415094316076830718226265075906956246740024385715193219872930597742286083390643041938652526722354171314932177663793782568583913521720585847077713692814938399339522204521167734152760912142405296733736253889936116097028824086182410578023587304733523658922690447568920238858485947674944500623697594514096860569588277616268953234407212200372388790406129005663473653707848114904799096856214045055625410804248665780489386370658313350027781691831389628989508622791621321695707659295615036650347799109339049382769937139481409440222691481963849092938611543021869539980543076194310421826371249830534903907515929036192760723702502362376968990280186432441502576753916662995810373556113243292053578023245112878546470896115324873989715615444621775406902174071309701916105065442248822074022611825798677824473378739348623271597356285401349489042271245533674815212999696079169430160657316312720899125086484034476587924379625400199788654701255617984000199005028249425476117910559498167292152307945829025524774812590881984070897378348847674294819067170521318480032810464998559309693050280819862577451074677837847274419241219494463591793917534635535760606692184469319464621483737653447195089185222144477231056634231469231529656804548974633903924544738480512096272956402221615469731260035223180688172436109607577150350390738992258081133631694336717217414619229815582242580610487217911721169764216411035717958723132856023598817633840368077494622496443756043316900834136483153955744884334369506109568576345098727020228563982543837650213022392230607176593311452)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [277154422952952319775224271699651991042,10170294133399294109311005329875657360950990368,309522645611320888086337057,696978715322273223973710376501422668944936,3763492480676610673863373526569,28883300214535773545715035251447338,443691420259010822885676587,102285612588,295009337021220287104063023,277153449228916991009379161167478527537,20771544701697615231096797038843444,16770857370669050256152377948602193532389824053,31583672470044662273590,1248192556024252897748193200871352530198125431272707652,84416120135595684984069883924128601669,24339961177118137820708011818653255,2416730996431510964296309413449,3842681951956134581177951196746,24989077562165678022353925388539467,4159633292952730481638818846284,2436545287220307378776486647373,2535592584787124932813792482894,279289906678997778231400016,279289906678997778227238481,51427265279719383189961361010320217375851717626964723788322386,51427510547860553449789000640659723514081145132603310288574035,37191933081186291553877,3921925832277013384419533461079,32173968282603196487256,80427868072397680304756257846635304540,3060313513663706087305293993565,5174273840196140618334971227265175119138002526,82955900511,277153449228916991009307096971806905955,34535493832798366832228,36306615475246240863846,6277811198713105625099844069328961959369753323740720961128,37783490024808610928234,299847992139194520522987115,170161305997832209107589792235242362479,80426732138609165279380033112810231414,309522350535433726526887543,3060328028448395935792596391545,3109858921414632362678089487994,37783526057994817869439,2535605884888971500864774477440,766334739236899828556365748748093386415782527495345796,2047343430893508856518516177117276456228485,2292346735076584550212145894468149568476806,26043881727984345999176293940336266,2535591377779136125314677610123,11419293828651806578145827977034045148048266903,7553024106797208068991250214271067637046718848810766964378,3050424501049698372588841571996,22717170333585195676965467746670237,593522905270037535316515603550956085778078,2831228796961461296053546732536721234015194157999775204918080143399865074155984549,2535588958451757370159563675312,2832520458062155433599218325171,3763492480381246525530747344568,696981374021624002115110838920198847862463,6277814192597693219517836413801432049027349051225291069136,26043881727981984815934859117729494,4549874753373461475668332866597104210155804378,691536856150413564530841980279142229120764,28272802101705035855884961310347331670325394415579587085068167379225057058,1393964077190233026840677726772203355412260,4040787420632753455921579235110,1125473186273193690495435806302118689965776031868655402,2416730997464618722024078579499,19228962390590686539474620351027002,30911630322294048541521057246353216,696981374021574484514277401573938437822274,696981374021624002115110838920198848026435,10304662541231287863867394925827911,11240866015210837267897571345763256095860561770,766339855652541465596626717646386459720281997993547628,309522645611320897482626926,421299791059024487113736777749679824157521029668604576381283506045,10142403264406059051243331753645958,28272802101705034825955148107273587801329016277295172820713157343247832974,7847143505069873988155832509971700827090284969134537021331,157531448388688487918733478639489554334,146889835937497612376105145134197544874,626988664193107577217647878968134271068275623773388180218033706941,421296978500512465793928691778266047175137394315089917059466696694,70000434603606693887956222703682112722483314250922199778694766618823476426164540101031197361331673087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2250460405291463273627612443853726094742946839880973773254395439397652515098049449420388371733275165723964101990975303667287456407063408019407877088031445695631081581281420189532697853437793411976350218574976879823063029291345384115619167399016240358380191064202744765325238740566988197567009045168093389300818703424048728525075320651994530216628371895608365723545938126625414528183535351896352052621597003961489002527126295113108258123457915328671566857895456773697852374869510743913180767346208724276360265712653708641466046302029378018047778864931734481086716953664642016932382397736765566167643641340094525067522669563149988137784710518360301574737312601966841435436025631334224303949061703965459625996475555391373850768363340134337346474933343085979463963345205985664236307906914391307749614991095749587592994663592076268773945656079202414919255374251439505809769555283562450367569355752475430244932455286320817663069447024864262688206069474439533939788876709793954006589198111952692802233454127885654790582137097555044295625565175141872349366676129556058602862039560242821824491109577692861461971953553084280651602677679297337833749521168806958553827639647063565084860717305213102627565203357177127911618606546675894169250011831001983502191846647961332651400335072572068865667958138402906446259660449786909294887329779139020121627350849484275995703153823115549878442857236767335602653414266927794974212544523257203668464043452411417721464343255356332649967371807666115221818417415197305001339163333493526961204314725731457118627435368537699961421614680227009937257432441129938441561819108914526061824647277519468560821907626391310933983131134864197587583516996586579398005271780569971563311925520833816612989062839514111124929371866740310354878061463527539402837327709284108695044614985270255362537143379895028420648899005038312468578609400869175369547523223999071674152359400018722159651060546713518591539438840844573296956674512134763041235826915414354176687767725346018161503923503484228022928305955699311471294619658133266123916114943412807542985786434088828914514626393469908244058793202203209255622522854261917029065772019195293610134328028105444903349737382131732889038624083554670510098553304001182904406832560249437037858825256436552532614141574504009929621234463984924238415226789087182913692357742297767028170972859246589805454655173756210895278423701914072211551587380485123708112683590052952860528439777794093872576230946463190686594723064246600340759649593876329530057696303029841426139141339243831217686060574236076508742663740802989022081976502980309974806485881581813623272189654649498996436558582922277860074126294554163407426106801460740196831938805007855037085257379497183509282779944976873091573678983822506014961360746543155916282308474942716400459376074541289100111644311806817705585123957935786068641393398999222902251614268229001506849246386498588474514636905395344861009914412779377007442446615497814315726974503851275992728050897143733064750482348487660629131297584368134236532683437108981034762018549019657223449165219944972478283922635490441)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [12549966923795318055266350147601488416800077457971646960959892254976558833295104433513007005210635,2069121502376488532258625379062502541662256,421295371660634727674417847772454271949689392826044760635072223281,5397395639021407137048467986849182812005931059,295011108088942715088803892,32128574880383984559869841889368117,85080734133499023252970383310096603192,51427510547859456163916804961523630520344730917600621696555065,37045314008291889780823,2436495720228595432264582240344,2238421686427551918456736684121,295012731672674566862411866,263883642161099218228120454721857394784,2228558065830944903022669633666,168831104168998273441974265222735894724,2069121502376488532262019579972065099389298,32911838036754411624819,2416724951802412882353000192372,2228535091959916952035344521589,421299791058940679129399593203526992596314094616395616755431414134,10385831803405641748329126239181176,2337507670653596706381431478650,696981374102783328122250460749541778823554,3451292824869593006627403350949078645935605605474613579756869193210247,295010370201160965587343752,696981374102783328121069797064632454519178,2228552016921805888008971622796,28272842528456379710465239156999246244873344955512645581056721770286848397,28272734687024206011119483836131790702451521863309020457385931294376892820,85080409585200949090504828480282991005,3050356800613450062417428781470,309522645467177110828194208,1393956766192847474210855611192478591293860,2535592586705838493862751410597,1388516896887678726222996641882120607734185,3451269782984314267055729017237346287869929700319011502080365081565610,1897355630700417795285893167654587715517176430418195663297129130876315178263026092,5709682307679990442941291343284903423822797240,1350403942564537833399225782042702287706553,1747775317402372344328459111946112991107520,5709682307680071592390374684877676746204813762,83086567541981794307897892173128178116,421300192793583431748617557291998922900660439600331645178052811223,276876482852898336196401624,573444107152193103845847780677016716840978524557177166465846412625028387095215667109116156432767089809904,4697654125790766077816207031402939525488405918809392299341336991965765183972200221720750292836038480910785021,4862139639972309778305123307202110164947900926,4951358954320044475917512422273860335845972479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 746842929155157490593818614470417342268651729860984870871475903394093114305516891307192619694877316178615724824374649770688676810427216044282322333221964515103224088868602944243655449439024778450377926076422828506501637488695295101721021970334723100876918196101240540921621184579307852242385601404351047393996243239565241394668711334917264144234091164403966101114725800407636814004251174469641865719669114044674804225802034565157235942787706345429080999844447338573521347358777993226026147006501609181351379861328855947558606754939558980955636184519415002855094368038883280760365586754854731333140948399270580711737503151506211791504557234685719784370737079790921037087508918125779277275875623923892637189520359699678998819393066197705354937907737204441751082526469942543174906039791149225187736935544210678554989932075014960665731115663636429727760590625258797228154803341788227324416378116324194824299849771122046566664824554342460126954972262250272503580536268863581644257816309164367604568908199885205630422239476197572624554422484892919422801464983175091134805544852087549329248657529350315763971064185889568827737374192948771758230336567263015876405771997866164734399900411043706724121668656236982957978890535335544748061250387860139909446331143657183306292145165843523121959241052416924373039832089512998118166718096112372569194331073203465645164429188806990774889950673385629923780568136943852663287618238028267009146802450672975072701789437362227071793547942924924438524738891782424549730178687458506493304124507926591130034693964781802939945076649509065867327125876301432452783756347688865593670823900251756339290885450927303440016983890817617278771399361892461635068564313594726002303760110419314590146011504538095661570702780651067123799018192557098589549714488632789576284335575169879288688448107194485787646663123522431276995607555922759111809020387871775590721534016908155868627399994867952939962346844915009098522422101325836683971003401417355987266553014526513578450670102491011945326769031321614840625859334453036741595451567428767237131561276358698239810814486415334104069157077736449206768913832547658741536622230558174662151074434934943374380165212140283346887901944882308251442748439169147244473668137487203544687574585578794043774706751000035634499381558920812562738384972237127973799796848867464996782393850554365938274466749571302717306264119494595568941650942104173411045731457672493870144806227365383566557607926917232253756696147852781179421544412796299210593489933703378744835452003542373606136089810621226238351958394157547168818256562515526364247781288274619371928079658305345059713372111041066092078851714406726093726032889332982404186714612248694656481345289525726622186350189900750070052177611377603992394205060993258265977311509279976086087961775344448688363260712967344502022137369890550555120980409967849752732360632165647318149087640078261843682892694111557088449718607998122313534536316841866622948840)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [593522905270057345984512122461195089156649,9006469471060053321555280466483756,75529227005228871135702047815395484618445000926974101063670338,421298786673733906700839322518587871096284043945665603476718000727,18554916986551500107475235410414062452868258392,1361255759516408360197053730528824851634778,3451231934370308351612666319059491940077372796641388077003779070663259,51426627722661535395683719364668210084314890180607864818539102,1350403944430539332438731522341208832809575,696978714185953157066196631607511178484390,90257227028511554847461526332459505406725194029748,24096770406033785638477357816879801,1043085770496176201060827296074974032155792086587996401647543224144598070695049073085576944324,36455018197933184129739,739392685608454290871440583722113044481442204787972816,51427853865775282844888041748148560583773311458389348891007708,20771683409009863266485343301343988,231612009524524681437910215733949878979440253624406499111894833442104816868287,1043087759789181125756864567612926189497067764908496986251240594605030226125543210665796082685,9318494873128975179556793031899655684929946697003367832575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 64119619425046860909555363666680271798267072861920602870194879639511483624871704632937457904989040865780514894116775997974969096283621203352580653034640044758153996692336742725188842606242726290306625918487372077743074509854633563865204015897099202243241240659484501240414778298989739967667281655757878581698364923152304774019502659463703786802312217825450435213465208766367842118210050460775152423745835576854384448608597797771777893381664772484795505759144498458153222457254414193830264189996349673337058939572472432536811129055888020465264482990211836998781611251711993831571465958341223346021003176365501963486772131883106392434028926137243746220244805435743292173033132989944040203234112544825524625904292633080186397577995983567610793996883669181490530938992012067879444628487121083701254066291093055692998466019781451390984158831752319871430519340658268028551741254180495746165505571842639120619026457439319568992304250999511648959640275517854863597872226950181152947697575727478660280784201494774490305771949986718632982881511360074721486525269816276815976198540440446963193845137258916295045347285452868958950464855944592621130480908064102197204795566278925521609464162750292777279241584840201751444361217233347097661586295080596165174233695413564655752808129408238955694227201352275309220572852391419818337024162067372846300843442891257556926551394912119371529885565960545903764106137747064976196513314232724085908161711928601604080442600496120401665692744533895393962305707589774539987456999961598034009731629959585701215184088391648461735868480561236898046883116396048573307673933555525566704947748263073692153533157426436689421681007281197858396481730802363034607207457562500516825756915147482883219668032280044653703840853947076696970720943807872008661793753785418511724347239954937340627420961468849710109527885240273010256003578512731962611160939729927684895094943257876920140589877505277596626108776271885524069545516728182649754991967342684630188211900930320312638114142271571506555849810551748193761675416708650231249463274807081441660533283100476853018773074016928899251312881909480064731620156616301823249019919848654844930528340136517399287549093844818202412897349842772447593807376376907512518974200561258576910017350151240788312274986304384351429033376625847982498257613374312595594652321671191181102716872861094005896678525776829342090069103049671998075808535318002818838025243358092556363800672513349893224078673870277188368561190147218718140178033161699718026683259411831788330944875247910413982881526462389972653912314554008669984631873730281525100184588235447007242247888684928513655564240241593405734691274232889256915984808974379491394256173849882550426484237699975309121008265895717207302779507048143555003878074487671646440417026767026973523767911733068943660742228759965638454666709886546541220610536)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696978714185903634628921937929201616296969,696978714186309683797953633063040772676618,766338027080371385503985687563478832783427439275449435,25962752096817538851017280992877849,231612009524524681437910215733949878979440253624297492686968508080193469849051,2436495720228595419067758452188,277154422952952319775224271699652517345,3451278014324069081876788482124758061768706375093995208059814096575974,32764840562511371804139,297428959638095568348847598,696982703574217583366856150860193460919791,7871280268180674484610468324816274722786974021077057871359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1272974445627643362276901258252740723421705583737515725967263090940209768841571129027811426342111456818912300366376695406341619998255068567588903967760732294729743850483488144060523085654192824294504341670092011600075358526117049348798236141765530622192893613732028510920555405516289918135602069555055870933657297614131194914026152525226845701909786763212712321914121154111357474974361256023080935839575868602032551181650105980752087144476369595417104265529293846374733453497323433798491131785232399199159121833534198576095263130384797678026008612551460478310097873781464185236515964545821825103233949509205326485436919030784309084789191782889964359777446118419348720297664636453195334716536476257999948965421791867216610402701416946107261098159243861175855530017317394838436509684863647296763433686238597186720864753994607750397891356162551970747504255844030693644242982861262486891997752618075758110548639756302813151864523704755433111418303535660910586056318534800556258395860326182105595977189954016976830601257303863409841738285826315983632641108623760348186298917842655624093365861421985541087627016540835050187712360417761697990601023335357351445378063938567522449825817760398364458293745924689290770957161733327027185864911704456560040555133572166106272148051194403296530301702755445351414718147619904889081984748785880611198528923629910093683637464493219722187190838700651272654204298718140982741484039686598553186972617308060841337133657451318458415505474141818063888750640323286731464132201929823652441528538618548178586421437416882134300844481150658070781653489563241990791711269440859626703547518820985701323019981113275217906187787363083845548765747502189240732177123812051584392815010776277928662566629260013316647259283274539471021459658010609731762708482676376513892620784587424087669236021631455738317092530604681263710598274459106093075181419048965598137465704311930489929692686007181664728077270690581803270783276985710871032134654100761000542864939911125939858577893176234837666100267376326911162446107393775804956899890379613403032533672190237705482620097402867891421641955385128516912635328197643642158924978555500208062759017588469645024153902589790894459567148365971143422246016926494632265294606807600312808787616749731285736459381044763994102008901481197240963366419577128440864766201329801709151067201589710034454038888468020059518420600690445436987882121299699469762186168272120406969692800123035374252146302433509474700905062674854703949565611726133728476046504247239395883753802153790722214947849421230632571508693201959716759099503305583678352729221367578303190703010937273503404255736683325719133924602459060518845878829698596381658995140462245439286578870164610420551379093671330217872223789047210409912603813317066207219109466585111483809475652310122267655872811562421615791457794139697467941)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2357267556533577324573147831813,25962752021863400093072131648691718,309522645611320887280115207,691536856150918650112532729344155108449801,29518339723916216671754,302259202175839141010316824,2535592586705766480249178594845,85080409585228759254296400410623385181,295010370201167567220514432,309522645467170511610945160,25962752060549764262578405214035594,28042438110221288939148,680641837260320210849177688211651086851727,4120019202840044132796371836560,3060342529211758617482721500817,3451284597949432654198258897862554437207050239872690432972220164644501,168822178809387606603971444087015480983,10142403264407387126731452154551960,421299791058940679129399593214162114904270805409105319536721043099,33208084954392925544093,3763492480381156550297638575774,10385811996363685016678019982040737,85080734113695610434880810926968807076,85080734133492979066594167933251493546,28272653800597164623998058201540128173934364087857814577010601880177254061,19959772940112653781115855713050286,2416720116099134423836301369007,285340734711810198651150000,85080734133484510092530887390011891379,85080734113695610434880810926969331382,259947093583189105867267768,28272842528457785854855655909998562311375536827528334589115334476702850745,2436561009897618968197820128955,276876482852898333780483772,24015403004543931401038843736170173,309518217906306064357269183,461828554846816746537983681,303475950225690120426757827,304684728399065841694842565,24016026984352613386135953000931014,1238086335986491268133580742343,28883300220580402643788181124980424,2535573241236033231802486791881,309522350427382521721102026,307098446706524521676906189,307090477604956506113711823,305895130084535885419650772,3892234614885201898028365323990,421299188604440318543481031596937197919078229793858303892539743961,4143813095423581914,461828407020607583086943963,273244834714925284021346012,3763492480676610735434146160349,3050424501049698372593137065695,24988522910625383073479552463052512,4050661917871631396599383662306,3050424501049698372587767832291,18243686561005654557808087485114705637470838504,1065681701128784267321395332142932783121537472054206191,388084079850297963568537328,3773395991840137655824617053937,24989077562165678022353925388410610,3423140386208718580,3763488853161210035830299434742,20040902584573217726409714872491771,51427657673417324620345252989665162551705698274115805728644860,3451268141296627170717121995625369542163914358100988163380518855810816,10304662541230549831941871387680516,17525824341162468728607610947968775,74445774203715787254945616538280206088,5709671416650001251754816520731342320740638474,2535609513438380730910772797195,276870726549892051369926413,35273309543754053525262,67798741600669224645452894423341997840,3763492480676610709049088319249,766339488760414677995148945705239495228929381606792979,3723877189608053051911195860757,24339485793635942417321298967961366,10883945258840714307844104586024252085280448281,2227012519653604516969650643044061765902106,309520579431796873013665564,2357317124706043034587751718685,33059303711606328696607,2386991415807583766335438626593,28272882986471908321575609546361585732315391912894943946907744818865020708,24989127097901136677734560738090789,80427462424200768616662332784906346279,577178715886279451109385750502753301634857,3773352469772257303688146198314,85080896432393560500852723380489985835,3763491271455481086042254516014,696981374102832885625458337764288428252988,3050435381382074904257051631427,696941492232277942986023552320022304399173,696981374102783336583550101968689448755148,309522350535497504375316429,51428246148714055180513367275172974331747645044020538652925902,51428221706615112234839341869558233638569315701289578184744913,766316469351374146298696720203774866516539198464237528,51426627722661535395661935311659288990531806138600460391456730,3763492480381156539303864475611,309522350373323924439932894,44214974365898902536844484252674918008472383725536,5709649621959030277442704766348045897815597026,2387032521352242679496432885732,231612119992888055764828004400900321614996123721845415913119320507376445857768,2416735833167915194939288625129,20528215254729396253992505972137962,261151591625707115130429419,2535609513438380717724418383852,2535607094700991517154474827757,64481527938966921497869624522338571712732813491945415402266623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 277690422870420501180929043786955131779538542388221927474663175870636430668360504587334303786308686562929175841527098173877597652410910327594352323409787289562307905270653638247555099115925973277426286719375750567891967096694426170991032985182633955579797672857995882760997592205544135016547032825084797190331691464059693677963623296841416926519083031222194598119375004366402120036897613668704877699265629938715213094175998373221420161137881342250082217417310675738619817707197435075786182196226645489183791441122062581600647269216573520891351037369790259538291500143567197599896977633605380628421696185960746374464708759243884421852377948296474985299976921425447288063890373533351342793299756858684785015766258629079480873083809053588006589928628542129805280496943613224275067942216806666560142830928716381448455105770627684579263499572428822445849853335314232886460844317939751862508246127529362380567459720070405392507999764723237188909435214352333567494934448795086371017418128389460321440482078719622405016820613707355351384143929207068284746822392926028670772903975365228701875820730972468850106694596583004788676910319982168495008362885341438448592637714832906710980613831429295150969404414120686435621567481421792219938153721813863547289537187771819876067139697873187261955678358569523031205583857938263501397603050119383228931127241555374218738358639736353329497023112344290218899101366885618485094276212258517135143616606782410000922408528125204783741651195644954355554443806516193742893048817610632574569674827434218951961876463801646378785320496614024116024352701403854248851780889517952063004154732110354376852974902376097839558065836841515329868019014746389497461170313235626623406788941040067528620064549601369800618385581023083133209167035080856478592797574673457585158405147988759721308614130248583797458353195739974197535813374781747209683345821837680757304920872085756982438114556648362455787650650276826598460851932822247674890168289818681695468126622663056622954609589604983915947372033881313399529220907752129869426177047603224733467127405044942917117915848950347259442981576624470159062056835539174968841237358412239507355348552955410625225591957829187986358292237640193201966089986784809516441962858642117411057583964526645520400284912687762185921801430057505755123604740266836070698667203848030258000194506184228466453715910516771518165434395690433008270831751051069596244768201744105078651215519306075853596264905414527747461373322558727234430712229143449596875533195613794455185288121903843335701887531162945155829001853333529719455609384524979535288374464132774172520705526728954557711974251826132694242366513449749086936226547869007948625330700976292005681179141148546819047391726729725346486930222721069495173414550450457465675187647042137510194207175165630900629933828228172426406425381511987054177293470069654921452746960790090466512115555062939763762328703556784962608760717959494017592089762549384833573720599846095115735598376154054265769117299887422204367851402114276274864019107925270639380089764516583460462525912131192295113953634091254503592842546761433407171953492583057467120871392074404003441765069863411505196962105474351552869791038809706557306168750958169151502787645349897999742813709412343503248973514305)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1747775317402065271117677949745274446716935,5709682287072412713669700215611147825574092808,85075865751010491825319086883372408841,4120019202840080170391631831050,3050406367162404153156858978315,24015403015424706445376282373136396,3050387024349290319090063024141,3050387024349290319090063155220,2476167837747515523384649162779,19554233678300153756698561294376988,2416724952687964710671736807453,309521760131563365848555550,2436557382677474330519436206114,2436557382677474330521583984675,297423794045288006176940077,10225109599637741990550980380364518357369782053277582630973,238184952586128548187152446,421300193161385380657452676794937141433300235784105006050124406850,2099763938661282206735015780420,2535573241236087292592080789573,2228552017807249618943145877577,272040631477986096472170574,28272977319963598944066210736387083494865125364413877276915830464669720657,31288416254140858671188,212694653870081251430629978591428780121,37488107906035924115548,25680714304861597835358,362686601186334227162308704,35049241881443712377145271124762721,256318840042486368486105186,28272653800597164623995056276864823733007332790183669033889994808776106084,36158356792969037357158,357850307612056555664679022,37488323902894565236848,3723878398533872664338930376819,309522350427347328759079028,51428221679674157765740969290258649863688555663953625399337078,307088411101201899805122679,3723878398533602450560311926904,25962752079892577376412470936084601,3169263123504034417097611059325,30830530399283172329856187434967171,33060384707474399076485,470294576908542163070754953,2060175245436675758910058471569,308312391481989175639515282,10385831803404314033131170755813536,17039674998013049738214102396634022754804244641,411053226980487224038826148,3723878398533818590357076353205,11240882405261751075146307441185417430513393915,3050424500459348492647939055869,924931777783629687219590047155542843048823326352023825,362693684952237913229598995,27585225980556892053241351174398228,3882326258719940343936451813654,32616690140372225663256,35422018535405181608218,28272963866319342671119311037847408094827694565296864715599483464928108836,3050406367162404153155515982117,2297888753102746234897924628774,6277820180004570578200721839232434873033399896394188103977,3451278015730385069889943515441312228253737846916686641891092477157674,39881383658228796870685496806610444588,309522350157142350796529965,11062509097488693951017125307846814380531065135,33945143977044304175416,170161873984468820345710939664747962703,304682365846738904432779601,37634745028553745441108,766340951867705663192353561166911733712099221080809844,4017553956854800806,766340949548422715366569863196243915183575747041075632,37488323869908681138609,307104349412525485645636019,2505892904176652344478271349172,51428246178643781389988691440723964777493689120735058079949237,307089591747032948176331190,307098446184188333862724023,3549205980934087096,4594082886394814905,35421856179289668886970,37340443892473248227771,6277823171700250861112452213634367757117344317822051721662,51426627722661535395612931327752684389503397935612635068146111,37634745028553745965504,421298585929104971707521162777037785411472768005399028896703095233,442483380261466868974723522,276876482798848542256013763,272039746358481350119563716,151133585935835589569192389,459410555597586292834476486,372357417537512892522471879,2535609513881102575493447623112,272040041236183747312165321,309522645611327484350407114,309522645521233511772430795,459410555597559907776635340,308312390563164690628420045,264782796915679820830974414,454574999820965605759787471,411053227052551430178742738,1267801733813949090692437680595,1238086335987392014447333908948,3451261558474634522841733866715306482232703222634625972758058321748437,1238086335987229865071686885846,3525793483957514632296224039383,2535609513437822187798076269016,2971186667866548685143282328025,3050430545678742395942117089754,1049896472307865294177635115483,421289344784684447320639069960430481157147892910304344500104765918,4129922732009214690340228735455,2268167311384726566704895468000,3050387024349236258299932615137,10304702129925102784113584255574498,9817805478959668766838805465539043,10304702164989707639656968252465636,10385792185696870026159227760058853,33832327020622881016240913838645734,9817716325513814066968274091680231,10385792185693475230774514389131752,33832128924828120053757393903428073,10385831803403870788840456084300266,51428197150749594620288036279727416088417247877977980560908779,20608176124192823071773857920721388,10385831800987052239343518724792813,5274040587752291319977939710026222,20284846158609854566378692655391215,9087618921352024811390322480587248,421297580293118423086613281027778693705221334744576586274797691379,34156845569442210263649387090321908,10304702164991035931339861804753397,10385792185695836269885367168311799,25070296340730316931745904729924088,84415876746671973370733302711711670777,84416120135610186781315010644698669562,83086161774936595842370646887915397627,85080734143368688774363780433075675644,84416120135610193864954839932163858941,169496691514600756586147933799960257022,236630168396478300087043061359214993919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 50238632252906442245600139659416973833432401838383593120243620722162549420981909099434717561658349553013873938587529505541614262903166876242723066696217058633789325806092613513190153219412442141933940761365711918753025962450711685746472667920665636343358265031547703641892332330068183695416916167296040636048870851251830375939668236475828346577278348388451826603703522813419421937872421015041607932084691278602234688035481574390020647613754272191515134733319077359130265715877615713020089794652175219953267446375560359819321876538136566891024829245005707374307009765024648101306243376362876143253193097432839207621475463864954598109223326025903254497679331677347167850547626986505977236076269088853309112452390533377157638606269089137459675142555636667737504822280058422643271574611053453486804185097074909207432604128819301833787315810248668382196618139929139067106149302123863190618305210627066338263813647922398666452053164320704664082872726437252840516460972009632727296815975570750493266093073057445232675516208961269405940914999153313080665803104632707061484255113092921357275533199726543510479863981177165208607603892400159196692063148096447242238895182995361137959048631753838212049365872702735070955290561887595648237939554461235240213576615415553661729236409776081038393678854453840488906963782724445895359842106171689309510297286990264212552447299186578861010048368637096093503236742717356045391143995194200241752280063246696461518694470208363603926725972368295892796044353787911422911891055178960385406577396105019004436339396890261701890825388535711393794385085406728771803420731484041012311689552287949269024363284652135581660890849187947427896266458884285693299713558431783625249636922582114597035524360399005609833390233962848756325325532374950236706914441607182695411235727575663540542892438678868073884180480487157791641471962318224821713008201327390396416118799455453528207076884912733778391531465310727765732626077143472961900154341090008069251814616002208821225180548937227584494863910289825477132090714832174266190158624493889384511240423998063541784480143597517418964035304303697460858125403868176675908557503713772720955131192858751989981180682904681570653091328098387751245943081392370504083997303330280368591127797595706625792594729961281695661558883835510010077130174834934074173133240231948729511975464736422207990204265817855060694744756429822138570214944476797664606385909945955652526276656756350940171413728860729268255595899840424382961073880985791358388706764750103861479133183704030034063482347218645275631099538149466434482014455142428965224592231899276445076273677407845259646550374928613079866878488097950718653579159052567723687395288855208140424419908094425639836235516640270047205619372635389570677596106867865166244182041999350999220118420699232809648093368542159538065873427821057682582026302229665844428069524447400437002924662721967205905848078044569146266867480669038332485783768559370340755381324336024649524336626755854618552240645332066617541810981162539423224100353058213802360633022313379029689843943577767436820300008178064169811487208116269143992251186077451291490106369346681493752416666552420132825124390216844877872041979471527263434071794183296812336941860763412259234096116495493486987293332031064443945164573352653487098556985253085579784773335248554447272071689905955096645985279433131656085148787776656255689929145960569116532172853598191774823326649706046597408163676127043543678099335718801703608650784911934750)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70456386216586847059251190246918005248,61151628056164430698994070552520237571,213351479175056795790732156204454552068,1241490983080968519200789682732888321466885,696981374102783355927101626057038639702534,152367255374054305724008349510814931680996633027079,1248182324174529051580930222212465619796093981994131976,658865096222756300276205136945853451870730,1198451699891823006217954697741,6277862065545325630602403170537987831105159851578271638125,305886274800611405442392687,231611678321579883527995954446218357576796632041598153025176310599860035166835,5709671416650406791040807536877792238129652341,231611126074020831265102064451934703394111056916505108716746985821436308791929,85077488393296385530404268844738585211,696954784917923604346033700616312324006526,1677068371670753600593998911891938563760773,2387032521352242677289356567174,28272963866319342303320381230034114755931632459315153131064407590611886741,4090308651047897095822405214870,101210038935,372373504827760416759915161,421299992220591000158599330537318287548527407169281161252161102490,51428221706615112324047769840981236231901857283536102561325723,6277859094678006177915244812530384281913408505216104309405,2505892904176598281485359751839,2535607094701207700931704890017,2535607095586705494857716998818,295011698492797670254879395,696978714916070380360382073191302124806832,51426627722661535975568431401072945925767019317317853139346098,308312981777799533271425909,2535609513881102575485661979510,504140810923327572298605431,696982703574187846202461666431055875580794,37488107697126567355260,37488324114002409988993,461847149182795861154800515,696982703574088819461061451322748981093252,84415795537755828520043403888373801863,51427633159473885881626231375381939592482717206303183687558024,3451243450491802533666476570371986583330601454314438059372157623608201,2535592584787124932802786141066,2228535090779487476296339366795,231609579934544632964231071394320070290593266111752681973765651765237113594765,10304702164991035156725125017772942,3451243450491802533666476570371986583330601454314438059372157623608207,139587679539010991618061380283449617961382667723664,379621450422038109479052179,309522350085058363916133271,6277862084179516129849192575283958514300139471292060312474,28272842528456580651322461667291905839805145130735118129043214136811365277,2525695110135119790055116448670,308311653576219420471174048,309522645611314299606606753,1238086333625308026694462645164,307102578669209612637184942,2535609513438380704520614159279,3451292827882699907365600097541512815508501996017343796151164515296180,285340734711847580704875445,3050356800170584100455439967158,3763488851832612035582506214328,309522645611292308568744889,696981374102545613409348063619647491843003,309522350535486500937540541,3763492480381246611295070233534,3763488851832612105955277448127,24339485790008722218605243905123264,3733781917667456036819493725121,421292157171467173768423835622695965663687161596254262436270351300,631635859755516942799583328910709858902981,37634727007558166062022,25962752096817538851017276697387975,309522645737434879845344200,275666374730057602871632841,32322569069099636368330,37487819466750415643596,35421784130494945862606,37486918810581583504337,163512407106055497606972960848680133586,308312981777786339131892691,291385954105731089848116182,2535609513438380717723344643031,421299188604413393665440757217050948701036237716359609229499081689,5709682301697571530745411503067556399972754395,696982702843971547809843369277776825295838,85080734143406172115689785660422923233,225993748123297664182642430146966758370,2535609513438434796092506743780,20771713132869729046109493878727658,3050356800613450073411470664684,3050424501049698372592063325166,2981114375553048459934852588527,51426725805370768604180085666053879092482182234905582382719991,273244834859060263306503160,85075865751010491087161078162454324218,20771713129242801815224304665994238,3451292825271400960744322910169403085917122612073420313103127695762431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11790643497510895427647300295897817859570549798388378405747409963040129461570457531927435752178970016685791714909975969593664655835985946862610471795347826525906506467109957167838402922906031766960963969598422244224493837675971627046675003878680585330728295823854630012391738001139626640901142485846689015134680558775746764201994435230541969900935337022173882344644973421000482726081242890287315150249029953015496607380621737907769411742290907494807479821137210516204428832946860728425788513659371271716681925166688258276707538228996298700779728848310784511018212954370689356288892799894625093750881436113813234029288080774029301021453545509493226998330193599510778548635571377469289608465933748093064046504934097542329240339498429440342633814862622628724357456911384152732615562323082737471923685026404445850580457429956510200686305175193089399052640550534124515392659553776307379487276213704319083096295544063632310534031382294265941332207366964984410830213465917635086213638419061927061584658506043221971575782169918826438303931126620899933245397687266599733781889681447858204734324715455696118874965855830623590544891337915625974418394393943585887341975956756522700160051023128916939492582906095867819662937471858576561800370644532534392629810231439637507020682380173003684123212721938992762700282407615410965745183538870312122405372616481369876414041886905961432487040286206400021307620313385797587834302331913585443066752859395334592215997165358967625057057260660327114780532015154961442911149382851397617802952265314017880523975964053701717027069397958750824866384932428395682640984005065262231538363213781872281738584891839960652866623626687671414604531095965364760628476817975023996603752252061401064793664699607862706441568725075198389697322044122059514182120601484605129276213762072933866389468344289575643596543890305184321805581013641114564103832986896332613302304285861457611009000918987145892203460360295407061140925976892832336006499681103952994283137360712252293004332408041952655007549043154385119821141458265797319870569347435558705476145268467038779844574479354317401699989376195160634836806549884737052610229497814998370961743126103866212444001082433196798804443010153877822707739500569664915537846586058185008184584246700545996695637918324603972902813744142090081804149876635953647051406390365028065573728232034975803845671661972662544339317692020795499306720751263449869978456200445012613746996901721003163575405591398675022208529433219473373239735348156335851970471693207866727819244358999835459667559889978179003721624118741984605953934825864113100837343856075666487978159304157777901446784817833346565336581059521237487084945734748709152261334976041156720232816365398297348559869308534671694723504538463283267784766499418852532266762552872277365958422128756924310249421348943398666857360252221116285904371549171928988412078934278430369370374573931417554161457225091560320841211756983813555776878983684763529507270809791026487864756244260258279493638671772159196950658509248844692757270338539530981793489790375676502473111982309593367683891878525901418850538454569834770658365043375472704122230307727422372750618017759593045926089384480038975543529076995739880832387301533318310)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428270716539039622907681914708064217741539583766729010881537,696982703574088823093889658419789171926022,151133585647605209121989654,309521760167611957567562778,309522645521213707139392539,309522350535468914121024541,3763488853161210035821708485665,279812878904908069673603906664735581258,309522350535444721643168845,309522350535468915193947331,766317930897634753645608075864264502531704275268379868,10973219025011673613057445697631738572217099486,1393966072005812017716664023347488868934887,85080896392761338715544414417597965549,275668145617477685215929583,301050571432061099081245936,25962128096456822802569696576972033,1897311298961018587430989252841236232955531094814009453251215909942261393926595843,3723878398533872686337485448454,2535609513881102575481635448071,309522645737417289002296584,28272141500726619175538260532039905708914653940695674866981419217980695835,1812555803146926324958976582941,3050356800613450073412544406814,191031531319292801675961632,270822702007711306288637217,461844935573579579212277026,421300193161376398268166633613616555354903004325939717073655473444,26043881727983903277318524911265062,84415795567535306647334745246839350569,1339503611224640976504080513083081382503723,421299991975361793393162265622710943002375625514880534719725741356,2436495720228649482054496199981,1897311298961018587430989081144859126659329890610912605731199458141760943993005358,3090490882948668575928548457342143549197130518357523864572390294486577707974075695,5298050807832898316988473060242220851750302703550334578775032630224176,5244130914498597037399139030068181590403028414705253433812825409725745,5405890594501500876167141120590299374444851281240496868699447071221042,5459810487835802155756475150764338635792125570085578013661654291719475,5500250407836528115448475673394895333978618357322580875012060348327220,5338490727833624276680473582872777549936795490787337440125438686831925,5459810487835802155756475150764365887968162640688770016290404932953398,5298050807832898316988473060242248103926339774153526581403783271458103,5513730381170103435345809180938377897139399858930659158623861512217912,5351970701167199596577807090416260113097576992395415723737239850722617,5338490727833624276680473582872779544671334035383443330225356829271354,3031252380862857524229251246808349805434325736169706250851134335612412376165590332,5298050807832898316988473060264036145917470992540502126827238866199869,1897311298961018587430989081156833209574003756291238335627305620896677632483140926,3031252380862857524229251246808349805434521742136447249142270288164519863606519105,231605383173952464286009409323095680642835105443117177441869578354685761201476,1897311298961018587430989081156837594614188087585283473942369785286506040394982725,1897311298961018587430989179281452098492985357400109403946670604241980634188424518,295009779797226828402894152,15542774161088664268234663758408172637528128079178803091242756003611638496650787497290,2436487257009934314915255264587,56377825827973983315276,3451258259229324870482411382966266968117168723978279858687471499355469,1198462580961709028253224445263,26043881727983313431868128942269780,308303093241988962637882709,421300392434695875953996991891349902977484602189516348446584251734,2525695102903041231291102733661,308312980876996044913452382,231605383173952464286009409319440945202368284750336229561623112198904149648735,696978715322273227601225777172449145660768,25962752096824622490822376517248354,10385792145795971596338167433438571,297423351251339651318588781,3723877189608089100496201885038,33059159596418252842352,1257883702847407272653900195185,643803781651498107510304056690,31732093114755835897203,2416724952245188803124070229364,12549966893952705947333071143329847390543115334916532602731745107764911331308840889077340802524533,4040782583748739252703300101496,2379064286674597871246128325427803454864145403440947737297607437077171109420541312,10385792160306032874743317551555970,213351479115639299944514897552012354952,309522645683327902709425545,653316735982324169504126842091828627087106566454518520964823852427,2535609513881012426525422101900,1682441102953482770619957652218176937108884,309522645737393088470427029,2535607091896906265157354628502,28272586346428846355795776064487314095296585098991082137540039963505599895,22433835009961551111578,28272734687024206207281907684444876457958198146637352050409010261018977691,31436620943808122168733,28272788546028849985594236067100466721922873276162323701689385502626293153,421287737797597336405443278133135538608901943326194637183428502946,85080734133488140559410610212701119916,696978714185953157066639443543866603251124,85080734054256347578266549797810120125,45058051340996838321753912716629481114950762862423525754068506572093302206,85080733895756500629881883407323932102,297428959638095574791595463,256321349069896370627356104,37635645818847963882953,2525695111019770718121760630218,12332715314162286802272137536873931,3763492480381408787072150283724,25317301313115492974006668962546833967249793031867638717702874116458125828051033073117,18700085398971603326187251842429222691499094736346288473438888095784983106570791626219,15542774161088664268234663959373537821186786698757568059876608426465105939203981780475,23861218627862869856054807075541183142054619557676124313614203256909324121421606987263]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12182992989883478407387754696041272594767298670889181695144188589433471513768066999466522980402383341217294736780086570633396474718395100952099631611101039105777169642707645850858311354967563064873607017341089478200630986779758495810752816082331132179653708729287489252276864076417867679642762265181818786964632281412131642004148345093842067819468032005848547638747913492147395562278464263485426972632183699864735387270485928714744279605010057171583129257200797244636125576229293386986120771693980895288901951491200540880935069980675177055436709977158497237685538031505349831583984806018199043681837266177193468382148534195031074862562327655208513581818710839639180676546411980729883068634470655542156769026197690551641654261890347926869315747972540810080436234472450341983616815196992884556467044190836991536480822088957863281103353383380980286338065267876033861305321495795794128043026847124921976393071421872040503217844948812164469782741581595241318718144424508460862795305279212747967643429456933967956096463191637987747296030641175949598765137982842052444674456445429512059371952474158188196193099146873198600408554690537766414063843323169164774875336245044130114143447806837183054538255901219767348479486804914020417021684013235320288460598904303615609926586609203682983696072758468852255474050098900794063449545461689263951337931281510139147878268834090501367210097737988142869390754273400522538252815027971324011379688067466431448386301128591170684594139378271783945968818027385284436685126338880204875577640428725511746130435281354877531480126060488973123541075012770151270909936968466980940103174875727210924991774692578624526136291371712014409938766660911932600618954224951664252542600446843558302310928262790990390052989361523659416595917245339540963031137262451718449939176501635004292620632709904721452801199013506451750625457348426043850697487645231128711507740262401320989786802600396232454520195713243430635428156767630154599711958161368071808007881675722439497534287842525025137071177436342821963270354805772786317632951009718461965798508461914129207123523663047839923411104076602377172261567489222908032388338333608988696730867206975199908809377149091229932669010274044894149244293986616105195292608273876953991240364860690718639957205901046268047391316839842410291075829949459770987849102177820920265923888640901632464833017301121153486704800633804254321729827026393689647850428638775012990362506624464883683420715789282971764126998882412626854796461419213797926373283258085271475842310065229654014769568964553067593724655254324653847113638829110213925577310865452797682087958617614357259993691830747868084796884469525954546266522126444429185955629081533357169707387789043735988510226374478317612536715226933361358049541608199192137887534618487581446312021532206713081901168459339357383896177338981366599005454512610762399619983919601803636763821134580238678227593787139452371168012445393873089889055108296231212325479331849145036456974715625067146047598323398384705849982352293903928248143603511001237281119229900981037459212963951504281896272799355336186016662119527048063954641934686182090191870034543567719670623459484220986181460383720720164158279541066680409022249470169270145611203669990983419256674984089897700705348626225469360029508046280368254032562267269138177)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2912746414534041730475440316838523332770339301473730392762976760440117942721357312,10705599130449636217201461449741784707973195267,696981374021653717518250292483452143019525,6277865077700244792871760373455742396129202396960549414424,10385831793732464303987615941830172,30830530399284500387288126004831776,696981371100481597020858298937996871640610,307089591692989752648967715,696981372966463282975253967034955984938532,3451268133060162351757108894909724941640975741719033654991380066248229,30992789678531565876379096182629943,2069085621009909248112654954242737271907901,51426627722661535529504518128506100223596889068477908889019966,1257898209219372878658545165887,10304702164983951516895837552584258,3451269787403884314288561968552211229638687392177597208986372625311299,249913362488490010363574226686024394308,3783299521305122723869572933190,231605383173952464286009409320536937587775004704497540136248026885335332038223,696982703574217560394166525173456816285269,3763492480381156550302202996315,297423793973223808626894434,1350403942564537838235371818403174439134825,1043057917359213262318619583738592087865963514197156592828700143811320268092106942206142490218,15542774161088664268234663959422589657693557483998019284624933333894308085625388967542,162183666145628870042725544627421128312,37783526016212301489800,139589017583722903455449925625923516366415752799882,309522645521220304209159837,33207976850400554952350,309522645737428272843040415,33208012896797813876384,151133585719689195734476449,421296576962235659526578841151769918195314297773413457204926654114,309522645052762382226630307,372356974671531139325011620,305891440447448977056442022,372358007833314454061360807,51428123608937181843925873683722039620632662599334727336765096,51427265279720113985403300246911128605331261705767180120794793,454574852247034997724980906,308303093242002159461672619,1267801733813949064304158615212,3451274722711984942788386433995593974585579087181000748783573933139629,6277865077702519474328522291112194730765836667902508312238,170161874024146974818928713785924265647,3169280050826692272139925956272,3179184781248035068031240808113,10304672454427731124352693495113394,10142205125085246017967721440159411,10385831804610435641393031767041716,10385851615280202633383372511422133,370025925398298037625641021338909888277014572780003363843391453528668449744566,28272909938199891874776608166654614656413918614769085906751989505867032247,28272653800603592891141488207314461704729584840751753963318284287386494648,10142413171556249846133802480871097,32209664899880449968965264942966462,10385851610444499300870662751725247,26043881727983312981501561618966208,10385831803404314033122381105374913,10142165521884764038231549381879490,85080409446521439331226377345578444483,84416120105873029470470410794578519748,85080409535653122159773757137777600197,85080896432375420562882314982115387078,85080734143377149040987331453011142343,71786750255154611560057517348058441416,3451189148037917379826447818852527552357745833906858837293470327187145,84415389889574636852173257515528234698,279557612565959354633889869258067870994373505208198939048067569068512423126733,680645826567266807663659079811692598666958,231605383173952464286009430279933524438046245442376753320878509182955932559055,22828642208920745734100331122442268687559728302648478169308425972467588895568530974416,153551436710386915750323955,51427535001927730939654117267545306072492481362119869735020277,1257893376614931234149139490551,11240882388646075995181934823196607724934440697,3451258265255759396202329500310033147748758998789277997508618594723579,10385831803403871311273408169551613,10385435594884369820824174739760895,9817854989305323991041999526209281,10385792168765562006875540051240707,231605383173952464286009427286778126533842083661320933386925451326577229866757,231605383173952464286009430279933479743999044578635208187404070664791967082247,2282725268429150796653717265900576577210311633473651547085560905785850419090761481,3451189148037917379826447506511413714742739625761112403499964747163403,34015257186131936261858303336807736404854740392183948793825889249491363597,290413120931957747954849649100073485501550732586215556369269603616583957292817,37488107697127642933011,3451258262443274533761266298559429973109664425912038953334740846814998,270825063713431874027038487,290164629966060217620408089,5709671415985387303434368606771769558005458717,51427755690265812482852731625101436561783738972124306079655712,1306799942116739152371188706478582121015074,309522350427358332196890404,85080409486188720408187519901994624810,28272950305708852889433004069190988841701487259451964214615244815754602286,80427868191265308566957683848541906737,3451291182378142613098687497095063856804419996910333819634436247824181,217632033277260507711711030,1285060426521840917223159052494453521688379,15543100273229708497855277387884322719010879088321883507225872645438068313384119347007,3723878398533872721526152505153,276868955662447781113243459,6277811192866340850439482355485866739111879876012875360068,24339961177119318484397318384166725,421299188530727881658902428247736489108453212262789779704175830855,308310325320560923475486536,2535573241235889101223127459657,259947093583189105867466570,251482546468226288100484940,217632033277264906562971469,302259054439493047862273870,307098446130153936842041167,256317952580916272591185755,166168672528053819742415013560416151388,748367767743318780055098886228619016899431696357861213,2386991415660262021921964730206,183777976041308259002787679,2416730996874286876269943760736,28272977318316888447527138002544757879901349010046290656557895980319418215,51426627722661535395612933321432309783622919884493159064414056,37634672962157171812202,308304126439840662987024235,2981114375552940355938724456300,20447154954256502023191889649477486,2297888753102746234881818404719,51428270719527079631222284958497740640865351791866107300587384,421300393857013385806912017220588874831037549016138930362875029371,15542774161088664268239606097402234098346673914313966456048612609969645193667856476029,3783299521304528244314002270078,4314012766935669807490302224873734554055490099072377204152892507727744,309522350535479910310225793,421300193161397356201868966213448902456530073950017193358960535427,4558181610442860421,200059199197423565285722829818145580939,37192959791947214530445,276876482852898320895092622,8544730459006675044914131629986546383797973168178636637443807782529997705347728607361166436378527,2535609513290716609567498676128,2297888753102746234886381807521,36159041533654097799075,2386991415808124235677608486820,305893801810869588326655909,307092838373989921058138022,421300393734291008185937058100472688810783981456567831788467955626,3723878398533872699523302991787,302259497341767516307957676,275668147256834132020078509,304682957223349409549297583,10304702164991035066639934303807408,10304702164989264179208858186852273,766340218886812477887750995725468313057973055125366709,3451261558474634522841733866688076581719403136447221624745740297217975,167502525319324692124102191981284435898,303473588700122323406694332,92816594493523584900339202552865338369895972874190,127330048898738341513841401804592821779898367669500194602014776263286467572770818508105727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15101497619693691673206124013440792399358096762609845428427824312401404876674007774413926209431524781444946495578653181052079613272325705814656242767655940207469021458191595077558250952798423284450668674717918712046124871407005799462604673766919375547143306570163659321532591613801961415782296721007461714852249393307875762331154278246515432301642570139597482614036118959823561587347582942392362122685271684178669492073542381308523467957266998918293115875471611582412721178809063988084547969545517878307062575156277640044565356629113959525009536173458165921532269763952041146895224094037964615172729784225875422893889753820778845720802340146335240986659602162198360075884354226258910709688041057051788452940017407971014868042580505369671102434767117629556741251297376570850938273177732482908353704869153234444181629390232042368587533269948339421166786703857405442398254066304413121138026901899474746327595479629378554950701274720414279735785132206949328899844582175536041566179413545784571281331261005711438207882193421667723890480586980606797440753935306966294633614195671760612366601656530802123150955881610968153493358192268624489272565483793713909208433722130445118650384560009523717644932681036078267866446783301170317077778307466884798174418046895885236234211475468879338908347597908588776870029311966655374080377302547282535593603243955778569052511167652936361330679512493638101192497939197989456847300566431393197751457648055074047315823916190133784670856217112685306920271118526625613193967341492851136461886053652804676925746466526072467651955884559168083790496638435093365017794688659498345961606732851832241098778439930095320297108271004574958251933674652755565732151306496081266614407713475092750968639481831309181657583670733536409985500092646754933990821417020622058229105910630146359795133372921236432087873988961183394573619395473342540666157320349461021780616025282334335532158408825157025700284463809689248757420023044122742144298261596844213867966382492318128588712308437989081809873873415397379311911537338963248777098505893938613747445822663771970943016990963856903574439539478935519521017521432469639756810351801734206170179424352409112067901693798555823608122431977181342921851346138569196744289787949075697614919046504607510285419846032732665037491635197614183985828593813552967939633308541993576867952207725012907154121497324947153060740724057877797396829066229048359111267398023306310395796156058175594694369007672032613918185573635464941660234873103532149798011387488549003732013004889115187950447439740790681250314776904526473830433030607794305536787406886673631407387643385011139964858214144955841894162268212538325481616392104095269551459362107520099472902648221288641299925981216179377950300618555046934269632644245006261875289959684115587702887139239630752873847993368574265502806460730471821443848647682819485169377525608093779219050330335357269489433186980721042161036419466505242483337791601909070581621478013115737417447434224902033858395962102674144657539550651030764355932293582473213344700461856366353662476547057211881222100313440495531927419531406708479423226818667943951749782061297034575036672078622647552566448338120391581988745963923781456638721382260073832506640431936297140729246895987306961122195502910046195167876051850115448627201782142181989693439976496219636310878958752860319223372553623441073826446686703608491638375848364215109457193233972589857127400449145040934175694824974663479979869990557071769822862342125744754226860277244558764567270784255491373502111698049149643761861996506268484)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25714123113271884248724491147247859603492348385897754315073602,2416750342048872217332085303368,51428172493134332970135985105194913924663153575173881064237296,28272788578939744625572390604321772709530748085737044161153298547522578674,1350403942564537838235371818387785034737907,85080409535659166788871830281772640500,30506011848043778176238358417942773,276877220794718876200478966,297423793991242609478183159,766340949548422716033374816887830689061206743197853945,23319422840687685445885,31731822944967077964031,15543011306906035562374902587701772377885078461712923854643646290996163188166633466144,3723878398533656460770491017505,18499776098214308457709715590523170,355440572648317116497340707,1017791214227927064858658581561290757905919002899261736,151545135966977138335905973701822425385,85080409535653122159773757138315389226,19489294636438305761248283242076265267758313098786372387953255177063846875496381098288,231605383173952464286009430279933479640537917857983571770541518968088174995761,51427927428554767098790745975868681169535620595994235522427189,421300393734377810421932233752042101380088530210039675144272521701,28272990841078765106180066126693817463212023515806629008942951917851421183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2761040260264786730579556517520292341959837035200319275813718037341646952088546253910712630468549745328944589785862979510162237654253928115891131105780848993503062280727256834950918189345814000619564337995948261720286197340368545086786548675587806541138080654608664142364389175621650690370644809780036327197849638864448928663066544279031432815899654655981596802005863580256503764146609885071192697756314945664338979950479820384334650387230015621316138230671266163161880769771623588034668485114688070034504983549089477702529567456665022077898440181476463495582127545481675203916166112379078559821944803745386582108096857388462360819879526465104439664988125699211212690883803827750018350867615572206865133407139580199704965209362439907048575484208441035779370874073097413595099321456487916958076442938527739817426635868422635517720503229673110772174631908544377845402051443659051865243344976616040396287703739277571351824530142597243545223188553912456024655436676994724488345605622325979769929836329832827639206662397600681690516620819668910571199661650154128122035858856626029918993434575736112167687267112580370318339954472651468629687353091498947552024167015256862059822796363574555225470095171407014359961801387713173225167248618716329206136726985197357223073817686789678924953315119659744571271923489457773891003118477499915078586530732030476662907211880784998581137703906702791194814169087219344339230286386401322461583399430375943348886187284541683570187002615542366315991521438401530841358167676839659747622325073854186347745983213303432000105560172502420171718024091607258802514987257909773904138873739326587080119031366670258981376202009289612812425646662421728124645492955108009330417724285480976611119679972770094633988454367550056096759040281062237207570083863971667983623190016627320252621831818304350755920143894750042717819638615607697254869761673279580950668535921409845012953784130256709702058796043385798515394514190398862002089873911282494324909246372167725448826177188812574632843795289247271114757515796228951188339725069738063474997717807128147926495592989749548352790689406656177469789761836391412759648516893374174816430028644595961651526334516060592131265086609090461467292693253631240522514907051370161258534677267109419937102145138780019396450236072717997290954423667542231408554446869960556798738661329131679683401452934192502376759438492962103862164696982784359273597529349870644958083229139357813106762243993671019043421790917002207410894898914387635774591398591256906808851411732756489922417669191342652501505503849146228713680658382133962734832813712913291295444307858755456771676185463262340723107739380717053052716181755982168866717003470963758249332813912140773259879902460040301565248405260450017714799326545274951775556949458433434272799429849952698921109434349456383370349336356873565875114801232684792297089227856474698433400)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1372167394161502939683595553928845229730314,19148892559435392591072655008999947,11151712103540825691087999020226725076443998735,31140950614475461437968,10385435594884369820824174471326225,10973240797101630572086985925557503430237104682,51428270719528541311271024627934797075742477267231217835485772,309522645521136743473457742,33832327020621847998572786104052304,270825063190952745406736977,20446927153929782092425736781867602,696978713942564241822819398456502809274964,10385792165138046678268707366709845,46773628212524385550025231023449312197206785272407,51428050040171389024349231168688289914165517864087987472476760,51427902869701573424075583005713154212177130019094108167907941,3723877190198438969443599297127,2535592584787088871020418607720,3723878399419406447471489755753,291385954213817473924835947,309522645665370679878855276,37783526022810445785710,2495990595001978371718526413424,6277859095045923883090303713155435110738142508840477698675,2505867516734332337680407636596,1198462576239126330816802368118,1897361964405595053830297703464041744551318461114914119427480505004532547921554039,691536856232048340511687632346929394363000,10304662507381364878620179015969403,127326405927638337685378367155589854472816756413045885902354717690818001012547637758601868,3451225351548659087510928061421130669089489514632400809659646973225613,22828642208920745734100331122442268687559148358040764958540983381806229109645053733522,4169449759243347583309938174611,1897311298961018587430989252859201376635521302278475308969458273573929460632332962,231605383173952464286083073874975862829691000966055232285128633028258051304109,24771844671093680358048304844364707629543158533283082805851848578126404379734002543279,33832327020622881016240913838123696,14318407026049481629844376046253218470037203634,51428270716520405343205460979268619147507179058487503992302267,20609146729635817703698870047779517,204720583573412936331536860914469612225,2228535090779595582482363755203,37488324114002411825862,236623192436021264718125644604373084873,766317930897634753645608075864264502531704275268250451,37634745028553745443668,1897311298961018587430989252859202839029014205916525263736945199192776486731819861,459410260233473144847772502,25962722369331634563323470496050007,56375537992777484184415,6277865060162225144900258550137010204389769053261408414594,6277676489913423901878116477529877047325474449497892236238,24989077562166415892116873770609615,6277676489913423901864821357955455214848312688686364797908,20608195903425058517593006536109015,421299991999755997464746701144670657968963221812726333319540550655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9257551955177013510748537737466748628700194107039073209433837912366858488544080079480992798593218530464792366706902525769315300479415225950740307506234977708571560811544124542086136621326944768025770696318807937551035298323059722812788928167882579594238297509544262611410299499233351492158601797283946068358583050796110759421877732070337041903633791490515187888438756058242097389867906266454382123405541235053612495102507056387474778438346685489250839043388196364157506106503223927583774702733602198735443226891498243009145107832584008472149767872327966191642559598129178790124253127191539823766601879399374027904819572451560785015503753990440499379673459707692093541705716124349824238376567027379149850151528248730615184482907649422679102629810872004809594856947928331114291863864889329604929124922085029767321249236837591905973261660359305074229552439136977868792378474940665343283229975723865633250370066987258336476974202481616227147172519759357608681260397294839174003279333694246895079817553951420821464683162679454286375550020228721306260426184630053950497805503902152367777533777956985890067410913347913842313909827356321452996502052914722141631759287227107371454145414389525030895536902596578897604787231520744647472331119495655432174157036313222036800012521663342396139699508108731293640555070486157740864557090320555397468188481533356225323006016960662877875023880773322475766633347481455258544504844129892718406418926708465137307805293213242712987790839446698750122919692951548823616837638894466737731514834540408003963309074064036930304278732363644705810396217400423818723590540369752041571846800488324391585991207433633959201816818341724258077361857474449297757985015253580284514270226229735679801899180312133632584595028414544587101500416156452095752722738770542473462233802954148109394362041357497656732390243818284727010148643221036200736792413178585229647233401592595836987464941386870806484316622639267162146319519715463628286158462292089770525746553370199516734602631334311147743466509906992072584336361154820110412397517420927048980089881515659075768683266087167024662531502672579859270931550596887949563095035558048355538017649848661990228627500744086688133341356218526121784563511455038275010625577454510279967351370917320100978288007017374538903730432897178243473622651953518768756681978437959085429117688535294916396722491605769179133511631057580528329133783321384290215914975989020184716175508512043853777702432215378553835473471593090845521784467100614277859626702926322171002647901231344939862650526635716879093214364164385616151183086189525798692818772675794008695400099009822303719660429964404449360272153108718180226282219199371590755669367033595388629612500116745360404852709994916654553342608029911614306016980186475849521410432021658293697022746995068356837554051082219335366688601735458462626836951756477598390709220528474290186134583314460496380115575743401387217585443475400391096343583442203550513117614450020305484835482999714661354914290713758013767993725222436954123108065198039525958354748272)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766317930897634753645608075881191235037864147221916726,309522350517454505678580791,33650104151658129173560,217631442927400348351376441,646734717753039345335506965361599225067175622991984201510624046146,659898754211608993672746718822058029107037509917052840417412918340,666480772440893817841366595552287431126968453379587159870807354437,673062790670178642009986472282516833146899396842121479324201790534,653316735982324169504126842091828627087106566454518520964018482247,34535493830598265842760,370025925398298037625641021338909888358682340841028595074601359327687057648713,45169180346471928421098757487659898471315255466309004375413995792073796683,2099763938070932333387689929804,35422018535405177449552,421287737797597336404595681012271429731170145740583354161800588370,79750578122842305847671733653787674204969063287905092891225171,1897351107571985900617099290513222988160507701210842871998237911917337863871442006,2495990595001978371716375030871,217631442927400352914779224,10973240797101630572086985925539460442811182169,231611125858323157980785084066905003579171015109453152339891606841717947280485,3763492480381300654498920672358,24339485793635942417332294083849320,28272141500726619175538257973564552163953823277763022951565777869524315241,46051902814934679507144517560931199032025493826222594015366922627160386667,645089213195718139293351996179044876685663042484160524316012620908,653316735982324169504126842091831629210576721812328423632755666029,640152699523754521166887088631372825170714834887259784725966793838,666480772440893817841366595552290433250438608737397062539544538223,671417286112857435967831503099962809323559391721435212599081741424,651671231425002963461971872909274603263766561333832254238898433137,646734717753039345335506965361602551748818353736931514648852606067,651671231425002963461971872909274846761637453572465410605482683508,646734717753039345335506965364262224843441281350426689487548361845,28272141500726619175538257973742979906272007194526802099529454515298380918,3451189148037917379826447506538643616473073419850002730398154356337784,3451189148037917379826447506560422350947299753761693147915967504231545,4327492727815475284380460517109535418473811322907176199732365645098107,28272141500726619175538257973743045249792755935426516685853078889482333308,28272141500726619175538259435913743056252380570763685655251629258266553469,78746241845180436925458007346074843759102761481010345973558398,43843343983961699095165395684690204317584294553025937499023390091505708159,3451189148037917379826447818874321576118454985675678504731487381531776,355559865055425015927177773051577555269816809261929963868550660705652355017857,51426725805370768604076616563072876245238938353515619819629699,3451189148037917379826447818874322242111656731181928545463430609153157,3451189148037917379826447506554975174620573168514533346582938651864199,34015257186131936261858303336807736414824599397678134694058008513635724425,506866830380736831752334584844227677656020010372377837809139887243,671417286112857435967831503099962728302871789830063127292946590860,340173277391802455993001626766357849352951769570109811151300335408199659990158,3451189148037917379826447818874321574576635323022208264919179462487185,1897311298961018587430989252859202839029014204586972719681765622834969091846876307,290413120931957747954849649102632183846210137426917503384654501015441869024405,340173277391802455993001626766357849352943126667420703835011225944390988770455,28272141500726619175538260532307645330362339222998732609169451434560629913,3023906820201865278082068462446863724309467594394907569057995210983699336655711386,421299991975370775783563351511139417091182128412241303128293420188,421299992220579041787942322464019078643428449451385845112154008735,11330085346173678434774481190378335247264558250,28272963864667208709724825119545335266170324732933290680766132244429319347,34535439787402737396916,212688812456887237235283544189514460341,28272990806513325729831353323703271267637505468344476023221440687756979387,152215023827184312238058231641702214845,1897311298961018587431592541186796154583334218054849373576498094841123223383223486,30830530399284500837718460707810495,35340392586737810556514591713209208414729745842467765450924757508997164230,28272141500726619175538259435913743056252623959678929475296716625281985735,127330170026478197785014459876301276625949538372750943051154409306039645918048260079922377,28272977259073300845425784429745314879958112168759030396056558406820867275,127330169878260704947979187348486009023458255033765208232281869180366015776204707850628301,3451241809004688405817142732831230626880467250896030225135654358920398,231605383173952464286009409319441257434584454115634733330612327310048927427791,28272586379339740995773930600994979879735404281059560391351874872912293099,2535607095586705468466754137325,1897341154259363088280617283447610368361474721388915373440136540685545815130680641,290413120931957747954849649102632183922451996809148708022671066378999994035571,51427216215916832655488367500211513067711039928894146271423863,600660590148045576155167828249996737609301749499191278475091553656,6277775264040081273616288301086242807803437803498424413565,28272990837784541036449545692029130737517824273340940253219260328653532547,85080409535653122159773765935213784516,28272950384700503851920205354266746747613009777762419517291899766449286635,671417286112857435967831503102622482447892880277779514035356478958,4057893261143968886433790366277469348215531306651178792121607092350459,127329380943252380133637648064010120892381511013212267448614417678209334662037386677464575]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 11997493986660832146017840081287602087729213943119551443495381193696364371960403580408594624053453647443597074001026471572375770285091979480093875700371171220171919056297622476318481850165325071895798179616988554777108349213544013025045662650569631664824986400909204019479301144615164844030653929052211323736477962121951378815640341069816734932306670409826108100687141336476538896161172663794663450135803103671524026345393578022503526523689770608385321060369896233762874468781283820411023477339963235671380617692190192768929495253051711906707163343461096218936324823171575262673434788902323084026609315658770467561965158397947898272699237242513588341112759503586951329944029663208056892743232368430008697413080632478545520599256561750775717661475423339202906191902501483629520629304629192425593710035621140657546653592718291702337476248341258729992007498074859959980131933703377268898997270383332438690540395893698534115770483078778870844475307542259440146194867933644885120712281486462940422619416478076760088012931421016558113452902943182539397695582790727456666629162067717972871523170754011875300031371420815096349730784621866024799479874989535312254573399498346339676840935742958809455111120126873264573502988576210012316404734546893871896516686477131335911273227053508455844386088153099257038203442459600896851397254250114662297157223858070041386502626018110169881259228310795846455093544809867943161059626545529435589181686021230347621512592339363932312593851880512596733154280978161963810849724921943325138398980025776477306269773627226328938866489183164346065760860551282797056714498234493253912713205861626149299177497429855698191566519885776904676854711939980623448075205746702353872831440306799393869333425816493049456162091994869522963387709660964553206397224300991102828322770642841558258201459116068921911990574154479557836092521642906278835059657663544037967862141443129206323282570049645739046119813586809305682071605189548942722277709447750574521291550126069778678489007184853576218676154831823740286051054479745513190896461280177949955039856358117659664682918146685285155642526605765582763373903279480853795205712258630078960206348752924189912023024228630484707642464241673236055013940510939253528786844522578018847712575583781856637236850515970979648676408039116826928162015994596024942112563765157116940624761361366813468331209106063356567559069858404491762644653410128368181921841316589357906811805403679829492357958689572215871038909328178149419731016674862034106099162809275715766866567758416705907260991395625294395754041233840099134732646632400537226857146222745692394416753831530454895980870959635267380227349841803357845581975707089734998995071684758144013630867456730404589866402645112956789103220730143353211679977549196177696193199735227278424142092138753036614410679622014231643913333138597009760722115131435027261547561379282258216712925742556120610771787656554495837503822598021469108735876600069053784229802990632363641765958149899951322969795373519571841126566858521093268899685192751349259432239774966698339532405890816940995209714921255640025867317912797773592354104534879777519301299626547027811540568172087751217350347040859973225886102154487053473788160720767869)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [25962752089568706389860177270451741,2535592584787124932802517708318,51428123573016759530854367867780362345805588357908910499081763,766316469351374136327377282182922903183473740297973285,1633524184859885214775862547005283696029222,3050356800613450082207563689512,421300193161361421894398451811582944261601724940927010411614481978,295012731564574978445979195,1742414544708791609933802768630741971414589,35450820426264373529644732556473655261973454750898072999661954425842085438,9991561500733936640761636538510826897536593472,33832178442429691468968392284319304,25962752021863400093065534578929225,28272977366032101530220401000933521214259689584357744368899578542919822930,231612230582534975735565524999647316556992719792952117369925183048631783829112,28272977366032101530220401000933510321897957259796783441951665830929149578,3451291182378240713766852602019000282280297881933476947366331479404174,421300191665523052812707301864046977905524806159357728799853555344,2535592586705766480248910163601,307104350925734969838972563,2535592584787070889605378649749,2436557382677474330521583988374,33059411797997385592471,19554461489490527630727344280219290,3783299521305050683868794793627,24339891873029890508270741239017117,2436561008569273250905637695135,24339961177118580614623372737949344,6277790239317188031322755824033603312473252869235327020705,6277790239317188031322755823894954028073290278446625107618,6277790239317188031322755824192059637501781544422414921379,6277790239317188031322755824073217393730385038032098995876,51427657640486404352596015710888926527853920913254743882346149,6277823170238749223781549295430682924401061298166119181994,276876482852898336198143660,280504588657459513487666861,309522350535453520957976238,3451287879114850206229614754539915630090513581476069850416900001935024,51428123599942368366565237156648851968897456916488388265029297,51428246235520675859006973141584664454105207960084193039265458,1257893372483076767402978750131,3723878399419406489252126830260,6277865077700244792871760373386417753929221101566198460085,6277862089297269549416765518694619879750892735504074059446,10385792173607021534202577307348664,24421288964529243737228144368987833,28272141500726619175547250228878889505575972986315590851072338907397795514,231605383173952464286009427286778126277947749732482640578040249236946871561915,1350403942564537838235371602210602991922876,41525058275366510741333206392377667157341690267019128443243787035620454077,85080734004695224972493117330371522238,10973240797101630611707111811769702385456688831,15542774161088664268234663758506285288179514390125108932963187922250352206981859552961,209388625302681265011684161132364655713116608616525142920498569365809139045171213389049542,156867727846904408840717657774124084936,1306835835978411776659829398404818900102859,28272141500726619175538260532218442349565620532480885047570923227171303128,3451189148037917379826447818874321576848265193795492073942754907696859,1328619227943772031500840053561825533800181,421289545602897127768923443464662525548433331626975145649381486329,766317930897634753645608075902951899790927472366628754,421287737797597336404863458757973255738397952085059043537581944724,3451291176552354546817277588201263724535540162697341505209497375649685,1238076662218841188254977273752,10142274488417794773575698454851488,188998372609880012683313488959751341827830665262260813701985813122349615065850289008324513,231605383173952464286009427286778126277947749732482640578187895266922332073890,421287737797597336404863442417772367670164679785033815070883098597,35450820426264373529644732556473655243364262809909250779008655583796441063,421299991607425166016112209012392819000592365088017878761488691177,28272586346429248114838745010460515205269376549718790391447786048136851453,28272141500726619175538260166664431028681789923934168552833366472103211007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19265983485445043254988772577448815179634720864729900858416587916193790949591275161254396176678306517919266727820573074877389020908946783441970441039983907503570242045188138482199051392781010490673542847302353496682811453129808912543217045014012142568877674664407731727100937669989590756233905086570928614564503596916129150934386027930914734727589700371504181233578840812853865740612417284977279010799068001617524437436675743856878130758145924030251264384414078265300859869083099813172760793260217773923134472984593894382415325117449337295754972117728371764171760325475553509471276968406681529370395933978114974547758633202313226629134289238762776042931635171523567043936972876222203486104954117309389690345356445029535560607977256561669007399066932425505669442244260277090353959070012546607649231574112144590369868149206076176783440580917534663121211440255406934413056028635161506498384260016882486631676456241474633701015666165154930011761729564399447974787196451347801817295478206049659863081542134783792047508043118797509393974494576272585305508478372372092628534622483638652418429202241794887376988981578612844815940995901475617078752267208217481628143087948646622179872292743918755097311750067495838173676238420602497653689385962005291580358463582333708772526899504481811435387862184957988011376639940369164583300465750654970042341584673108870801794592551576168085096893321322232310115079088332273385164350024909617667030568278681480750440998912951174763924391801596936609225337248541044795265603120111308667760784000863477213803540282231968315125109798706435344802102872998271079061465171942976238122955238745377173385741986734113264761139237273202714908167169669070981410047264711625074923334270675149303369177329034938440418784246290489990935179054187781256175995519440274625840238741581409973597362541982545434394371666142290630295420697337616761643627114587456068056367143249210314029487329213511658130164550172070702485885956927485392144768477496035944565874837532998747001359327684562744718250327619274258330928723214877896703224219448062446408142239088714579682991018406644483198430174155109969017748622334074998457147009531651959177687368930028560838201947216503029977106995877145175244334003602655062727319472980982227489235154198897966575845768155290800540373870415491605414876329817033169379981789255199662717669566069404704035721191430219231658137765057253596316144550507803529897144432538616872567732733344127543767525018650476905146416667188294892587727289068425923418842849665228616205493326547485795742714776696121671296731444518870971618526504001571229461838619006994521187992107350582224090570367075268122502495458200436431196639832645755825343045964749095626982419974620611326011584065913099122850281597526538480035244932093935025398080174173601734594437655181532936407349207294410287838776187317629877100362769399004983336044731010748587489355615456621895330184789212318237713664081779916028059888445722921515477248082762245015420070482733613137289764133919438666758443713429994796097228846324652960353579393318755773389404182683912106231594955072847710089270508506504044734985280884227827348971786)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51426725805370768604109306935763228470517931751827596676870193,2786699488393645719494669326470003136523791870576528453481433932663478858055331895,1662411352865334583863958363948096507408145261290988342273244713191838718981229284773336100921,1548274668420137063901704101558282590420983063592874549174043935718347179378109563961300103230,696981371100481597020858298937996603207743,10304702164991035156711926851219520,2535607095586705483856695701569,290413120931957747954849649100073976156048084967478700642777015829554153697359,3783299521305122719464814522449,280503998127444381971787860,51427657640486404531007424477976003727152250864795392987279447,36454819997761696739418,421287737797597336405264904838654031365038087497929027494437892187,37192960009647294951518,421295169984134743468096369371377722461625831859571595395652825184,51426725805370768604076619223476454516876662430333905497010274,305892030851352330064146531,6277841117842580801457419299930709359412059647395620630629,421300193161250673684781804694734667567896458571746983262555123814,51428074413419717553249050170984859382553938361602653740249210,3451243450491802533666475856731804016334798375497605203605744264163453,36454063258862667706494,20771713024061091267226200766689409,421296174957978442649980493996265727685557609202003105244368515203,421299991999890700417128431834566352408728019362468118865432719494,442483380261466877296324743,28272882986480144516594528941927272165752026605843729532742303698014613646,28272882965085370880399857695456058842120254206127672403798469916530487449,51427902869701573424075583005712847192167054868254270612746636,421296375187667937710802971391785933567358017477033062957350564269,51428221697616646653792972601204600366080195251960732648911278,231605383173952464286083073875341327463785915289898605172912347074112919613871,231611457209504881852312375188230759719619442649194117516586893509179063677413,1043088753646118633721540890343008286707216663385915580051713054585730823531869571861195796976,4697654129072009259250485661366537509578465353285930853402986356575277202583872127357913603823995727899439615]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2093385772796277187580546826705875198605310390467872546341727124453577561069345370830099771892386451185605036047607012271098114694561502108869088932708948947559100959277146442884184313324963346972811020167700478944601644600402445219350561943878810397759168254586273685717591291531178037900613329350606743142180190614413179789437823449668689047075200030758322503256429700793116675013917141940734780441845023883402623218132691576814340523518232143072228862523615873857999546038214836111476575875936650090829767865006768634241163956016375026825229963427265334427147273814200442087629731419553334320577895261638972050487883156736981527278553406644351389427868700908867911738199494066006195793915946021010419356094365778451515217114393364795680261221797214039046377887032604661442101513621737396120597324196568089489285401495092605561723176090328410514524397011754212993647098535388631015259724693078263559032832707972305134753870101351782134177712839485207603154972364229799208495120203118326260506087245662548702048774950187974281300622304822010257134564234525395564827155351194591211136674834872140275530305038538049589448533439431616737564185598681485954227996751674604606617751605343716397598681969387461811066885261232661799717670791809583808079569981223965515771760759752286646651107909146907152728359823239931906554110852631805911887176440498575577204313965585875789734583357170952072827336777252552001737885847961456822149722010283953438386381650902072240926724855902083784541337593199630591434364291611639708820443452846515564443136884436275711845538582545386972650881652064262332349803999368452999131581286057911438728543057393257698867954263478144846598096647232543926202726869829405474335259537843055377209758026136104107839608101966474576485836211073010966729584780889793902028615102611811587427518755045880958020732275925209725189197398527802410477520346831938583339179875858203387933867273881288786765694022089187640931499651793983474863855096306641876653411028335913450302371552614471849920287010298408855383212142183193101080133801162055101826351874029080632667669619717824933116007225815113686337704733284995602042888471115367797768200857143177626955153170845843720124412646930758410926479445657463970954081990748524628137627330660545935506815088882984167309471442616238068168941870229636671560724494800364063410652296423541028857761988738085370805299161486881178859132261260915224507459247219027867344646474859983388084591689018625701676112240618857146077003659390503775145411413164668794187086168929268993396176880659200453119311550603464097060344100376443848343122378058937470570410952073085206987545529230513991612442043803294012013093200301812765010813082700011265313290983573734539196249824666738800426734673457778085866181303415908703310022845067561949107753531890477674909392894300924932261887916056999432853985491164124036652328045213035979112002225705494974703956307133885718787799147021959740883761507750985)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277841114919399115386846944700300210513150389226732172035,309521760077504773130826500,272037974930653506043425548,28272977356166507182063051388182236115298679810390035151853173882905080711,51427755732175102862546447021028531181384509244140268062421896,231612120114239083768902396567843431127935337275643622816273129645214723388299,20771713123198322489190257431294866,15542774161088664268234663959422589657325684374868174960533058699155141767538376881043,3451251684643919731022140562771609185298213869109138486913370633974676,28272963785682186464752895556558156776647912423959327046068666558019548158,6277790234201397077332652601567016424264688876595216036863]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45846480702909577049282678856289541546645321714807437492973381137047035297009212876563637890207907535809511554027521772387098086509538866420493103899077272815432561209003109344295194990645912265295935213540407861569205772988265748741737284112403421701988421278889419503823550500053552698966350298129285305603563119340249344941780862843836111787540009597097572708898648248426987714810296880073105637886045355421804920957134069675540586790822093614978403230025890567716453322986078034929895244745207760526429476935153797221880884499601560763576672753204339875825885814234646852270389663477224218691126982321144206187273871822029110922835807342700014118504762797680999469800882665566743364099166706338948444570318949748957207630495963208795752143009438494046387089167610570895348903222643465441390862208010683099461187386984607788868475186927865048867426807031211693281104340525575852115264135031849100930986411375611928258259808709295263265537471416352120066732283971046896636620554896247413572524501707639218319684246178847262676020454557479288122990491481591293404249766493640111054753519960379562014967810100483801284375613875029752993700065245304735259485214892318618631690511791772737191652170982699929736505842598812762921870966922485413466252181964227238597803152985148719091759162650816394952685923667098272379948964065140338393706302997575005460298086131474367185261292177467661521077145832460488365117959715168868203269189138377495161961160752825811725352208215567618606289025684715863184045908000891350767892067424287979579184719300686216734793295554402110350492612069402968365625558709382107888949532657451894666284588057711316491317033989853798009874298026645320500734869805938412116326087891458830495638681610554080620031119664200965362083157265983917348358505756938802264511842723465432673347940330019796030539348518588317775453939727464314502652585175158422378623817495298177610353142342617606968773153666195964872087781337296017872617998311929212649785277722142216519268312754018874950316931442008049231780390470219849357284595395450865411458215546346808360278038862484846237271730956087483200827525710497470205436000459610398794173484182833066294227320301505250850433071861221219136974250076812488724311686516325943619829429312940743073770335256403114142192750935194826985455802785032478581613203330699118923276107172568273085928174434435975917967503652388610786576676343916863743679372025134074721783399528132629244609762165745621418901499862860748873996643142896485217307363231432615562236001004830707000040890020392563086355734923184778081169662196739611297774752136333080309410348465732038210678125752403852991756516031716135659915086191822528622462056721086361660951135818409598754250325987945590960470756040985019075292565777343680050496200855712311439194426270194754431947310082360916176719301129799661064920744201056)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766340221518300411314364308549236155003551330585195549,15542774161088664268234663758506282291734399789904208822474483004749480107130422735951,28272141500726619175547250228923501887669178805521275421773386503676671314,309522645683363088961090920,51426725805370768604092973382637692248334255817407117419885929,51428221532991640678579450578132953523173119305007373031847352,3451289533056739598935619370643873090678892007308558349425527944558009,2786652440789950879137098192679344285800959342714973567015417041456714044047799738,3451258267465642554905456814838041406269288229526827661616201805510075,2971186667128732985179490137532,421296175080628973944940238782409186270762622579182363150239315389,3451289533056690559076484785153741994926268591373787195999048153609662,28272909951363928357902110695049641516731780883769617955766172677741393344,3451241804987245212460433567936356245582140446378084830786825415833041,187009079664240866114691959967164009415593430282003339559634052019620780808962101570614739,15543241068264172129454956140245668278652741480168709487549138257800812249277776279033,127328713150809819159777040840783689019537050025221438082897780347513632172100435162445311]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 312172644789779254894255949404703794561678321129204472357820623614735708662086583365152055069704938921179642235339901649804921335471672292718886217392311381057686588430898248368861166728782351951240871082122690150345882760384089590249729631520044560208196032942605239968440510808651974666373544236829417245060374482151571773812195172508982362995985906288495371577192249468732199571058278241018529935849730951608767569906499026716145276723039622268467640105487534362159621064736664992210462666654972453242503568067698954238247037140760124578248469181726417260348507524947356540860297263668550761834535977778152532053344291574975448348776967929973619487218498058504341606049677244205556843910962015056399715352496458499593522573298179369292263888426826984931973562703765778168911503701132695783116259792900937931050554893819302078693309282033285842580506368619942677999998549764805628251261271735201110339424686624938650517537558560127622158306851618009208174965502302222547915487509526124571224602464320335843583286693034389091073948241072993235869381670112302086357511270109285362973608348199789600615617434823364211462267817387297472011967715350243259767534834469949832188548531427413196691610272361918523832480440655241921797429108886066169825340323981102653224008914706707610788332508774433906735499767986534357864176792972823922014689010288054198955126347049496047277985339861082376842966006718515328716606210094008222637193479549251928874995562220093927368791268273417838762657084222751342249665075012063315496042277239860777802414987094765988331869058588178303607408130331650597479529316995949271617033556106254877230733054326951614930947234291306866148559614850773469503213651340038849313236872080239750585187882190884171517768149210739317563152754977692786985896591432829290238449180439893188497552981993299947959431917371113076662540025470076004528416150748724117849902090176389699429178450375727074417123602011222481739457915418560851298479141952083620713773781975969511177365555912189021403643803867304164847408816806422886682924480373043096159664603783771342666980900732766512658111484520311208109671150239590975043462200973522423501161039833913097743455467652349147762461385070529425667472515985716795946281194623695455785935992763686502164162563522509186109579414652440107882639584685551177468427618917246067556432760020265150195767893633133883413747087874489561510695467599693440994429509653605710678028734660560439996415404913128146669018923911464927389443055559365828983657813692144168374232442780623345100597143099906015603038825866198987180567803258855294575579346487594951397328033568479473490991160772517194668828591868259714293414358502805463554624324027994690836537663383727795274121904301908222755353534732581598814763250177044163890105989539356589478416765281456633701052202273178398060004479019823612704755905499141934)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [12550178799409282474596975197173087958243624246654934629193890869834210690213596600836331817317908,15543241068264172129454956140245668278652741480168712732764385403010929207435561023025,2387020429880040892399905584691,2786652440789950879137098192679345748060909136613030590592934303060011536658380343,51426725805370768604092973380771710564799335300196085426730746,304684727138066730312480509,3451268139689296753717027687419938924731567633941291632783107766007550,231611678348552993829870688748916218355454146751126478777740036727740423911167,3451289534462810363714435407848247429521380536834651479658275009378050,1897355630921327616376874822461653621735794208376284636163242851419330180300060433,421297581494720652073472202443081781754905224725384098057645111059,3451269786801307112517790322071788317623327528288449582397236196587284,309522645683349901532935957,51428172570962218384315920491419916065482453541181502002214678,28272990841075550347263360724935131306946736816241917840723861121333638936,28272734691963934294847304887185267660829813327376281692326830177774384923,3451291181172669333747930676223772059570355382501650590453078877452060,421295371660634732424476580506655761930412517174624896490153096989,3451189148037917379826447818885213271694763901774919322561004092307242,85080734143406167983456963770077591339,421291956108046225487545181995371726830891090282440278011747940141,3451266496595489828785727590229427445081176518143882811755282738100014,189001529921117895622371441547634348460865568040783865255675328565563429780741351382005557,3050424504739119251528302049079,290413120931957747954849649102632183840752326870536829028262806044993007695791,51427902773919140573696912039436198379850391465002420742830000,421299188506213939315754708431887048576849891121820091413515122668,696978713618045688164392671673345446295533,3451287888756576554492789036430569031511304605405429348954913492613112,15543226251403964571453704089703448937340659241660864165157073523990326560910459451391]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8750126197912284615564309117657231897323704387918979987206235396841995610051331719183191578056482801187074974375459586575399559346348477298183847272642566790328205716630938306008711491483581873582179701801136922957952453667932942104487704416196727139984735142058780965977368422899605589065632699266323647214918393637168078110106182210229530071511504963437217482309499170405360092853301421868069107257290718754378508641327846978239964229434939088493576517855595035662356890822317340071160655167681621930184888835437066095063255806667783179160283455017281609584822906876011039454017723275306604698281013142010061332509853688441099831602064672346368561925109243862701576362993845123244177435873000601204213114897828993954229506654124443313929223976084110493745334291636603458570951552070598261607278171939431818378428653283446915327373299612195660927863519871617625258313991269353825453025652580783520057962956449588252779593435390848650027339419537081227509281199574087549797183856676893585053012635334130316429528614224482704285375748279336185830848124721078198338692560047977200268680947507387656395805753530688507539918393341302122067021206418331209288008796481890980113720727575428470714031127766958328313278181744935946740362481701675902057196863861370422174507469575175299833867869424036184252362388078322204956104894297217074801152894479628850595345451790832250613034002447330112486535079287039980514998387085580905924430571524708569207043143988323365803914015685552226912295585589257005890353625528157742530943108928741777250943181443279572943534850401700526555028740487066557032785430991243239373571082566962422250114181675341262261841506363323069917143552363404185768280539617174807782328245601836477581142309473986669509936952263833187764047684585586213010909377986761910812751948972886681955007945685503518763494964564940756846434274369788703868031398557916004542141487196449849895631125568277268112931035124374016770696170070690111986257593322132772408893086903018009284726766746878234199174570993842997185960982848086193867971882242553493549602311906895920687848768910092040795377278748863836146956020438912804523507255445887912230503768437624670054311912158329710958747394359960784040086388957335093369236039377782190467705165338847463658788298456773043615684246265780338815544336919805222067228857526042917262397462463807777745803671497667429920775072195653387763805473558585764743052451555615397808357940018448938708946817368000009629834223305202143167367881596078129478128521399471933884186832191849852455276606451793670024344466295132444742257537396060271797602161607082949874228641117606655173929378966301097538305382244555294964223223808363592777076475158002350701509490359504777892840610451376677635118292073951095467159705125502055983933543130766640371805749235428325634734086151389674324877301015773294530669360972895813562697434529536761757900176496204648695006)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [22828642208920745734100331122442268687559639017991275598130220490920177124863174588714,380875690648611025629514481140669611932800563137239409856276650586338201614642,2786699488393645719494669326470003501899369996648774136644922494568625904047241524,6277820162831926339562611332938989054727452505776453499213,766340952447525038354068613401385173553176432845175118,3451250038134927986581061688852606796396520448295028203401356327696731,340167535111881979576779841254813330594110453149130680700444633093661866768755,189495695846289799325468871207898015521416049603609794674039449630717598412055624001960315,354654797646492288554348728906821995238292149418965742655017815883710276090243,35450820426264373529644732556339850792776113005726232499381774847226722705,343786037064783181782901900005074444881754804808675424459436779230173888166295,686226827128748290347226225747632803623776927824845950018271492526,28272141500726619175538260532218442325639110920542617529433141565226662320,421287737797597336404595681014931832635980641428660239577209420211,33751197367694818747144025395968448,28272977333122010383796280157968094498084613793588366527097633870822947274,696981374021653712682104292167166415256012,15543018717599967619981063953421017598996822833367713397142897579091296834766439758290,1897367392380431659184734858059839667935389721192058936433014874246649140285815295]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 75676231953344006971537411320052121463365263044627005810883835485206994982610754373844289297235424558817479365764075560387268558399475906939141406949640362252966709773993937348188371833242969674277166868907789721053522929689087029759409809770165870000156674820773017513142035785752619367262483867472212906011127507596790465752410796634227701128098109243706680583284309446287015451142050376566631969390087009371177825768661259323260947970152624660241792970872389708692995027547121366579074918491718486764522568856937515890438214814329975225710576381852394243293600516604352976790476913306170782853505555830626370346487407253203971376112965787224587417872527733814735670213468781282750700827048755860513433773371036799688115269115742872774127887217334483998850134843481328712261575325177302500299530985212838578298183990724340724738285784575684811039422909308782638184110592236751649134266196373076082383284600748662348568865284326630803384417531351345942877136558297598415042787147062010817571701846140977725866418314483475562153596539821265502756828996984039998806923381884064699284615522646382948514316700239549469654621906128783641364835001621192856538772896861851534950837993553217455819885066205929701366029274740948727888964557786024259142053781966769397946401766823681623896689812128169648436547915727027552568133992094185128832725894218553362596594002447992147688507366267393847593187976456232969305135165750345457723755941778994517773709871331595449557295319990599118762609885575835838858967066946532404551356151475336449086191933484246208470351446781195136288154966974795098044281778558956761567278003115910961569035429391917924077328866231475971248345694690259303259658807767933880858593075716832594457244137534765064141207432290152782421823778830438661353008508070441884331785728934595192273959185396700634852999661108186944820057468068483065410610756496772061795830426668175061327951279470476991890938751470788658468677918194378728090952531170056605499434509966764112943461700716779547843411524375412251030936089239240577119969072368693291818825826905977983974443275837605403363928992451801324068780147175689014092032673013506367381209949564190070184881211344602796999002697168889825329160951343124659007658993398431301407347854836315299891343407124061103328736923357510309582671230367607651312579748479220811339892568253713457871724254173453023641415824162726361768948739270758474583140482080989310462963229368458141421634326388212134122713392716595723844735089709215153799591642762442790047674919055535802104090147000323247523199914272688911685792760189160959720642277885558805315670461578875880324843980729201366560923293381425079875338744152060075781599536128922519526444020619678116504737635901307602084538387729820533572167697960048868866974156488610540441010386018690774348351366451623809782818327968258193400777)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272977357804578743614370790158675301473261934524454781647981553413700141,28272963854800810671851019061510962798409234551717516876315476073605151290,51426725805370768604076637168297865756647280941154179841014331,421287737797597336404595681014931832635985477131938698093908507216,28272909954654535713513528281810244659412655515915887661172796009342745172,380881433764296430946600801183474691957615668028054072397285197328053676456659,380893470409925233689846087397698503090004742762101537551437400770299982428884,51426725805370768604087528862576456995724461417901906258213704,43292821978331578192669522571633544340612970252822838751049945922019310410,421300393685355912046343312419633639654953718867657459332142775118,421300393685343939424930297662927715068804107077160437932750715727,421297179612979257693222285386303474180231542910209885810275040080,421297179711058972308639172321237683917851330661809189630025579345,421296376094917270890376070937790198730120387932913342503982119763,37486108081297681333077,766340949548422716033374282088062311220010953378544470,11240593826535440930985218007192414953067559767,33649041181183684426584,6277865077334869383539034643528477744600819121443834870617,421300394028506206058566247447974012077098214394830297693592402778,51428270683597158003670034891405095953385861486920343917345628,28272586392505585357726079535636953552823381689025974999201401062221069149,51428270572848948387022930673228300900247498971052146309380959,28272761658491815568156818516541233655384803886119976328493371740100934497,51428270572848948387022926020930315653041943807727435328174947,421299991901754106350060670745643270004357344331497020776642427748,3451289531248640030059355588407409533623523305847074430012306345605989,1897351107351089551269919163323556511910581786686584376320861481119594615485152102,28272680770424291329631404304721126683706030449773029378608029112527141735,3451264850086154784394695663114319758842831115013145519898290142755690,1267796896192209237516976700269,6277865060162225144900258793872599434094144432025516293091,696981373372111472629845386413493019753445,51427878367744639828702629733041907746595916280521235440253926,51428197013062986824357718174133033456800481035771634663734247,3451292827882798028985852050820407917494809127056294413883398620625899,25962128096456822802563099506818029,51428246148702727383179855275446978389906089257560298276961262,28272586392508598366559065142403572951680547398059351811030591263160056815,14273859950254420898362026700641912360295906290,35450820426264373529644732556473655253999709418479307613432679113346169845,3451291182377480449300450449692747742552090908386352225519301456477176,231611567920525870506414691982847449604934513122335636972330667260652110658559]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3443399262558137020690487990119905382816543709930954342109855522075366501323794482355283472006254664818543564869507327690432002510952413291063054530035317534606131771601645462419665726727459095670967858183304755447954660955317174609163843263653731044068445415224565594931799475289890936586062316103513533641795265100845108804323728743117981149683521397535413811441116027231413070995548960698476572928325029596511350257015779956316835747534415743138593570563037138132307096845372143658771359469473381919490991220850794680755985082329540189942338995925643141221062197737173440344520150265186133654724041577949484358151066115231897138822144207275830546021878802800642703962390866726160882943038136170036979534644895500822832896701218961188097422044082945810330065054461173012449409284400947996474805525269935741184918108922918032681007917767530473937043474710757971069111303730857302476400548300858023007997501450388686123727737542699816728547709962441483899470934158723989698824143744979161702139274314251163773048283291109548812188275428103786853891170327861264685805391154302977437045400719359992913693525780126234928324173483748251387683518346028223380101599707468853412485392244790185322547116088184321690934729898467892058053965776972214793772463116753531699221004657930545723763204639560681316318884206893937277920601515908654958456256544604268303997375502167328483479310684325553247471357922696647603468811850995802007001617799918924733811385219554081533180150174426075725838784916238329904410044004579993935364344900771920332674468584262402784527909952889605922754327054736254749863033615217353541793981475839250840324615387183419457295314704027275063205284104688089306052306822918088270527705444163758552380044635739047637654615296318000258411656979696685786741805539523789305343758430281539456373334943157927494682291836542928034406794869500286270005661606142217454274049485896682234166448627338966894410719183362241703058491771872264884236229621005688176991012681444688644257560336982238953024675265375377725103341130884763782493854762932813762111672214758053096143872591560747101704444922375663073470763769076386274035304309771934943251511139494378150521379898989328407129826385388602134331529343735955585405896272885966010382083946004635873954462616936246545710646805414454997915986565028294206429628023571108004251148977492104161502369607529380659014040638771030292517526969907846599160898609255187563443615353389651305831893776307998910225067401929335862865372113931064670259921673271454111633467930607770441140032399282238086226030687175558890069946836682462067946566697784174480483990166901650684014418654367220866474303744849326578236571504893068200181227711065509891846097414015220461013890074348209618690415597256077296248557261537361339597269188864281276169854498832578401639345146271146989820124327020279226047179914964410097008130624415589540719388441500655190519623863720186841212263691455382527105683149174990647017455934031075415322262027513198044215425802550534987916472761248630453855605160665957910847302)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231608033781557193729769968776936519482393542709360009577274340768608552926290,35450820426264373529644732556473655263968919386866176660211232065448754261,6277862067006871891211082069040041177897983823332863032423,10385792179645156513637660393421988,766340949726834124133332342546019687214021349290720643,3723878399419406489255348452740,3451189148037917379826447774272831175892746749221363428074760017198478,51426725805370768604076619223476444613357676456989000781970835,315254232103630124163521773702143577017582613146772737473520809000392700466902178979552951898266702016736194492022271]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1765518078262806623700564838285761072561238568979468690899709574389452289941751091363719930463812717214390470121954609513809054149505842542028371141706999201984952890898624512730373864230120480790531846271915914098100482115196256309446163279461787358392376369111281249837696559209501733958059325781108931265280549389475362659596585816230369682010857759530830879818660181514303127511199217671888446851608401187415381215681814738586368715400326105863735391487600343368744581359826190352460567494000987238357948270809297540308690531720168382321521161038740654344305393387270968523404809938767527368377421442871281382375004527543663691775284226346563282441250554399025649250952367661408913674234292886404318805434067234147563899254445606300046778311206818739600381161870156435788713868433450906741291802077895188313101068790287579656519652187192506815444217264727109816956028902056887208871440592139461209575820604053597390604299454626773690933411448813141389621163242691446959822884611517900353116993680953984606260100425285978099716314518958756436088235132518572754468864735180567645444478080567707851773727804445011475045864425800426902286560269052268666204438362732034308962944713210798284090324625523988356551104176927677875816280870693104317473533920063121631903605769438125304805667129986356912373003734536760213454849120642453965420495012534850588696178887202550553373267045467004202465165479960085051833022331145508228693757518986158812316595328705421453136012718538334771978880607642152174176285264640208505776519890497931038711256317734968069473125215707720188200364929408421916383766212778582613304316418328963013853985554455342847312280495344970337660250642482060913693877058877573099627435481107302410993544101346171604296403719265117920750417375447377742313251980826367697063466087482158125306863876708458054943780274095607993465684911431076894021461549613158178825424603161660109729298649154364109023583147672780906432551665240703576784982979545632416665735578279517188710065047310931353848407055970975274075737513211706211035987556073263533489484459699140697676590197701412115597848882025007361468235607364057275246194208801416309046513913187340901348561999531318169609824001156990828207132879113493576281985595833495994560819895794032305851909782829793353810175559561219164774698946243740335140647838905986380324375885431044737154451715861819341292122117134230960950083536929845010285898122691636382712873242814037170039587936865651654266227698852905171607016082877446078721134404525414946444623082301297867202613810762900120651650975278549290889216678713776009350946291682188729753183813189560693979830678542146541453896775069847629888353139152569136920587601490704200276847607988926132877788344991902910939210488567308151162665948729344830586834550410412082989900372849699678663980403527518867690698206448733242967867977649859255687752726455631832336870409137362908010209)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93544669299027679888379892073274475406702182055931]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 508 s23 15872 (Replay.Compact.unpack 508 15872 89461440176958411086695721421791752392130635727896323941295220596189165256407594289133472832277472488329725620620881343698414694209941013487532474633316718893427362594607016539105534921177104178118015016442938908591257656460820760520125872500091513799172151150820141816684833150558166990886509103317568939118386632786123740234428517302046096074353258110408865256632045728479321706184568719190065745009685421650931784780416767846109462618525664024832910394992917320278186726882243029733780856475848755969725796528448667546597329128547701848956983971815119430597395109531553415130661796323558216251424357297968713526883487120512249934072070549422603678435995618158577558775161711537252289404405755429032182695770631048120217913729275335184328756129877348527355235885251704843474937717844229195279772347156657640914116231628229671368623596951870767670381687922430596040280910755147699061588780248642356448737755005691927585963536052103805345432001794531930932683571462600529717199275977645479135390930602091714815036755545871092603410216115028473578878886363896518803356820347749845625924366039256034105745514457742365035685626186624523600564032003360868465616183803351724767617760124367435025409142383740933468339114931379688993407026339048187331161124457402489943966535574048990925049260020007929063417565770993884487355774435625941720815147238634060019099084768304138356921946879958496225661787116014682199134573520582936610937725228599854565942736628144971360451044301086846190790598666877121536553371310272920266770516186239377357864471288337092945395360339642776879534248563520282204648071248664984236456146563312001528239971419591774382381345627728426303903689055290906665542496880045266779764873522020131296150012718354747332050224006649984075882971864759162442131511285808409023075556794028299024788745959652073671294556425098676427604034636384870508188387365789701809534456886854563299588064383591260081630817766779320218153523590748010309724580952788277461120231757440217834916148964069816994674378127706535144656563827939932372240792979794237496224539933384484073052763451943744925713569196431997314076487408897506182785170543474664524660657943903519662670042566684939542474557727033184365067659510362098877011633883124540052185559163911222792672007216633844877501274262251143543444219259524596638257710173262274465976552851565557823066709902725351297346151575617549476094233878997515875047005527276156647393111522872407203603542097790260646394443436725512111977141588394392789241296457291879322024211442077288889158257286350474523166287016173705703511872134299859466223372765219207324478600177972449740407997812060142938455741831455611336603503460733241063071449014712332691119778064194089947663420513752424184806048590085096488)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901918086011870451789365963023852798738432 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16379
  rw [show get s24 16379 = 115792089237316195430448824996185360901918086011870451789365963023852798738432 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901918086011870451789365963023852798738432 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901918086011870451789365963023852798738432 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901918086011870451789365963023852798738432 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901918086011870451789365963023852798738432 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
