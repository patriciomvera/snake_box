import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 44531361898505)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 88520417992841) (.fork (leaf 97316511015049) (leaf 114908697059465)))))) (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657363)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140563))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 48929945346057))) (.fork (.fork (leaf 48930482233365) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307817394327))) (.fork (.fork (leaf 119307280507017) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))) (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120407060603027)))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 8043618172539877081226)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 51129505521685) (leaf 103914654638235))) (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 103914654638229) (.fork (leaf 121508719763613) (leaf 121508719730837))))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 105014166282395)) (.fork (leaf 122606218076311) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428711542787) (.fork (leaf 91820295217283) (leaf 94019318472835)))))) (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (.fork (leaf 55528894275619) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (leaf 125906229436579) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 1368103))) (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059)))))) (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875))))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 103915728511147) (leaf 130304007577771)) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 130304812884139)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 103915460010125))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488437388) (leaf 1433647))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 61027123585063))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 97318524477583)))))) (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (.fork (leaf 62125695688745) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (leaf 35737416572945)) (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849681) (leaf 132503030833297))) (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824)) (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739))))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))))) (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 101716973740181) (leaf 103916265447589)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702322458773)))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 101717107957927) (leaf 101717107957911))) (.fork (.fork (leaf 105015642841255) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 136901614297241) (.fork (leaf 136901614280857) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 103916399648939)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260044443)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026781))))) (.fork (.fork (.fork (leaf 68723839311931) (leaf 68723570860085)) (.fork (leaf 68723839311925) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (leaf 103916399599773) (leaf 103915996946589)) (.fork (leaf 9298023808194401697964) (.fork (leaf 1564735) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 35738356146207)) (.fork (leaf 34638576082975) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038)))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))))) (.fork (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933166964805)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 44535120453641)) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (leaf 5167996939)) (.fork (leaf 6107553867) (.fork (leaf 7181295691) (leaf 6107521035)))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 51133264076883)))) (.fork (.fork (leaf 51132995624981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 121510330785989) (.fork (leaf 134705007239381) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 65426915254343)))))) (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65427317907527)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 66526963769429)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843240136)))))) (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 68725987057741)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 121510733455517) (leaf 121510330736797)) (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 53332690034719))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 105785658228184424664186958)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 53332690051161)))))) (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930162274341)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 130307497681061) (.fork (leaf 125909316706469) (leaf 134705812644037))))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 56631493189671)) (.fork (leaf 61029808136231) (leaf 65427854647335))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 127008828350631) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738633)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 59930564976683) (.fork (leaf 67627415068747) (leaf 61030076604459)))))) (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 68726792429645)))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129722695761) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956299961)) (.fork (leaf 141303956283577) (.fork (leaf 141303956185305) (leaf 141303956185273)))) (.fork (.fork (leaf 141303956054201) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 68727732068459) (leaf 68727732068443)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 67627683373115)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 9372081034554964132026) (leaf 68727329366109))))) (.fork (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 141304358887647) (leaf 141304358887615)))))) (.fork (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304358969585)))) (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3211529) (leaf 3178765)))))) (.fork (.fork (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3195157) (.fork (leaf 3227925) (leaf 3277077))))) (.fork (.fork (.fork (leaf 3326229) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3359007) (leaf 3408159)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3227943) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3309867))))) (.fork (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3506479) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3424585) (.fork (leaf 3162443) (leaf 3195211)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3227987) (.fork (leaf 3277139) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3539287))) (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3227993) (.fork (leaf 3490139) (leaf 3178845)))))) (.fork (.fork (.fork (.fork (leaf 3244381) (leaf 3277149)) (.fork (leaf 3211615) (leaf 3318163))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (leaf 3228003) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3424615)))) (.fork (.fork (leaf 3539303) (leaf 3359083)) (.fork (leaf 3211631) (.fork (leaf 3285391) (leaf 3408241)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3228023) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695))))) (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 647175) (leaf 1695751))))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16643981319)))))) (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1695755)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (leaf 94567664025616) (leaf 98965710602256)) (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 9664323600)))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 105563719991326) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 136350046027806))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 102266124582956))) (.fork (.fork (leaf 105564659515436) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 139649654702126) (leaf 102266661453876)))) (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 139650057355316) (leaf 105565599039546))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))))) (.fork (.fork (.fork (leaf 136351925076026) (leaf 139650460008506)) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (.fork (leaf 139650862661696) (leaf 14227767375)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136354743648356) (.fork (leaf 139653278580836) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 24, 18] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 24, 20] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩,⟨(m.upC 36 0 [38, 44] (by decide)),⟨(m.upC 36 0 [38, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 45, 57] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 58] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 27] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.upC 61 0 [57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 2 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 5 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 2 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.bitC 58 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,9395408898,5100507139,9395474436,5100638213,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,28589718409232,46181904453649,81366276542482,151735020720147,46182978195476,81367350284309,81369497767958,151738241945623,151742536912920,327691245096985,362875617185818,362876690927644,433245435105309,362878838411294,433247582588959,433251877556256,50583172648995,59379265671204,332092513292325,340888606314534,464033908625447,340889143185448,464034445496361,464035519238186,85771840229419,94567933251628,94568470122541,217714846175278,367281180872751,376077273894960,376077810765873,499223113076786,499224186818611,23356280884,27651248181,19596021814,27651706935,23354118200,27649085497,55572729915,57720213564,62015180861,53959954494,57720410175,62015377472,62015639617,57718050882,62013018179,195732667797573,195734815412294,178140479787079,195732665831496,459649822396489,477242008440906,442056560644172,459649820430413,512430675628110,477242006474831,512426378563664,20669894737,24430219346,28725186643,24427991124,398961164933269543421546582,55572861015,58794086488,63089053785,55033827418,63089512539,63086891100,34536232497912903700574,204530908565599,204529834561632,239718501879905,459650896138338,486040249208931,459650894303332,486039175204965,521223547293798,450852653797479,521227842523240,486039173369961,521223545458794,21745864812,25503961198,29798928496,21206896754,59867893878,64162861176,55570829434,408630210234900743977504891,32174977212080062009468,195736426352765,208931102888062,261707661021311,208930565886080,261709271634049,477245766996098,490440443531395,543217001664644,490439906529413,472846644777094,490439904563335,543216462696584,208932176760969,204533591281802,490441517404299,486042933760140,486042931925133,490440980271246,490440978436239,427975384820241810414702736,34536448719079703908497,244119770468498,226525971714195,244119231500436,261711417544853,543221297156246,512434432610455,508035312357528,525628572143769,543220758188186,239722258862235,270509660278940,244120305373341,552018464051358,521231599505567,525629647851680,525629646016673,516831405510818,31947657379,33021399204,31410196645,31409672358,31408623783,33021464744,31947067561,31946543274,31945494699,33020809388,33020285101,33019236526,26577834159,26576785584,22281818289,3664450022650534889795930886322,66311590067,67385331892,65774129333,65773605046,65772556471,67385397432,66311000249,66310475962,66309427387,67384742076,67384217789,67383169214,60941766847,60940718272,56645750977,302267762492004626020765890,274910391472323,266113224184004,266113223659717,266113222611142,274909317206215,274909316681928,274909315633353,257312835670218,257312834621643,257308539654348,547622564827341,547622564303054,547622563254479,538822176313552,538822175264977,538817880297682,266113761120467,266113760596180,560817778692309,547623101763798,547623101239511,547623100190936,560817241297113,560817240772826,560817239724251,543220758712540,543216463745245,274910928015582,274910927491295,274910926442720,270504289997025,560818315170018,560818314645731,560818313597156,552017925607653,552013630640358,30507002302834934255472677865918697,379611858025047785011482859,3723878398533908715133967536365,33946116849130403926256,295012731564574974149791986,2416686261896018120986900336883,2525699939344351588941450088693,25962752021863400147132925538177270,218841106616742743149580537,2476109802223759511185823535356,27451673835331179581695,295005647204103767823323394,3367337155829698736959615799555,33588581533914097254983533853282567,30506011840789485172599468301488392,25962752021863695240977312612389129,311907879299243541086212363,23909610725211147211020,2416152846,4026765584,6174249233,10469216530,36780085524,38390698262,40538181912,44833149210,4026896670,7248122144,11543089442,37853958436,38390829350,41612054824,45907022122,129756600832299,116561923903788,116561923379501,129756063437102,129756062912815,402469848453424,411265941475633,398071264547122,398071264022835,411266478346548,402469311058229,402469310533942,411265404080439,411265403556152,391706724319651455163306297,31289353326164871090490,33650536567599693697339,394124871286943072905269564,33945864629959086248253,191337842970942,200133935993151,186939257491776,472847183614273,481643276636482,468448598135107,481643813507396,472846644646213,481642737668422,235322603573575,222127925072200,508035851194697,516831944216906,503637265715531,516832481087820,508035312226637,25962752060549764190503219527389519,2525699939344351588937154597201,25962752060549764262585005237047635,25962752079897299832976133247766869,2357267556681259372349974155606,2476167837747515523381427867993,110874169690,86178107739,37635807919851809476959,93181881081063554290827707446968378520659747344738,257527913381994995692802404,2079954478262363281442927645029,2079965361398734984301899256166,276870726549865660946780520,111947714921,111411237226,86177911147,111947911532,295010370093067964573847921,1399406601705811616492400286812954677154162,20203726429766389912307142815322488,295012141304800008190693753,473913975381508598435877242,2476177510334555939557612818811,494455678061052546466845053,4100197654363700845708936089982,2060145022143449308805405741439,2476177510334592010144664064384,113021456769,116243075458,301056917940763964056211844,3050464403865959057973161628037,2416735832577565334771339530632,291385511383846930658562442,36750364204313750999436,228513546299462681098326414,295010370147117758516138384,85080409585223917500413821525277938065,278084965896596592349352339,33650536567599694778772,3060342529211794655077981491605,102286266775,113023685016,102284235161,232141651959884456358711706,2436495720376259463441191375259,297423793991242605182685596,28042366043830084112798,229723062631056051436032415,30550979072081988686242,102284431779,3773395991840173693419877044644,696981374102783336584288512231770890441125,30551231273664879989160,232141651959884456358908329,3119763651097492908273139454378,696979375635865440794415236090395668844971,478750269027835068952154540,484784271504135513069195694,102285480368,3819501137640591794,101211738548,232141651671449567822746037,308304126367774272855937463,113022505400,27747218134252147839418,8600633083084024076584563507335618,308303240906006947791933891,2466236504464184582819367489989,470287788290532664729211335,105505984968,470277161668759962972721609,67797605706495997883648211980384342477,301058836672367999631790542,301055294375075096216506833,2139382857244862184151906390482,24015571433298488652639064568369619,24015492190628864552925920927945172,302266581756288517379789269,3763492480381354750471275680214,111948763609,302259497323744320362975706,301056475002715806500065756,2198841456864400492345567285725,25475914766627096899847914416869854,3050424501049752422387882791391,102286004705,3773395998924588214412358717922,25475914823453546451572389402186211,106577957348,111950074341,4129922732009881355041239863782,102284038631,3773381483992414502928971338216,3525801946881099906468214346220,3525797111177821447951515521517,5397352080218443683328783474561547331010957806,37634727005355653272047,301050276302176920407773680,4169529558678970041954773570034,284125610047548079492993524,295012731672674566863458805,308303240906033340366393847,10385831768338971542009828030419449,1881880445346907620353327534586,2079960525695456527984223687163,2109671086638305654581802668540,2525695103050705262467712061950,165507466301828424719526007485348647423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7619192295205307778828553308474926003308475822554852909752453676974859235386999499977388337034290799151340436516047106738381560561001821417741188334986965101312184756406351884632391483689275197636665472974113357961828990937981947886913806838101405027217279196902867642913543782618125314321262667728393943236127815678515819653536868599713706133869605491747917447063403002645903957094796402565648335438050036384170432903357571406510671012599555468803999496767739451998685202120428346942567705015065317336209050554031770952586700192219958277395784018036864573073929851817994823600029397696758651515662658406206784344026731307074927418799901397877118441102552550507894658768212283704907272824143441617830398222641837416579966351767533836644857544053242112884266087548166449318439357158634662077343478148224758773408687879009349832921916142425112460398975828153697966852388134917590840426083736716243960650129791646915255619898359479250659373187518918274440846151761287325672579141120291093505944606631619652473982123346847645661531785440222843739636892680298612291120287075066501378092354954224233968015176745735819629254550829384114057557451561971787421651466500423525851495865282799235303302359161028890608781513791233353011645753680007729798583873840627943207324851886418238491345998153847596028133247354889449855889582569090191900017087726476677889846896734657997626887156690591607766160310670412088845920728688710895937563927254277452527744495418285167881059943600290295172856650322791667303586107328095140140602187837105631975397903539842346896163891983554030866967212012695991231355540175630369608722019444977581115116972161888209285841002008912904309868878473675845144929060563266129317517562139218717162880612111076715507465366127254203567104784788423898766261282794574189306596428396520734889595180562296355363631277387062637085086365174784103812193139356363061810233390417426074513673020457771180263329641075990299851748536142893326243715270366671457347693573664338833380170249709742684405724694066623306601282275627431488694837712507835555918376681984698562158622075662088096742690030666764715403840436502270574116835767180830192934111385309730130727290100865001537622839460369008661153814809130979671861287763632694880439856823583909515904172816525838891049191394520021889387483551663432723652149195014355241354830501942155287207345870155051913814444203337885192751161482048841966735989209854630844135368536908537613737269993924237420557254327218025741567185420145043393623224236238523285069810400474638038721545408054239492512072998993255724372657684159496808214858002031093682117908844693637207032346329994785732220499351178821319512951448956731625783813807668867413487331031403194947978949672547865965810740920077427997556894715478680057795263187538307344249591964578397437822637350353178953302540083120005265572870050085181953261167734558938881444358822001217903931319153332019214983358604768219103238290889615230645101282576720194279484856568449248220254435160356795344860796813861071726772626205816969425191760581332515588344730491039172418865523853064943998969976100325957783503392634873032134210901689512639151975488975479044636685220330273914077273502895427207517488579422375835589587398295857133011639069882203832081348779806599198796256299259569816069013317378832355587493886656228802234808310187650431748457711452451657462832147616657190718620822954645170904336675830122760248960742687606789128494658609983060458661330902816377788517861994932577095788129229482683680951412813496746708850554731745639339930428598161434823155592257203312703691600749456635984811532599443745082492174712639843410647502579632039088066308576206081267207313993902435530461824553745376774853312132047063295121354582108517375756965925199097898107092583674474373419508915529891269296708842151634362484563138508317571316945930645546490451384615731374876714404161740752484169145808107380368769082875405353731683019163253397005665342677637104262861452585832744905354992446171960632766703843801666815367457162348005289104016344232869468452852291187236303831239560862831721571162950309827923109368668135281506539849791370610150395834379818280130192630202514751810656286754299313971859630434427837898309278892807544081486431146183333318192684318035320945852743447272441632835053916494126933826096965332222400089579084031051860987430949382302477393716369466194397089127626619936317717031036853677223142962390630402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [302259054529800367040696832,297430878405763610013012481,3050428136091370625695795515906,2466237713242430244858865783299,25475914766627096899847912269386244,2436495720376259463441191571973,2466273982050450724810612576774,36749283289814641971721,308303240906033336071000586,308303093296051949375623691,37634654943360616010252,114094805517,696981374102783336584288512231770889916943,207959003208440487017452049,3763492480381408740881655829012,302266581756288516842918421,36602375751213430903319,3733781915305984538622387294744,3525793483219698919142050632217,36602664210315653419547,2357267558304590876233798455839,308312391481982579375968800,4120019211105230444888229417505,301058836456188620449813027,250274653576205597506572838,4594126867935236650,250271259014801328384217644,24989077542822864908519858592584237,3773395991840173693417729036846,70456386216624323759461067773664432739,30551105098100741345894,372358007887384040822149737,2198811232685478125122112393834,115170382445,94768239214,3367340786149004507199608328815,30830530399284500837729454481379953,1938453072505124126963317885601132298506867,2436528362258832773967503987317,4129908215306549972306515071606,479948568225676996370371192,2050258427971232355771149750970,3733781910583041524623105069765,30912264156056643555671388592280270,2050241501534018357028809347791,250273620792726850219021008,3464767858876643596775667613149539657511069919446754649695092785582899,70452816175774495827795735522111001398,101210690359,3464767858876643596775667613149539656861953583967386931791187200480118,250274652963509315566539647,3464767863898741868770188840245807263597056446483312397751549223539672,114741616916614465504853168477511819004349599355873,479958604479581744309408739,70457359891139638563532955323616924646,110873777127,4233218483730462088745822889946027104421252044524733464147641169744876,8578349718664950148818873667148334522593556750640129506235325954769456360692776168219968195793919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1191354995345905998780510416821725267636673230154538728627415805387071103422284971394895728831066360729697950013769183331943108486218981723132346441144483969384639094955181875865563976993128759182984589724543122691032621391701216488719433536516185623603165071911764473529184316223509512366489911111455959112062164968047258799790898699147017230982336316252943801630488258814824167427777119163747430783350152837769715443521544402419572058989008264618757387701854197120957812345812893892703945486740342990814434370994483102645055599303464023267150668129348843280436287732488052756284109905301011263093482579685064361614889614481587101970818642771421756969044654858990282996034130439484579067296930641317314615797301056707406094412769397626429209491471833639988925251419928489828475373879364509964769131130240390902440097477002760584152293183269409538674802546482004055171261699951572721464405504114333866861143352723188837976764666714197225914925760477662188190748962773495576375277339200888375102990467867977887112745096682944804666193642423278784542948018328304743641825461113130811135753954806583065403023689741034378272961142680150626980038239996658939543096887817833973229731704599001249077009569963228500525602025381424428735315616726219853491113262577055759974944299995608086887190335214676148940226337621451913775289526510716898233607595921490971852888665460990383117864405928672964543136331461239198668735013933355640229565503312009103361621675067894295856642978714848416351433528122171377780149683973030564213011536331360393490195747425504637982030592302182713798718777695232409977796820998591433842152295149609839352498407636172644118985282515119974059716840493584932325586241736649117878380589170748772958587720152762913675856214614982048810908194003098053525303543521170880279343387310054190496850137038614352278109540166560020637623389649048407074142508038972571827111641814747262459996890427994468411382300402191297407169082772212520747554504362987671677476155569955995646579721103784537630705567060636829752684690921324389537466218963899302389804123240072899597642204696967163283209648234505999324613957201062704717938199890940867660619515339402775966884582803249228508681337437544888223238932133243340495916942714668524887002978126750381549168156238452545988991750428408858556903418472643407304452344861116304330711891540427869887499821048450405995745343045902081158708751543141130335054881043872309464083298875855194008200558046389082306768919673319996818304169533234729272644697724589265174096958187068537716200498863637602727470454818746525352278764193680753529138378296143357088705469045794068959411405895698153225617885850087207050714773338242831905680027313794248683501060074619540811309549311250429081372635279361579453572430110980103319880157467657175083766727367227850109746427193139947392591825545752244094216937922863419052721652489727452705512260750336174137034706176499742238500487492164812259368013402444292713761815628073102985983719132150025701226)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696975387951878086046353748768250269406272,115168023734,3733781910583005487027845076151,116242683064,3773381483992360453135567295673,1938453072505124126963317885607733932201146,308312981777792938081490107,37635861965243678430397,302259497341767518455141566,301058836672297609680688319,4248764971648702732978275488960,22717170333583424789525594194351297,2416735828444972180940004955330,114097165507,37635771961429442106565,4594210436187886791,2047375332365407694500056957029573159163080,253228318989209752806616308309103350990,2436488466673677722497690834127,696978715322273227601225813210044405650640,195868859424670205243167953,3723878398533908723922275439827,30830530399284500837703066202313940,3723878398533908688737902826710,116242879703,2179035628556287330485604750563,2416716485631858351272060949733,2436495720376259463445486867686,115169989863,3773381488715303467134850045161,696981374102783336583550534367036677166315,5709671416650001142840271284790201343992960237,30506011840789780536692826153063663,85080734083956028483959120700346537201,295011403236850093464884466,28883270503974387380156560709915892,769322779735945169489587517399797090497808470457488671,2931643918988356115240303334692,11463710174864718317127179153927030531742274871,51629064436225214797821860663269118413252833978416833066472940,1047160340136317204256636516266594776377519928719740986296057137797831707612268011452435305983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 68700970655853690336742185071363130168362028005667073482038526864489299924594856263158183776075037951095913049744922592778442288528058436034254923290444342471294628498409560457902973949686320190969211592147974300015155471630265618910540968792205895606046166997196664841193666430640114709364979415272164960922554330357351091915916624783219853454844910657030068047172149347688070221237339994829596647928980739304798762377203918177787978644013078144416146870219312814940472416317718304787965212244716843031255572039707389327122230493415333658063654031623684844806369451896660040239960273809423571335109689486804769548485037092655553700183142899810174461187712616528152955180141415596814408431063181250320502785418116825567877578187216458261176094701785252429779579119845859688538670494925680435292489395831768240629053537162794101009824125857849534049853095280336254072165474285072590294533245158645372817288745110571761587184263395866266019993467987323415167446956437955662006449997500620998699665456492000190797108672942969979195287104456981071859188877173168915789549532113237415031161384743714848228042556508600590816609767660784249687352749341794711129588936405219348559603305918093491375312356982365180988724434073034657691780979094758726915846464182263282659033811021087750215462521577377292949462241403547143524729144254827562707042587098651350209002541117578216478607635463269219585291561088875403011949820052907837996342543084994828182929262411379435225630472307665937429324386513587806457343864044066850232614436630754242885207347377803801173933405413081251262660437702669881238404136989386423768161638706559362432858088629139808551621009622775382090474664348147646829634625282727429334886961921729472445010377604300902437792957329184931379983115746732303876820073885489732787460296059626475569424303981147744302241541817820898160314249064924463741975686962742522906617117958992256344558191870641170435261261956726390846914012460261954074760147534106781647036874750327602966551971374358479080375071518117832721422122883556281934808182913702683345090233023043447199809098378344881419562463538791796632131986714101063520151874976135182209805034781156507712745588992405063036657406244912820311474904954225629780470748217886625066003425102938767454253756916026019102015348463183239423500881681290418549959280092018288186220095604857488769621064212207562885998067063862534281540892653473514547648064666310191579437549768730316005809567852493541283423843550239455119597693178665891988260339220166480858313589633719486109416635032301338881524595689134470682904441970394194678657244865459368139972321797880895453183122669624054642860349927342589461423799849136536519402636714953649685541482829774586242229931821077338651226086900743259005370104912173835164810960622202794796411477914165585921521663133035698215792069139962834951662982110154308565812191256368185095357498181694266296896375271677657065962017916861)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752060549764298615999131784723,2060125676673734074760981288468,301049685988345562901714453,3763492480381408725488492254742,3763492480381300654491941312032,30506011840789780536712618435155489,162184964378319173067663356096038966818,113021064739,86177519140,3763492480381408776077034001957,36749337333016075900479,257527913670278155382724163,27747218134218052376160,295010370093037178250172001,4209121870120538982411681273491,3050424501787622185336264857236,114094020245,113020540566,110873253527,295005647186089369313842840,302259497341767517918795417,2476107384224474260752938899098,2416716485041508486718147040923,372366714822651027402135197,116241766046,30506011840787714231125196656088735,232516635329539237646994266412025649373309533931690507680805627365040216905378,34831632655246777521828,3050424501049698372594478257830,696981373615926283982748220930853237167784,111949289129,2466271563903663596975080740522,1246944813012393125806699218289617168832177,696981374102783355927101626065837685216947,83086648750900355681845256572353124021,252695751842387430690395831,696981372074324490308988527741520248084160,361484464525216039005656771,70456386216624325530816945786311743172,9317956058027188911068416241286539404453251273538647955144,32470161148251430590154,25962752021863695096846731642181323,2047375332365407684828060050179816663684816,454574999821002989960435411,379620269776376397172643540,36602447773617727248086,275660471844029208750069463,696981374102783361978372380764608531011289,116241962727,29938104371886057809117016161916654,114096772848,696981374021574484519590694426090201552662,11463884399436582075352109233210678680415934235,2436495720376259463439580763932,19959772940113096557003625862895390,23909826915584906827552,297423793991242611088889633,28337117550869238257443,307094609207254655806969636,33649779844097590302502,36601258895891119216424,23909718829193849739050,696981373615926245292694270235690526578475,34684040540910610683693,33059484033738884519727,16772098722737419833344466591986353492928370480,23909772878986988361521,32321614270791040505651,295010370092931624862914356,83086648750900355681845256565642008374,25962752021863695313034906650056503,3773395996563116707419159271224,37486702611429177890618,470287197922664710911760188,459410703171527897864083262,295010370147117757173962559,3723878398533872701722326570817,30506011840789780536690616122513218,304684728561435151883966275,1792733046039803231030173505348,33060384698677232179014,3464767863898889039234887445292547524151910864854906751875513985570633,3464767862091304448737712913458364308921456948827737501786981853861707,1047163324561580764395878389058538579325036320627972939007953915098733031326215852970600601420,422945295886145737062474558728438068498625721662143691538975463245,422945898561472120145390552165423353737816508301965837951101605710,422945295420198246412365417609184210365359380255981576208824702799,422945295665397531124209037806605040854633287077014168615144167248,422945295273075682796012891714068190273971454117009717577662109521,3464767862292024569730194107831360961267108002466816423505241901930322,3464767863898962613989184383373323053608270604989019417288034737231699,422945697694147744833908811848900016809219011297097313406615328596,3464767860082264043594313441136830015240813807529697589878546507274069,232516635369959408780522884486749002837267224276608563546173344740707149322070,3464767863898889039234888381972856493377131971604777555952299790341976,30830530399284500837729461193283417,3763492480381408751883483223898,32174472690159508330332,34535655966782998517597,33945143970446965806942,34535439789602838222687,34535655962384952006496,29517817271173190391649,31583672463447323907938,29517817253581004347235,232141651671449569433360228,308303831273912288226482023,302259202175839138057459560,360275537912893099765471081,340930363831955191593768810,340930363327552033328273259,442485446296811935570007916,319167042135229309839873901,355439244482743809409619822,423142632912737698656753519,28383378341063113875376851336201051556095388414962793772220980783905806193,308303831273901293110204274,308303831273901288814712691,253902021312832249476519796,406213243949297436000262005,257528946796054668970465142,253902021276796855387789175,297422908529495076428683128,297423793973223807016081274,1267801729533547841065361479547,3723878398533908730530352502652,30911660032861337989466484223645565,35049271596843900279592537636476798,696981374102595161235098419262847787505535,493256788495342665231177600,493257378863210619048630145,483583611051007752809289602,4278463442890525758129441544067,4278463445251997265129083443076,4278468282136083506145896503173,4090253029095270880087980480391,4090301394983969988251246466953,115167762314,115168221067,4248757717651027156438692468621,113023031182,4169507793586349827613654259600,4169524721794883800937960511378,105504216979,105504937876,475112864947218479671547798,475123491568991181428037528,106578548633,106579531674,106580187035,479956833592163865285171101,479959195063670864927070111,3931849907134657444862888712097,484794898125908214825686947,108725245860,109799380901,109798987686,109799184295,422945295518277962489462347836609583291821673912256993789224458152,422945295518277962489462347836609583291812002505700076755826808745,422945295518277962489462347836609583291795077544225471947380922282,422945295518277962489462347836609583351245213649594476242731833259,422945295518277962489462347836609583291786614915697892437956859820,422945295518277962489462347836609583291804748950782388980778571693,422945295518277962489462347836609583291807166802421618239127984046,422945295518277962489462347836609826789678059041054774605712234415,422945295518277962489462347836609583291786614915697892437956728752,422945295518277962489462347836609583291797495395864701205730334641,422945295518277962489462347836609583291786614915697969404577093554,3464767860885733068713675553477509694903036337038130069284983848343475,3464767860885831166392338880884129255310917645875466958971067734202292,3464767860885733068716599092019062907836995274420955189570480624670645,422945697694177676752816703628211850475360094812473432736164779958,3464767860885733068713675553493849230041222415405800117599868263110583,3464767860885733068713675553477513682587023691785748780719358828910520,422945295518277962489462347836609583291786614915698006787972437945,3464767863698119863417494988412965318222558629970949723176061690484666,422945295518277962489462347836609583291786614915697936419228260283,422945295518277962489462347836609907919316473647736470394717378492,3464767860885733068713675553477505706326573442128266443994729133381565,30255578934535570724798,34682797512225863112639,4863988756925355970,51629064364377793236100892383211566215265204886264654723323845,51629064364377793236068218629765918814014664043671525059237832,51629064364377793236100892383130307831086512525020276209260491,32470161148247404025805,28383378341063114047031321710013055107064343522641493412319380737520605136,1198451700629332496592531134420,295012731564541987458783189,19797969280834683930549271726266326,3464767858876275770901614677245358952093615757882529850100493898258394,422945295420198246412365417609184210464422388692663134671772882910,295012731618624756815861727,285340734711818994744170464,3464767858876766196416378319647230743038580984321428101795530015021026,388084079742198385351596003,30506962616218127946426125511301093,2476148492572930182314990344166,3819512132756707304,2416735833167861145145346496489,2525695107773648276458404780010,1904778991159325473408434526116283910925477042572913412176225702787036104350799851,2416739461273719756116578146284,3464767860885733026805115880006412541691988278121449466581173646170093,26043881732822558899625518589286382,20447046011897116604632826269276144,308312981777792936201656305,252573927969500865507000674673435219955,256319725251937743998359541,270825064199759061132023799,3773396000105323926129932507128,85080734133505068915752721102109677563,28383378309794911553044776061552803913175228493161331152314519409174812668,1904776276398729548415468017457362772670555999923321154798083166182987620016232447]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8471764513227590590929665335677101788747720576626850646991531529864950723535411497832738475981048747598009595171959150025419894443228357005697489698135283594579766082047073708286611355011014235684962883900845322124853738186122772995304637843806276120520717332435844372300249607387438628554360874881630698199272534041289361637142318058664150485233801686263109351006894843238815015284095342079395692408086097270972730683262776433799252185664657777590860236507919345986358887935970473247708543938518181742512137859408200364954620237769398876590790126772307179840264924530498860527016101793627981147903246534606035099941869677037034929477213308473729213359501742014494443047563227896406933611392234056940428950334026470115097121521191860369858845270245555193120538183558812643746331435182741434792014781485092191803394226210178349225903282791600101639657235740541454736592488364617525884763081180941981213070966715015384495715744572203395293626928224628771939424937194772878132583749947370787551336362329769397552916487933822204218825518049525585166185923054974687336181991261392045786353881076310073534321313434835551155822569927172693260308749781173925808389234928125341662619224622505045462257440255639472925045597577303679749739493150973506978745375494313907948297517953243830563676304321179939009887760813200913523974579586634390476397911642951624513451061497293898578427490034156613482836870568169250662353355320817803727027011585438887310371207740015634920301329014752954908171579699934793798061406373484845652631876655103899057215605056081343456363747172817964396551780989576096559256305399459526401883707833554284304406976319632341466567018497544944954104154308127884198418306773572785837453832412148244722743996126428026674547043998220469695608714760123835073957327902492414227211785046585465838842802776223569942758483570574872975026327055200280629730775868476254157109510470637459349856546959788022262858259667491900226237823069678709796241217343111713511377694774135101522423584998391945317971504178212899809011854203579552704321988759441629842823554742935385728048541820268150575558643523316818423552983759215433612329282033979847272836157340256642647009832032053826910945575398957272820677923610425054239771365775986018660960569292773958826472118133879941322710442800607808421359001993687836672553122044012217073511543320196002030989956545602189303473570692328373335977660951550958741482634171535706710373437325997002716410852424183097903642854632945680151223625945999279930850096047481847104908595475834589693553673345837655366607080783743832666469268444578636128873879098718294002694283771841462705601390808876582178847645447191371090847552530693275765758800029205666606280631644676709861521119977767530749546756971614063304801907418800494621345266571527401630568338705930652553549475414000893471423463833462966953508515071282537446288592468591858748160289241362694550783964854992281407641376744207721347024408669431366131419223482612002655284746541509941586286729457371542268621565344429072621104161155998680938427035903790708354937869312876083444404052016426213287511920853902969149923583933805580700949988581281457981326476041439887624239127901854505195495117756250300347136473002080327659410152525237377346114497012433461561722179384641441792068672270226426149221374927856400096824020135568760829384819050903739325356678693752557216544562910809166249133332344245103862995704516263057611855000021759231355973979555094082861434305798158479054847143879518578859428653938604780795896304141699161728443624262173108043517621273098030728197307698355994358177101898155673478395402583932792465592915487024208208938343852168882273903712040937362643416692051964211586321419486380)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [232516635302579290578060060724775729085761230459389789402882276835424008968192,2525699944067294602927847086081,37192960029468036306947,286545674791597047582169093,249913038346299138246847887147439757320,167502525477800362327216208234809530379,696981374102832883205835612903788915726351,34683139858365310703633,302267467019820483630143507,302267467019816075650635797,2416735833167915194939288754198,2416739461273719753907621894169,2476164203885642158507327035418,2525624985795799388758018594845,2129510768264001333967905724449,422945295272982882190049307425133483964174061946554163645784561698,422945898561484092766981972883717523309097196912824431613366802468,2476109802223759500195002423333,308312391481982578569746471,127827554267771089403793748664372385171506645574098221033175072115200614343865033261619241,2773168248785530329362929948714,295012141268764605508917291,2436525944407211570107343935532,264782796933714012697237550,34978161647371867461679,2060145019929785945975989377072,2456291877425353621063954339889,411048357058066173695498292,2198811229143595156785464645686,270827721143586542874302521,15603927260781852176356930495553514572240178172011535327548089826785447140467284416573,166173297343346817027320409715485775934,696981374102783355927101626065837685741631,308312391481967185406957632,277154422952952319775224271699651991623,2476177510334501916153293150281,10170294133399294109311005329875657360950990950,1164476290950059088155814956174732639917590761257113714,85080409565402373451361176314947868796,3060342538067312729345789696125,2047364697973484414159784232609026472024191,279811905220486822755186768686405523585,102285613186,3723878398533656513547049146500,277153449228916991009379161167478528134,31583672470044662274184,29856974723800044570495395517995146,4159633292952730481638818846859,2436545287220307378776486647948,422945295272982882190406179241994235868306412508888328525967562898,36601637270827585771668,297423793973217209137469589,2079965362136568718453262358678,34535493832798366832792,36306615475246240864410,82955770011,275660470546840765208893596,3060328028448395935792596392094,3723985993964926174641591163039,2337458098201018016701543389344,307100218566825491315857570,26043881727984345999176293940336808,19148892559436573398894741836929193,2268127411667122595333709863082,470287197976725500236961964,2832520458062155433599218325678,265987294976218825673775286,4040787420632753455921579235513,2287986436843855914930518726842,9612937585880030404177053209725538007038655396531092527297,295010370147122172668811458,117291216067217618419757989511375169434893341104342,83086567542033778560863185592665512154,5068680622315439938235106248939357037134379435150433123075338419706080,658856453806637001160085835856969646348513,2069121502376488532258625379062502541662436,422945295273075682795031609914701984965923354804273478680381266151,45677323562231731524274072920384882694458347559144,37045314008291889780970,28337495925805704812780,3464767862292122634476839524712057616369795107429506670819288898902255,295012731672674566862412016,3179170265873301733925773777137,32911838036754411624691,2337507670653596706381431478517,295010370201160965587343606,1904776276398581248959529781671603133418953662512153991878239386875358319650052343,2297893588806168727225953851640,3464767861488457452918113553167206701779738566592901975320252980173050,1388516896887678726222996641882120607734014,631633201055779883844005971854961755232512,303472260534549017392716034,275662537807290264305572099,1350403942564537833399225782042702287706372,307094757591989314265684230,164844069486232948137899918192171686152,232516635032941970873075737907900341363528133839949918193429929011962902255882,27452052210267646138636,232516635113839915442689949011579242474895003641393353529847097790527576512782,24096770406033785638477357816879379,36455018197933184129301,1904776275515184686393246330868381233861151125856888120179192892118143203892566295,696978714185903634628921937929201616296216,51629064433232059132357738707359247904021384884258768717912346,34831632655242214119708,277154422952952319775224271699652516145,3179184781248089192591434488114,2436525944407193544710496950579,28383418785919628444954631836063912875213748219282568453178804516985018676,46773628212527706754082531005969578700744889145654,302259054529800367040796988,18174940705654873904148093716175165,286547741313379242513242437,1904776276067405285494823919787428246914222616820741609129456980077487652995373383,276876335278945732292909386,2476109802076023400422259464523,516713542176878468666013457419403722997683510306693115406431951192,276876482834883922386098523,696981374102832883206426034821534257518940,696981374102832883207163850541287111137630,422945295591852716420668158345605881081178719653577374639347505503,696978715322273238481558189741706977778017,3109856503562993133419739552098,308303683537808117436684643,10225193418219527299371861103900852836386578946086748232055,308303683537812519241292152,28042438110221288937850,27156489905753658497405,3060342529211758617482721499519,2337443590648406740186889230720,227305653569584767202826626,28383378321313443454305186227679616220673472149027612227518853189603727748,210378477368560881979758981,1904776277061202818145762395691045624039259690272402027756701692827303658220984710,207956493658659112690784647,168822178809387606603971444087015479689,1862070986719092325309359888779,422945295273075681333529972583799066762243357791268917541147548044,1904776275515184686393246330868388907146242197097845058124348938326520383227074957,45676966728519847455252540986664868638207768664463,295009779833293012843764112,2476146074573644942872926820753,31731534681601819613586,696981374102783355926363648201103472466323,85080734133492979066594167933251492251,28383378321314447913200459798020712343959170228588241251305107974671079836,264782796933714014039349662,19959772940112653781115855713048991,2416720116099134423836301367712,2139403405589468602703200557473,3060342538067312797528396536226,85080734113695610434880810926969330084,259947093583189105867266470,2476177510334664067738701994407,2436561009897618968197820127656,123626479682905264308842688850356738474,3050424501049752422387882269099,9612973513974780909763491410909780671424127598320796506540,19311171596153290128352630305921455,301058541308287839143500209,34093618750726335109556,3464767858876275770903806929701355306470921285131604274643171936606645,167500902667128020416826783050263828920,4143813095423580601,25962752060549764298589608973474234,273244834714925284021344699,422945295273075682795879087242877006535122239807373827408626227644,4050661917871631396599383660990,3050424501049698372587767830975,3773395991840137655824617052612,696981372966780223431342817348940668377543,24989077562165678022353925388409288,37634727000958949562826,3423140386208717260,4467966688095803854,3763488853161210035830299433424,3464767863899158785391036630161949627952331994176313112917073630370258,17525824341162468728607610947967445,222466703393909317098969559,2416716488878863553430177356249,257528946742000473762339291,232516635032918931398768106898312099444475576253341039398563581129569447746014,218839483177187659347859936,2227012519653604516969650643044061765900769,36602447773617727248867,28336937211149866539493,275661652219459536560626150,28337333651061303712232,295009779797257610433042922,2386991415807583766335438625260,374183153098463745821511475211967241250153042697918960,270826097397773511752161778,1842265156787323367406785075700,3296931828932975100,3109856504005751019983640271357,37634781048553328581118,2525627403647528685608720636415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 34201887272489855529676418487851253189353653675877413451283914396399447537754561846029259618247684202437480662547440676092635257817518611399845683696652053068612763761875393072271961667255832802246884808717622062412488922692001474321452424405331202681213121321594371168729751197257617296106450126472582061526835818465810034435582130754847524521948687748320381671518834660827073749053552891297632292866688204699586046701308114327366445157235695682548347829601354035229863262392773930131349084751271987835923768679783423940861769304398610693881543939284333785980649291657571817239223587265097815041040359492496189392248601258742894217559687985991245133532413561535374905656080779492944748746158307709809110817025177213924603591839132783432807102332488723131092577111758428595567649825097274384214418073183533320029954352836996265107777508253932692555853435123403745018043441078292878122414657479179780420871522999915206106013580121305747294109050954187551913103990483038324003753569807100205231776675187429017322492581303781807508014885391693763802703081204891802072537528949200161614322167706374216773330221214615006310988439966018369419143420869344866097292348970109565069060747697445357912739827717391435188094880896159768608953001593920877128483489611933688751053385268154342484093200980113941391794259845268355653935101533095218449674331042622053169520000172164697064856297762680896041134049961675091811457468461652712227417111519844879855071836429601460482484081777456160558817537076300070403967604817895365422728297078774454593318999448754502946698194561503616411537816839534404010968131331730428899265200001139930436960944148443013504753474644196554506631608055455667876152605336310218651389961448284914880415357577354849949256245228131161043234540102223916178588580923676794042606362439514985745183194564116099912918612566647393667358614935926703434649380473054133089100975222406965025093834662348121310274709814522574961204154287949728147396859099102789044379993849886219000528706034775686858125177914608541824556915200492328423844571065096292684503925952128542451424145225568769710262133564847620680788636812327542677038557853966211846771967389265523693566235944264001735612401146854297447406329496861178780616070198311816067117068199179816802315516275557950428829698626142600622388689959880978451399429810490147604442563880040108577031211059972130146302358150940178489131040358029809607941577316487285435267969527588638983706408641794259093356956697407654985403162995536589330737921446285432598883637026852478351573461220862736263723392213653273434216873189754802073805646840741051413398329402060351662372286311085342102788649222693657500375040445392139306330559367828979831986213198450233806616010189604050635175861444272197094734021738803682041389508752489782371254873312292781310225392349037258643770465879880664305816521709846116524941698419639222096357001076250006118055537067977323694774843792449558262017351171410645801886336946610907553717715809752088485843495775446713944021068589850903551194455140391794385405758284527728930884989135116376879411291721861096145866529265047990566009626237987081726770131004259148782390804653930749939344282614692475846987832343940135558546204554841094089586932192492075630262700747842387109817298646059005517960386367526521462339114283140500233548174801477565310190037707987532729205992479847367907360272860392148202974807671279632397297799325826480497455880241312486900209060167514453152060766230449410924118089486494541898315945435839111844425295402205438166245006071402641708540383894220658173636369979015786033043276275497345772148859720392437669314600)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629064364377793236084558829518211713892321100410709060393525,3050435381382074904257051630134,36749337333015270103607,81345354296,28558900518836120726619945607928377,232516635356471201495599587954321291153238793437657180611685983507016316131899,3464767858876275770899422157153196296767181484506224555433949972961853,217632326569434120623266366,44214974365898902536844484252674918008472383724096,2416735833167915194939288623681,2476167837747515529981718927938,4120019202840080170391631829571,1904776276950936669190020204546358310545828803958673775191779417689722711799274052,1904776276950936651088867325031141100262943725556767264467508724062708025236167238,3050387024349290319090063022663,411063852395152285389953608,3050387024349290319090063153738,36306507388855183972940,297423794045288006176938573,19310735829168727630717462821411406,2466271568626570575564973414991,302264220284781517201021520,127827372120326743605339979249502278481874795906373304595933534063756081344128265426868819,3464767858876275782877524959614957047611760962443951059512935880890964,31584627239762734586453,307100218206544119538948695,28383378341060301733799398104066330450608326161866003410791304916416895576,299847696883178761663814233,35049241881443712377145271124761178,275657520292902210743573083,15603949495575979368588804444859902163369492216204335365715888153840717375321125722719,30830500685096632955841576960924256,4327282088968797343881763334046319852308926642090981453107323251858024,295005647204103770776640105,28383378299919673884576165437256770718542041541495389036491346814535244395,696981373615926269470767868599715203160686,2387036154918913922263687666288,36749301299813494135410,2337449635720280714297320446579,257528356446190115056556660,33797732162838648167033,3723878398533872664338930375291,459410703171492704633395839,232140323415804269529700992,232140323415938411021474434,3464771155510777102713005641932820475797696457081858960686627712965262,25962752021863400147132925269547664,297422908529501671079779029,25962128094038823589387852846209758,3723878398533818623342425709279,422945697694147740448244092309861480617465511853839434075147115232,10225193418218858315138164104288279809490052388036397964029,1248238598009453573323797126425029501496642049420172050,422945697694147740448244119542420287649844701790631668935722048506,10884026937243897532069148304843139424945576959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 192851319440962171252354859918858418523796480772217457157043710653375456584676742814972200020029536744073336133297943627778384833941804694362370931388976497659168928511669055850691139707895129869308237449582479974572674892021102306980879547484180490498614111832078910128053278267658753278432107332661814668068820715752860725295786455388527397530661654262402214815025880969170673859634154623488905088500018153391207399840860170392843449711573278839054000648871189302334472188791666840930622508019354420087630217997252257659089442911300710800399570326990444192934165642461039058352304002598893823358177895614929705300608749570446156856635438737171040948939753876148920867732552954383000198327192596213717707517362365522598459237237189707366405555559990860029479252797462645726391138658096378022511478118607333174896262905876732889851460205435784275126891264910842813040838493824595115626509387234665919054030325883342627119156984502543749789154846051348719361090871995365604550218567284742620777796941338361929609322626773131998145259759702162474539965789200850042086386673730306442966002193799781773686214206277121857792457918359373856467997274318900828907726941484435433483552162695159517691178029486729796658116578859412719818831282082103277428463394700748362555532882443575888243408331487284106909297750688790835136760518464859900259256794878878544831700355479063808389521229928177993802799552783441040694210178049638933639190937632055835430972672535771346195317475903198854592109972744181468021951618596907168071151479782020495304196427298224230121020243341229761933907579748025082278114688279000306574437563421268381561167559881878966992846192559155460955232745096069259370329050146013402418241583896034227693315946870445316026223159342396020210074169367317125577807906590529465673626321556199944348059026181350948429415551350932623204550039245436759012860202495254535103214870077984115957866046403718511715518014822748470688396754528543896017199751044451157277284800274748922463170344461380741230211856306705930490399831311014775077141689340558083749342651335233595259280089095088903752396129915463518990967897821535839735306929432298780384419496684301557516707829900722529502124365301863145260265589875708563306857372576613753650260434179664350654109015737334914744115392947410232977402161229198426775742910241779114127684006205596539612239326618217711315149745512331303314512441163892409841211099541600483960891197773069702675075034775533419485572415051694060854168193122314543911589277513853032779234646276547399853650596676817608115520469215439918926697111707853947271268974228658397014125755406275651520740509200607702533062215260998648769071051837890465185925213358829627503007646001173541539786073901694422298836388986579491562968993068134440675898907965587386730636356602770409167956379279278927056107802612245366202094892802329529393391677419517073635999012372415752054967412047824944648969737033353051163281639351814033488811109137593405219231810539250711925815384738648894867368)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723878398533602450560311925791,196734181740043683186037375757038951511,25962752079892577376412470936083578,51629113488055144097686046424543558530431836458441560236006663,2525695103493445145635467238664,217629079942488143663766793,33832128924828120125821589575048458,1904776276950909696078713895490611608136590396293466462203871310149651545869032715,228514579479236175826656524,127827372120326743605259086242450574435335133182815732410806870668711180978960407117208847,3644650234838800546445638769937,1388518230496991906639430156033233550908691,19797899940475415060339222150618392,3464767862091304448735519233705666611892892781050775888232892043926810,36601078573765005843740,2047364698541441415172483304642159219186974,276871759855834540557344031,3723878398533818590357076352289,3723878398533872664346716020003,422945295272982882190450742620766607865289462379603522799017434431,1047161832348963809332845266348945451819213875587156218127787405555836853454147486046410284374,8386082106241005575766353622873513864410602852,3464767858876275770904172483549320051632451299992376241339239457135973,33797822254624552361319,1851292943533957138917554248952940975529325,295005647150023189973278063,1904776276840279535180590980109333500642811125833874621447450363253605860180794780,162184396411408589521477366148541586846,22717170344465970937475688498240927,730409567489685240805470379618457439390834480999964073,16876995223488250945984050019704235,625363248862177752031207093051114491096197287082891502167722696119,2069142769780992557964132143445694497594812,297422760865415492850130365,10142403264407387631154403240320449,226094514068601678274633154,2931567749578026543114636860868,2426678252541490890399044530545852274337827968644909558858905660104148,127827371964682268162149268988199646293251293122846342405386020474740383831573970849406446,289500986067349582317753231664756139914653797367180028818696836968857526377983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1259354288415333050162275785283566241450915097985802344398273366531184491589309508653444513694711828372949238110488696406709663019503355273102419456385790219893440941447862486197061659123237431133273965658279683809737441594055691730379117806320632929308189460729819589202547314322040880590201186940182913900052171481343349594100122154950510383742977733417284702575897400343938258191455007785611081784607013746776641388580771496331797133718551069773841254770346212184969232941577252215391572224762800718508354298780343893015366801859859658372734572607964762981036396433474064462137114750235247318497342982507677225829552066851620195528789395298534274627161688836739097229272341078516792666158789408108747668618881626868501960899022854668587960221627952823227814006153148534261309224528145103152136303261909657981356375816299529928730458439491188336945593462828203193292721835032482247972923757106521703702955844718537839253289017227654418800442866507936519572485964296147138875880119179228701584557859403723597620501340319800878979146971935426237405754608786768089573136524656389698919900081308315084717682202749916722576808566360992345829522912351711576136947663821351661316700882696558735314141373094541539182266410220393720652383456255940558493766699449584237602385503311535879708548711565575303892936061127799466069261689886895518050152082493948056781622101753294110866821450257331045411133999011385567969237405807087614925546824636699553431420363789630468470727512060750204143615363962975097660239431630374278888487803779161271329158764581617375670755114161818695962905855704485070433002398401042671636620239157989382457282388152802011127109126135988374229966527647881282204306337123207304869955432619407748474121894519961093590481199477104839324978224549243766526943457269882689387389984819257411233961346850045530471375136508732077475769653464019889375575254889536681870580064963620516178091329599988093192032295278784276650674861342708070989595033502169699620505156457366995779437591369031797485459435304340617938193964079488786054821758117486823754508754659139379750992123992350992756117645787590410989202880752593264383297719051219139575146630696068528833105789239657476235994232837362488637633481001381095070217858356472634613544575108026448778111294488030144315737690088810219836921915576938856623528564736768461520844623739293543779785735116170193172459864804724517548038015893520490713355536477512408912626936060175490616858964421666255473337517600639400665487890515821784469412871897899115039982404559660530677423044473696562205795323336540890188594068229375861614854910932123077648630998666746302809123294307878408329050281654979373195567824793098458487810189786786460097421595722697753317331221102120614190793450185973968520472234258163365398079079745000179426011637605071677185459265845634329223943516552843712045533457517484861926099861421299710385112857872631723822008966118940557640628883505237788843004320967670)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3464767863698266982987225326020478628834312211202456213637565875789615,37634727000954654072628,20284826335851861729320266833141557,2179001774795568621825156325174,85080734083975374691255843334925360951,299840317068524611945897784,307093871986212386994331450,22717170333583424771511195684871996,308303831273912283930992448,3882326258719940343936451813187,1862054061462415769924861599559,37192960029470452227913,2317652268121603055211787493197,2525680596383591735890014740308,33060024428308895145814,422945295665442433934603672679611552955632178621004087288300609367,33945143977044304174936,3060255481682175350000681492313,270827720891334403118473051,36602375889752971714398,307103759981406271773253472,3297028587833335649,51629064364377793236128114972483864045367924373400219171463010,3927605124642086755,37635645810052944600932,2446390774371855366674133655398,27894846077230726389607,3464767858876275770899422157153190314835552260311763079823233685692264,27156868263103848161129,37634745028553745964906,28383378336125395220580354786624104991639424850505408753972021449222037355,308308554216915279507201900,308303831273890294772244333,276876482798848542256013166,276871021877967608932835183,257532193801309606060924785,459410703171527889005485940,308312390563164690628419445,308311652477198167364378488,243019918301084286475345790,454574999820965605759786879,3525789856442185959491767672704,2436495720228649453464509325185,2268167311384726566704895467394,232516635369970928317005705669750564420977666123789992640665778375620425981827,2545494897356216012100217347974,4090256657200985375872209493897,8600633083084024112648552952438666,1904776276950747924879174435270875008966294616344156793688388095954759237806366603,10142403270453049909069244167626636,33832327020622881016240913838645133,10142403264408420234480365308223374,20608176124192823071773857920720783,10385831800987052239343518724792208,15091123008167146522075523541245841,83086567492511346599498405828904492946,249923746626636680276808676727407648659,83086648750910034172654521025814077332,80427868191265308566993721445680717717,85080734143412215417198796830121140118,169496691514600756586147933799960256407,83085512698250258351621328679371317144,232516635369987384166121499637590466340691372748628816462138326381288316247961,15603927260782073086164858646174015428135051056505660038563953651012997547032745123738,249922448552422045979533735536020299675,169496854308714830139764693340192055196,225987908146235002309253588375153844125,1023691663359497750948041213714282748485534,14317775398827192630992840816747663542198673314,5575817938813371564616359048522071755047772067,5575801602602520441315007444661238847437479844,1137445807864647083870656279453923267145172274601893797,1248192555934793988723529972610682611881254232887861158,528232676876073894516816813238076153816590332690841940058263658407,696981374102595161235098419262841076457389,2416744297419774144188359548846,1904776276950909686204681896484730234476759398571032593710595981446907040724459439,15603927260781852230281761348132817517409316640945260443254193017776558489381838823346,5709671416650406791040807536877792238129651636,226095842306254599969644469,15603927256257840226543727686186265955783442742650276932435041279723236117052761874361,2268132247813176961412035649466,2337514925536680037839022497725,276876482852902735050088383,696978714916070380360382073191302124806081,2060143812922481788996877983683,2357267558304572857429726273476,2060180080992452322434877005766,217632031421548735164194759,1743228743095197694121862143945,224885587420109217411243978,3464767859881470368800354424405376722882067806905244070895311784288203,430393531643407235837730765,19797890041790804217986280237178832,25962752021863695295038106232692689,3464767858876275770899422157164086662466814045984385581940927882371026,28336937351888429031380,296213834703536110908841942,28383378316375925298866510808347045147200845594976913477891953070477451224,1851340786573205404646491160354512563904474,1904776276398581248959730722528825643711613257445089853291543416906428513562959837,2079954478262417324638456094686,2525695107773648283055474548703,3464767858876790716345032753742792129146865870835487623120016953876449,1399410589795486789484453142734697555501028,680641838234351290371258073467804696748005,36601583168240442187752,1904778991159177169017188042585437275801939961151348287867705361698655854344314857,285340734711847580704874474,83085918465290621703733542857626165228,232516635248631417237624783504412662774719594295112468664429172682244903706607,308308849382854663074553840,232140323776226381211770866,276871169560024181851693043,232516635369970928718813776520459695971669389866383858112030226299183447711732,295005647258153567937765365,160191284663678515975019082395018633207,28383378299918870611740411610327753329253271328496141134507505570238734330,631635859755516942799583328910709858902011,383169560621908991149091840032848311675872798493057021,37634727007558166061054,2218607391506018195360768335871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1864949401625903605397229457926620194992561501712035723722647381877659994971978244553381901491961659099332837742530251975307285689602863255790484703988246562862336816197934868734326431539928432522230829338809433132051351080838369324640349617556116347197964040439381416682439001274923561851882472088185635701126470724530029946971334802015125355590939294616051587800218667295271435892796187382785692734738084140902262481876951332532762039219334602525538940330433585531080945387555868881872608020273078025514504413830799585636831653739055139113239721877681273560365928630274747657595764012968713997397146315482957432994249146896053001739726082880877395110722843349009721533184187865054821526238846570725497228718488476607738271596713785630481880040297665457491707549401314052891515564373687039173093105683280252563628814296207896862901841841317346133673218407471214373755373734233691601450580973387200082208219845242361912923561697520182082109254845617492046645901643800956067783992864837984074650700848994078978298700638345613510502522379057222332026947110101599661384066689400684170603268534807466254406466468890715367536399666914422482366463520593472093076790645872455708660627535215573345550719781896873914042968744950267125251309791953342492824107296088114910438545046585294953687335207494724237499333674958516387973669712299681731330826955090583646031425744083415834731702857171550494452457786805857572959086186074140722707270221575998335891533861059354660442503230636244217152005485043790912869380423942064700020342295775411507441893880063557370468864015888620230962944761182595577478296963282529176698408158453296371869724533577781500695485260552591390865820974171070542181711553099231616064382010821617170823524077583314777661152120375809422813039463959347117450924073962032151124844408390453916014798370011677296638017935876927227184854461696600662558386211623602163216508662253960975322627309570351275558101984228493574646912915679705716293587031844875636813681406924600499181486365286219249760520268582518105707228486542593369956267874896090549382483926995612282370372381580241859812570991096497789077212995787977598306649007858895982130430048359528634804224530080858398652606493030754837102382257946589347452559314981978177408227210009150590684322672226993029520686349779594580619583714654509236915241158451025977453959101163183034059955614938455870564511555158477126984388234654799751403781415425389612972144577428434418634108411442319424841186392433330459123877157568677006711652857298136256117502859573689450704651720266186148553800749807427635266066668819808634163116775379265243130070786883740194557307837701425282425916431334274456866021059032429855203942219153295303967017740460051535433771355042503107761006934736124418951753732801612935940346391630220928684521460760631843689371287423509152124996126876482860906588622644516863388046543083124764908279993486523403827226085924155210002464065156077334275317083771934778086133965639157045290609002753079426824528650150287638802777239138216531521526115453452675618378244752568599326947248037098574772453942905983027909443064862496931052868638250820045774750773759181901282149420833869546190292306430632071577601115706144468883086356909211776832504342657210490908644315565064463109187073361416)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [270826097595949486737203200,3050424501787622185336264335362,275666374730057602871631876,36601799402618561011720,32322569069099636367369,36601582976923270946827,33059411971728812843024,22433835080338885353490,3179155757435102593695609921556,5709649626614249296138148410325377285687844886,3464767858876275782877524602781251811954952413146012558222130515582999,3179184777706134175465432162328,1904776276950720956698556034743138963090036854943871227912033381135436037980725273,275663423106890615898808346,22433835009961551175708,270825949751560991858008094,23319422911065019686944,26566049797667009372193,696954784917923607973549119310533940256802,422945295272982882190361517854587814259654036467128811221291409443,20203696714369596246749858442813478,308312981777786339131891753,2139381647728746745968543932459,2416716485041508486718147174444,2832519253416520878227651764270,5709671387402847277358333035455413774404755505,232516635369987383965278764041543508924095720142184450467608264446723407257651,28558900489821458297997686758449204,3050356800613450073411470663734,3050424501049698372592063324216,3464772801015015554086644724201777224619313128551763872891474191622231,276871759909884336914473048,301050276284162521898819675,301050276356224514788040797,232516966694242078291646166730890739883232261208662746873921028471219014639733,85080734143383198392956350007671038130,1904776276950936644505844514332225517392410782827943475457635799928217841404518580,15603927260781852189836903829300545816475431721930767304124554560127404209658362372306,1904778991159365916619845978605852539127491617559143924330263020656713879654801620,3842681952546502449131768652035,3109849249712909506273472225564,2109671086638305661178872439078,1904776276950640024202006989490222968836636108242750488311396368101159920549011901,30830500685095895032000235791360486,2079960525695456534581293457896,3723878398533368230394339828201,3763492480380958365525756191211,4278471909355921905637561999853,302264220266753909519622638,257528946850100063522169328,769333010381129283250394731203268675916464208296124913,337592013270978793020235299758522730226163,295005499630151179220689396,24015492190628864643013307981308406,2525699946428766116524559081976,2179001770811017847712174940665,3464767861488457452918113553167206701779738601651898534377622976373242,302259202175839142352953851,4716004358291584912535753883747686568587757586956982114089319493715045402664960308242857567367119010077647359]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 300719104160665440458843361966244348469509644033532834145336845650888283282437431354195909942207282113086213634972217686587554476162883482634751601426569239140686995635067184839819762916407816264653337427943924018337755249609858906067323299876721143862910894312422736793927081660693046673229703555409292237028401942155489441493894179944496226733763072907674601012480856152395069363470883503117973637372480966295562307658230745217868303601885005096192090928519207161148891136088209324853181474825998065243980288622609112641826672974938832926469464930646054006148436439149533781973546616864753833993895809652389541501225159460178479466754871998870932573362014387452654888087593110179506829386419275895114005289519426931397238197718901554564752409994777578178898057964719485867532227214922196886418371871747375851833161526972012610229601585795734405746970891290994375219266040039743605719680854783348827895427575376928995227996846043036426424549601283170206753367264996648919284173399167834985399543962988705662156080446278066426484136174827832481236336795581436198900632345268340210352037965594080922087175868858366040925412729620088398102225908938550659158769489570176314348216389397010242558863732831034193098529974845580423336261605317122146755761442985169195295020656530501279948788661117627025961855476276411963178182476013571068063821597449699689610409501328633413633859059059424106869910969020871857172343503668627256407866066999660286489496967500490316227042218772425282298286218401403087137892547189242766997681589331690114805823999728984320206960275139124161320000447365877818130614314567325645874178714977861908267662027774198644796758468890547009646717657151240744439968758933887526417436597869457294380630874225846737752629379625683851186214619747534508444227865546398561742975256602398045752720987860534892474173282097078467646488747002197873891543858043800236612013790159548688577517250343292481598314870622191886325789875543262670824826421416492847920331059767216107495328204932150416351495783165765016347723257164049943808233455928505589604712036632951660743131472676095637051688556931902235706400409672347488581334827485635840991173040585899582767410816953620090484805764215259532178233151287792241204838812859608119091789716182296152257462608535682117084162317692834139842118937902760992981951275770547234952706176064879210466363769563931383135696406819442001277608837902200636221535374834370216312472789416891706633565435060021531068638296951577601888043493693584528435999395478013565678293961484236497582753314753074058797309406670572710038917864738601281433863846914475096340288016481988977374061604279973815979836055348817603908712450422287759490472478758387863613061712898037404136409291464953552851160957365071506043191672921727308712656841677832588900704024842859693242461198670357153996892752939902947312975446686313760123318668085386787062250095742541612068800260720929098097981579221387363182224077609764287659397340014984582742469799577802723239534034286373051897011097826669508129540498568317010108773537165641907630593450339997202849404686699440)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70273941133790983446430706679891022871038402319994090056319609823118197201889730078363403107458916865,224886916450593578097123843,86176735748,28383378299914451115246981350611455529252869583345159784540330144283533830,2991036020456133491182028399111,36601078573765005451785,217627899927345770741670410,3050406367162404153156858847755,1851340786573254927083765854024025227698700,301050571432061099081245198,15603927262591655899128885500711529877687670450911959994320251518007219280720736592399,232516635369951174829174892885877943236218280445637642569380477696356572766736,28383378341058493021139513291733141921855003513323108863083791392068379153,301049538324314381729178130,3437801323762922980910928693978067664709500434269493247899649499603476,3050406367162458202950262366742,29856974723799454220641849069543960,3723878398533872686337485447706,3644650234838854613822638236188,232516635032899183535784464245875735262892424143689005237320741635460968882717,134471443490243762224105332146567265596027457282594,3109815400085126236027799544355,301058836113851268772176420,285341177433676756256203301,232516635369970928316956635880523948031285708477904887509134665415298087428647,24015403058946036005546125238116905,1812555803146926324958976582186,2466271568626570575566047322669,1499405701864086294500120853428752529940930606264096169276447014596955163776469158490440770094,34805823222997214465552374582714928,295010370147117773816504882,473917517606792294112371251,1904776274189779725804372132036004053843817558708474632485458835442941233876574774,26043881727983903277318524911264312,12549970997866238340449666036216355359299648803900178788009066622185756438332785935060819821863485,25962128094038823589385652212343358,3723878398533530359980925166143,2198811232685460106325556404802,232516635248631417237624783504412885825729717382803058672807873333040705217091,1339503611224640976504080513083081382502981,2436495720228649482054496199238,284124281611710407660216904,1350402613336522241442871597794263045546576,1904776274189510111525146331102214023273592987100936001452600869729611212455551569,5298052465390373702534258335440907347330193270914353959844043722728018,5500252065394003500994260948593554577382471929044040985997311743402580,5338492385391099662226258858071436793340649062508797551110690081907285,5405892252058976261712926395788985870024741923565148982313449107530326,5244132572056072422944924305266868085982919057029905547426827446035031,5298052465390373702534258335440907347330193345874986692389034666533464,5513732038727578820891594456137064392719290426294678539692872604721753,5351972358724674982123592365614946608677467559759435104806250943226458,19489302101413534252772377399154532232956534391709097546646087968346653135566088118875,207399393510119190245628011475968728702023720213426305982648460093668940161447771907498588,10480733556817856698129488758364598457068002624852598351057588957096821416635761983257174901662301,671417488451416442992463494701361642746883780843605767183939183201,24832019504939780697432745463629056527438601348803518552611163976955204887661607330402,1904776274189510111525146331102214023273631103378328943640828351471190690091967075,1904776274189510111525146331102214023273614767830874972698175528644269762953749092,1904776274189510111525146331102214023273614775807216602144957832717725942602211943,127827371935010544300965877714439210053675670997481914197971685965718684625886537998082664,232140471368281353145557612,2337449635572706761707644035693,165508845783010271029999256279255360111,2436487257009934314915255263856,430406665797251917004546673,299840317266700586930938483,295005647258153567938290292,1198462580961709028253224444534,25962752060549764244564007510254200,37634654943360616014457,1904776274189510111525146331102214023273592987100935724150404259165788034012750459,27009276309283224035964,28558900489821458171881489800274558,308312980876996044913451647,2109703727635435256167126377089,15603927238160466833613998744389337281580767728506638974775287049142884571284429283970,25962752079892577376419072032875139,696978715322273227601225777172449145660036,32765309057824266592902,253900693147267739824005767,696973396706349789276969820066295390446219,2466273990020326920764349260428,31732093114755835896462,1822468994720084232015351915152,43843357562672537453556468659117642618285814338684603017884980493085254290,18012919148377662056769283984925331,302264220284781517737894548,27156904261108635738774,1904776275515144236597003698269079985120103737248448964450742900642609194486506137,37635321559668350362266,10385831793732464285973217432347314,1904776274189510111525146331102214023630464807284757904972524012217284423732896455,13918337692753071361983976816731224682717006373569132167231939240222478793113498410527587540607706,102809362414520224484963664168684383103382723001559249944373357040483478334923313451605490165644206812,207399393510119190245628011475968728702023720347421345933537538953822756108342165988647659,232516635194719755443970166035452065157446552512636798146014818165132384051948,308310915688428876219196141,232516635032899183535784464245875735306453224519325767451735209565121444782830,696981374102753636903678039636835883295478,10385831759876343176705040727319289,631603954388920033909855359428586725712634,232516635369970928316956635872850662940214467520966942353088457038118752920316,29856974723800044570495393638949629,1733325222781022738311308419838,2466208699761007570070867550979,9024387426292149115675112204876121785485342576423749034757,1904778991159231097138848599499168241723318831893096641304562443701062234331718406,127827372120326743605339974311984024978449076510749397944557753617257499735879434057851656,1904776274189510111525146331102214023273494957862472686717432374779159562881737482,85080734054256348316244412332999451406,232516635032899183535784464245875735262873816493359714815148062855216048055055,20689840644595603829858683397481233,696981374102545643634264981916586035651346,85080734054256347578266549797810119447,159656362814779672598711315653873879009525081456647931396804185705758711022659725389144867,84217731253864623127819640889918721981655572456070332428483343162341640466642098548117625001291686694,671417488451416442992463494701361642746895870692439997406072054567,19797474050411551790983690829243178,696981374102753636903678039636835883819819,222469064811362123680359212,28383378332830970234536479159894719965774201526173851634776974978746458930,696981374102595161235836397127579852612403,308312833789489383155114804,29856945013239101721368796059968309,2003710194001987033163353475548103224632118,295010370093037180666094391,17850233959724215872836854306415419,2337507670653596706383847400252,2525698734403443036390077276989,308312833789489389597860673,1904778991159352420189659024759137642931711025728147904151140733763164590203773762,37635645818847963882333,1881890116753464543982989550431,2525695111019770718121760629603,228637357430657749677896155892862952292,1137469194478008524330965508321333711951994759872684913,232516966694242077689044400131211089563848983551476886737496652901584572031891,15603927238160466833613998744389337281581035397350016764029777295651857753113066939284,3297028567968916373,15603949495577415080111934560055868508578301396472679248221708754333340903368727765988,1047163324561573346464388560443106654325216249219598925727474578299709909129045746596659373053,20852783330824654934507028097246207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 476927614911738202742545828114037336383624793323045223414773642005667815286833262689233944567062911065040315712806601672541472876909610080302965666243791286038383741012026018858792353851505389249646452157323631094792997428533981079660750951667139531963682407307963839521873969005798331953879467919164726884136920251833689851312454729214439836058790420960361142560125318984165180801394463921558516942514069827181509133108285568001852460386502390557537093340691184649436743118301272915565112376071867356384038986202940738560526865795298600909767144652360787280939823112079289970144064417762603286986348341827585407395365728631285962107170968615936505320153867563132161145205471760201047440542250914357612140832341097451888051634169691742689965737871479649469211971354350335969224484812613291337690812649762985332471250077598648476645482930300331005028113833632033087456625924931763748096942628664625212839148419418757389128476527514745318291906760214467246454144074214864683081657561549951239575181093869395713516333701022030801079430098850299481478574151373733982896556826532715738506038040616246803401271954392912066388437150327595047013768637778154086721999833631586707639707032546650688361905537312448396076893944248887682203681138866379808750111954370106127150890228243105971866278100546104327756281931466049010932415736079623414231496603643852892309685806641892023306233403209054598478717809511692555610454117664158070087589997399225991686718156547769221372383536887063868500102485777299467595479425209702617433081253085672466163968500255827910283723761818392644693215592413032589147817285989733617773022854331604162456045288712483279569347000345783880447581831956524812678890997085457707728588653355231845766449396283559475125731823653371612893707125597101381512479192130489977342520097866061862445190483520087866418713631164551652710548120659406154438456525245521554922568659905529757648417178133731167139541182129731221453072376986794932550826131924336541304642907153668965459756033667796503544514258397586081129771610518454049231317802195446191492923376488110627191736936894122233127735527340593165320877993056809239440545470434646666592824908544935025277820887404275426527653049813611460562837716554536354810198367115447211876940200852949597710776474384803919246748222531476576596194611543660980553085044940890338734705127142089883679791908796919666580533220368636499650289021177378979176246046953687305286832333709466134337739810157824052001553885359772220650486798326921258061949752843907902195087113176465222185103718236045925306142573167060227394047266272033697152430748127992417149630655283949905149082641110268018100571760770492205103121739955666830492088407250823614981711463935365569462749002936240627519754353218981022204625000265365631014688056433339568344826782920512199698994305928033779854580147968016364208178612926306163333621671684435143006290936915497100363480105921534238710391778271756011173161702880878123082138097074583674517025497417142998167914063714468568960658814562816673739737347229750323740096387899624596444114599599871975924705299770067799286519895320246426159398938425065898317496831697232495148666451867897463767053108841977562247644809971685652543467232114953986752722665430668617586746553944010801593694052056580420044590132614388880349510599445344675338150706680816667956077311364902728733278034994088983254000809158752856150315572808148850657487937890547384972857591517)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20852842771290977060072776491049984,1904776274189779725804372132036004053843817555383700673009113070933590263489930305,1904778991159352420189659024696278091465655421139843945913871865107603513719170186,2218584418816050208647251272939,10170119939399917920396470145451950572379317542,3763492480381408787072150283559,5351972358724674982123592365614946608677467577894798318746147957646633,29856974723799454256633254908503338,682521272662496915646247901424744358888373889664853309,270825948076193338073326910,575684125768011659834591453636396373314023008134237086523307783775696087418560103198666155025492962747723,15603949495577415026193687132831085850837032685502342182000955142991944067686809773389,696981374102832879579058226062518773753200,1219693641605549057944565608742298022094193,301050571432067696150816114,232516966694242077689044400131211089563848983551476886737496562829592024622547,1047161830891606378913512470236686008759735054843942938038499641501602437548850660549759018468,696967412583883564673603673563082477544933,1388473696004091666618889449435495816570343,696981374102783361978372254567058719942134,169496772555101442701824210732688614905,34460649459061976636260516149016762397081725010945452648714108555454492845652283807539209872268947789049245582504391168173567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 456253159718530753504454474607943976245931224810845059837768622294112604778070080733841996704832671967550110764335268129219806969238791281556828265103029801076253908236844199011582978159616121884410569621226728908255560406427305147271762996793973528866954188859109214246536012730731316442990995065625153691378920282294698939157738027719677377615164924794303204145235827030431188422978667482237021753996849201299373160272617902380617580931001527252099687102235866060278846470472847856526648341432829945756245954507832290422105886423835922853133338657505558573974870457983363326809570281836553351654033007098095711651485698224592004537957169105159569158596978638936819481678006700895998911654221223453812644855003917969987005318674900645992430656551845261808970205710978499620180473556588210070179573286049748314478282079847706479702292034240343974350308039879417623588712837676215929176445701869669906744411572008025877773960272831453701188735932157932046056734596632350717383037966585621350901838945178543434454054144587402699777454695332313977418282271164837261017251158544368868177188017934800391981130964083982992686451000721463959230704831255469856123987023613985067555361081497204038267563662117505789722074321228279397598995286707003902619565691186317040843117957295714416977948412989550696844770445250981664285317299875553186440461523419349933884800465901216056871842851488543084546602751804930246793956889922251896455439081893628728189778878934451134806048753601866078903197403258944319801412959025845286054764500213680357146868114658805905119324965301774707201134702453307217140150031150653157017970483731309679250544800168632626158766301553125271000586551666981582821656274129007414025865498364556466280346404383715863659135564149587297518131856849203132277855699621272444820214540408788759854369045101311220625691519686985073933853223306179896722095482584547950888317503598937749284712872340560620763366063209584771052035222501155363890084745522987853903534014049083323830859748884444947550957869854678740779477199569410859037033934676225758051329326893771374176454867328999236031490521741194645536339175173196092490800060221304511804643858206739711189583921196898874469281102074093249696292993247704511694389459240802656508427432828016010439649092978725948641230302645026169304235739098665172253158334275893606220553465495272548895041550489571461944569990105836024458687487297668614678602208790702531996799905837507823967409615761985307181653965402023515787528330575632049175834014292811328896389118592420537833228051694927124316962337839363267403520023347304685114819013965929040971859162953247248118616192075629011623383092550989261602366417137336752895301123968531759134336150419622911406721324132667037313752652906376387744067004798140503602465877120750143260190888447589824847951965418779289080880326121286981167662532905670205811459074340649488878404)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [127620817261356670728523753420334048928,224886766930850630017001154,28383418785918222079816001471514028378426353244474026389306500536992048873,51227256293527084149200695041004750526765506495905296536610558,1604554069186609381551642027775,102283650858,186099789925761307277488510164999087915,221260138991747494505654063,162181394238416001906830512773964769074,24015492136224988880823779756386100,85080734143402544896157597950016792373,301058541092115064814184246,10385831793732464303987615941830455,3525793483219698919139366250297,2773165826211092256276739270461,232516635194724692962248192391019730088927879697243517819158409968671226373950,36749301304219057399615,3050424501049752415786249103168,15603927238160466927998496858199027715521618100479174759045082252522520278827053393733,3464771155510458232878775290690840391520375647981710408830449278560070,162180745131974369380677215600582240074,301049243086313020036261707,301050276284162521898297164,297422908529473087269971789,20121943073167861416947005238060880,31436548934595548850002,299844891680750355571582804,259945322245334287285593941,279288873571240062810695510,6228816243121226863909629223116287410403103902066188363613,2218606178298752320042530023263,252571494337902819915676777259990656865,127827493559344683768202511589991813720359646153740959846872840107806617513079369511511908,4107749086650345318,3179184777706098137872320178023,27451998048306876819305,3464767858876275770899422290984891406532660522773528684250373446477674,28383378341058493021139513291733158256738168282240038085946124879304894320,4107678717906167666,210375525024782773476140915,14273696626683622885529263371116646995229943670,275662536672268804435388279,422945295812517096835060287171971080027607521423302654078372587385,301050128710209930880231290,31436548886215157983101,2337507670653596726175056701310,308303683627880109984098175,1862084288445315304944275400580,232516635262131141648354076701855887683207185783356309818972375490883646433157,287133369458513521128449748148562962312,22716853391916786698027702912460681,256317953139404413196347274,217632326569458312563795851,12549970997866238340449666036216355359299648803900179323314071650654583570468144744460807986947982,703350122884725817926260915474618700270001238453128540128066980638249100614450811337028507342942406649743,696981373615767788967370575634326090688405,297423793973223808626894742,72450228210301701258760147431847208856,2466271567593498765285663090587,276872350007501119050229665,51629064400307349889706227282600091499545300609791529674123170,37635303532075701675941,1862055270683437321935680579494,3090491794200527522647798232376109491318817737898622542359937738494057727515633575,422945295273063700673634945058465667130067703107770593616554403752,28337441823216415057833,31436620998791220078506,36601799402593059121067,36601799341020407965612,308307963849053923833489325,499298908349729660140627886,372358007833314454061361071,422945898561403265879672750284672168942231914159153215523607848880,301054999191141112865400753,28383378319667938896969014408624519672539862367264024189828125920828106674,28383378341060904335565995589947590690944148867304324996355669728565700531,425564321925098646422988724,232516635262134434264406775337878913379326387701561122186618196119229876709301,232516635302561187617154629214944536585890290215465068771919003185523291629494,28383418785918222447710713712177727593596459136359635041814254317965977527,3169263123504034425896656480184,2198842669479695075289219246009,15091717305231101224861165045065658,1881891329073755308344841185211,3179184781248035068031240808380,10142413177600879592782470374500285,9817855003816565987181850761930686,10142413177599551355144972179089343,10385831787685474004658636735686592,28383378341060301733799390430246054161045812835809948997068453583600789441,1904776276950801849710027014573818716246314295990432322442759953739965028105496514,1904776276950801849710027014573820178104763550069272499791579087066108152360773571,20203696703488673520364641367893956,1904776276950801844772508761070392996850690389339056541996261372131716196736477125,232516635032899183535784464245875735262889768933219692889453644917698734630854,9817716331555491848114816317958087,22798626846204369433636498041350088,85080409446521439331226377345578444745,1904776274189510111525146331108200699890787467322974088841105047591042219356923851,257528356446190115056691148,83086648671663730686843616574586759117,83086648671663730686843616574586234830,680645826567266807663659079811692598667215,658855790409771905004532527396740156860368,15603927238160466833613998744438380133505330932309803979234683424452590294725722056657,10280484772200271377907671007070156491901314997078898001523845600871782283525646795424514770610130,87772013681637017504902711357250736216579683164159431689061620699572241534242165347043676688992053204,33797804233626825140182,3464767863899036179763283975607470206488153683838483004450264650655704,37635591797640520968153,10142324030199653918879105344382939,164844069010805937675789447277609002972,9168609895973645505203130618914782,15603927238160466833613998744438380133505687934815033346988255402631549807358365607904,187009140817317937917257339301949074257905018387737554133073488204811191376720765707823074,81853548186593037870064481060550849173017295071203,295005499630151183516182500,3763488853160777663870545045483,15603927260779643078259550248936398689248575559148181697444645473146299996257301866476,2525668511847329689503913355245,2545513032424336043826134099950,28383418785917016876318726554369560418051983886980461389642077005562554352,232516966694255242730158102298177485257755006867723354361444245728234036307955,232516966694243723394468976869627028975776802444884687527506609526319214241782,3723985993964926137242087630839,9024387426292149115675112204876121785485342490657546610681,28383378321313443454305186227545795415928676205132151675901793101554165755,15603927238160466833613998744389337278657452243417371027354529637634811565706456541180,204721720537254611423800292325132118014,232140322929415510848022527]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3231269837696276589475528755629426410922473984514381356898544330809841304162130909677866051455893536116264214523755186340087056327693808232073289456014242581679449271504143211032319332588369178566376963260588428000310709652892045271801169953918322750392707966290939585823011381797209192428081337882953200471710412322258256935228555662291153875312825752573853988224595589821687762458731513948230615177295248146268996313360446254063551402468661036215744838338338927264669036300198366450144595598261600816269305808118496487597498767222001799728368046567472854588105467949580617551645714626831956318047470062281834227221496403461629143538022286195249699504045358990522553113691119224595982497622816010214029917419678701695802408583855507235948424473464239660669233978753574707865829921088891317122369157187480811532415568951928129865929084028664381621447938065463247828981994476285470806175110098355169778981888740037978166635369672902094488919320376350999659754898450232683585794365308264579765830027521249795924333542381796153335459775123679347035819878553407585970973412460323227047368593818777805367748814564679081788899944408708899314246267911937382144248289789959306149170767584670401332355094950575582372968580348709327442851766020088844835360366962820262198872162388967820670716533694974175414146452111778850807693953275906544123686392522851271289936304539130994914565630981214683536807344989884493847743510841409615450356816922085226374596365702258009639223089811003641493711094073191305576729458776336066399808312959804537855979822118905441725883560809025476671789773020988803317609329101495398523188448353708751140242965489075540906019640846184404515700383776151473959294284770388124404366213373632049844063862839953432472785974732094115176803672792330043309060993481363104445444952417069089103910371854061528855364793793942492894513152054441882135245363125973748294849086009910540834640118105051196668587195426641073828004817696883946709198311968433757490186006348189883766593490255817881922444862723911598738190324660113575980254904023538668565049052595600313030123727623849864893632995133166934274185860383832030544017771317101554212125127375202850485168748508436229940570384232252002621889832877733329231365622809998400447603571556242771577806570976530438857297394574650981555898557001105626074371461771127884519822613719973309760611211026486046822039406687232281894874557600695409327283077379003367749690915106509937653606741896165568590643612680482342089114734118796164265395475822245695692207830920603016916080229927890522704687551700606661127221062766722612312447166066314850527680621877115409755111987603024363714243024471596959910110877860699083938523229247532834224807565396166039377738125228674703216668286559282758076245162764923333134143717879621563761661679451723774595256047211673600917471977986778396757150872672915841019377561643956499528509771188915679218284659581186186240018307527356970799630921030372407925335608585762789146160327701074201300435240265501763747592688360504010275415561892366710698356885079687497129533328647359344859501281421794677676205162800546610746231574967969121231550460742363202388516342219661952672414755615229477263650643993402562932894396238335878400122504676818163771077263568482921584286654173676847853358451481499166014608842284625987675748064468665908908540982497361049602387911570984741780538940267568866927461796)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28337441763843861489664,204721720537269126503818060219209263107,696981374102753636903678039636833735813124,682521272662627586069231013577043929969136980683171982,301058835699517911549028561,15603927260782073194001354305661935187874154719908243945302020288887740527750528936196,3464767861488334835306412000464004978998941772138700074368729838037325,2476177510334555939558418131278,20690514100903412290850137369258327,34156845569445014835367112732191065,1904778991159352408670122664570531024232002215016046197612351122527381842396752224,270825948634668285612566918,422945295272982882190093908916859935574450348223772191304115857842,310731423965091317998463414,11330128958814595013597302647068563534335060409,264781763735840319162919356,1862080658273259230326254086589,20447046011898444968406301624445415,1267801731894731082500184091114,8578361954808348219935799482697530113227593076921344366201341538447334191093004437594317115238911]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 62124631320760539213757570349128516073177661020683757651735097020576655683079097724700317347168567980555755132452166906274417169105768222929996561718375341244816702183246267861131678336432398418581309591745528029698878997031705395206550237520517945928634528650431336331599507372132109369434809121460476958595080177111381668655941731071241177224440334279135701584140790510730737088813241684536940982620909098486643823568191160741335423067464914833287005378356644148406780544757550521994176186421268119256257337962778802729141179098385988593116377922603204163369725166332203697082036842169458641341598988803040665248054716409593061745868146393571005530969072577129705298848534343432500674357101715838058669924555531776332325447708549574672267383862941694361209579634004122197948544313814163239005412843955665800027717636021067015195367826985628125463882005282742883103471574707286803080173615769968918416103080488152141347198234382336752216123784552402971700113094354430889680766244853775106143703252362567585300099571855627007540258667449219818611681321166956490240309593541420378129145920764258913793425003683380236593244669270135440527198126616356090732944976122985880635702442950644528548515757214657923442204247927753613462834867870960281059194947584875201828567479191195632879694758961333543325569010337166607120519205722642856663048183662953615125022133449468217565907681506277408285859151892400301939895669295086372771235971816778902238537125400606217172620600351170104480757424355238318375027387890559585969100172138515815885671991745495553443563665697929170511019519847478204637317260503494680398716118211035718256206347147341851501392869850965701084029539150060068610579508358873931410631713745846135501877855977881885188959358509135274451358453476397551605220834958171470275231342347313083715036809350348379854651891152317804589295101531416972537777170428912822231729309624389477343721163619511210092924983251187015753296230407169449934458408180233718376803631756870890708160742401357119616080263763243477101175194265621040030672732447358368652229411676857631797003914758463275608539644387707208189025118129296598666259339443929846432412042244812789731189753864578891216936709827844024854347916799176210153025125386254861519269610947535620610235174352807906264205318274853333956591110787277373623553201012931232996135912170714185691801755522929070312838203330788484598609827370693808403649429005666893059902200138438990330994639482418818829568041364642386490394532224808582498961918293312576553936021515480924500332668896458685532114294370046266053038132675833718462271704429711398354251386493447137807341147687962916348874222805083644646945186347812374769044398171987353478654696170263595371450819594028948480686818185405578932885544958852641003217341061018469309517237675988484055992052211364048386922698071588226860095037363956997253357286439365208426168778079490977146132225181486875768610542695348728331588875845992)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232141209364057107346565877,232516635208199728777668085578613140800773192768018103417028836523395977095929,1904776274189510111525146331102214023273614775807784549237613481156531635246803813,19554233678300153738653375117044587,6302376021042211088390557600759516701380921734682096479149,3109852884902137712962876287918,80427868191265308566957683848541907889,3723878398533872721526152506291,2525657627235740884918936087476,422945295591837748451025013037810484092892899854754252470525143989,2436553755900015486634059869110,232139141112791500972141495,51629064364377793236068219294379738421344358961257438747339704,2416720116099134412852191734715,15603927260782073113124804710722900598302081146886717090636889537494685454260963158973,15603927260781852176348700762712155238577965294729577918990799582815899294866229996483,167502200929530090801243688399400020932,28383378326251564064235238016633696688258933098141091160634238311328951293,1901671768758992858270928251902,166173459780896683451999504693614685183]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 823757081289225717682314594417556378460076199104865932414512524774238325521636664291905689814831733920460291249136502967517135218817340999679233818528674487504231199231936496728818878566380234013232735061509712427671082773235894436332695380296609391882263407531980582664719178716870189521374965919635163684008035031334735351933040560678014365035058729326662060900854768556455940280866082289653411679717415439132215889408449103019163640356220855128126560266237444582288687689905170538129228437704023807848967698706055469077621249519709210937444725162977180564765010901752739713917982124402901342905303497778784222779639071681458197595572713246065278760823910988392403372757585403802430705875647078821670966590517674835249260514198986895649590524549955553555593756480278674061043913975877044658375047755019772151954705068573667856096305387508157900129460510702147559289217335683319266351747620829588889029484320122213037573484905090661010528838459784978456748622554284319850957026924300500101335350211887972181099901968117153553042750411421797545876871090106263364484462999726619939032625338199047251438616921535144409138358446036332904751357962239081749134079397409103550944458856725743782828988004567330524514516388813127138894423575581819693786205227549453358732715994747251016789633710548645521913434680253393391612969176146555536879336751899162717430522982403779611913851824758095368549301205870345765301945999304028488231422661026213180860068501366756621209814364628471630631227277377084360371417804920686877106502862150552832471154788233182693329146170415815488461235058902411629072245195786803304224036376540685502368751897710368316775922087737419357926774353493788728645432362740189325579411555732468586874896927456003778397535290522840654104658306312874056192271716013412096112412590189044306369230888920966951482406550511556250119090774976045991000548801346962701298851930479696551760268471334624300187493462920987416183789583197550430520326309417468797478063980707382351019483173482434608991467281555774622430582553201805624704513147471773084863156534320781659114224341139870085519309783577334723762174480567519740475805978037276434634554222518831173900115181382643597696190257159673089652736948151604729627431440014464703661686861272966730772328994112493991097688129195242827111957507403194557981330388109188420225214683073004459213447135404294229527752399857745015909021052956118490462298702887787751518039969903755573742167360299716522123618605077345207113564299316186041455669153553000734612469081025376886745366712954000881671603157507563673512107229148169342301565574970642837514275316697117576086447784934211263242181016014298129713750580570605340251219884358733607326637431819791547857272599632995520798761960795807446263265108440404250448079167034009109464659210542115724513823771338460936542062274034422690516170717130353772726093219019134964690232874580982786378728437231081459565420)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [232139142337788195829591040,299841940598164860685462531,28383378309793906971501970196764152568102168527300462404541892478467615751,295005499630151179220855820,295005499630151179220659215,232141209363909771714145325,2545509406827649010831611407411,1904776277061405025974494260881897069011799243613087057312245172875044708047694902,299841940814399215719197753,127827372120326743605366939195566827292213156101846794435120536194903439859612435579448380,299847251927201284311264347,1904776274189779725804372132059962451745874803507155775140460201388971201261775971,85080734054267234994841383487504133221,36158483019121455377511,2525695110135119783458046684267,301050276302181319259106415,2386991415660262021921964731504,2416744297419774144175472290929,28383378341060904384620823060354511300338745062993283928023958774607031412,232516635369970928317005705669750564420977665555654741562264676919886776413305,232516635369961055289612705650019538734503010136940438988054925960292548783228,232141208859506613448649853,3464767859881396713222094072395589506180259863445223978563246281239679,5709671416649757862886726563701918028788182145,6302376021042211088387233800583464162761762568510454934661,170826244504357873700946281027775278214,232516635140799862109693469234323132231512231458752953584382248912289482845320,33060024428307821407370,37634672962157171813517,299841940814130934613060750,2525627403647438611418224438415,270830672514492581113638033,36601799290461129059475,20447154954256502023191889649478805,308303683483742931675688090,3819448341754457244,28383418785915007983110983330016420564422916110325343460638465866316688541,10385831803403281015463050269535392,232516635032899183535784464245875735262895752082031233406606834147714661657761,301058836564314606005333154,162184639800304491118001782496171535524,3723878398533872699523302993061,3572615878692732755675569369871650984217416027871757321053412666780838,164844069377282134536930393012661529770,11374741344233143026665970424520516869722549421,17688360975802274486960473976155312,232516635194719755443970166035451842128216495723603970411576079396672860630197,1047161832470410257872129437458536495567822585932203120925195202188711535325048354811837459644,1904776274189510123046691511010623500429885022031149262564237101708590890905545917,256317658658102358176050366,28383378299914451115226027435860176069011527747232832120241298470201502980,8564466283776485058430660309964987803930078471,297423793991242609478184200,396614410459459433606683366254376899221228367941088296915616705811,3723878398533656513543022619924,232516635032933740939685906064723913457650537123917019443856182993292434386198,51227158255715912793182352327434671465910306841833085221219638,232516966694243720782409990292715655247505736622544467513802510073115706174878,1904778991159244560649502763083558420151465289708108718980567533415765121960816059,1904778991159244560649502763095531772582923990460820814320003403031603814649867730,748378731548128714440346129492128890402052600375946712,696981373615817341632513648589788972854745,1047161832470425086496226039986636733201960346204599339915908707499197959955084025677034597852,3464767858876275770900518551033694328517257181858617513562009305918941,4716004358291518130337363529692285454835495542878836616141181256471324777882259685545760234663420574414188031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 176759712679248275323562265774271917267310545471208209720193110046716355977492234642584357109101559785787166714775449656869312465701683636862981210208097646873734652420961570334829186661646265576747691736916173677687471074777607387498130873586997357474310808897961016147807672809478241188946661546690178095288200696200711866093811991335051275766883558828948879244888383592341868484506593787656280871529600041249095433905445226867614421737836694423974307072542375848132726057323540664190441660547453718065978989889433329527969518821984630251823010308408776973648580003880222496089607431334610768972487716317972079253272805552357201898769354298724447652648242621211974352732256243676093613873218710287301654143278577513575789654107749759844082714008051649423824818201192291169802321169758998794837180879695352721796301461659829984787513780107090378181950573447888494510707961237596922906900395420426981334465805626779292195492842297659802963540531373916078131342698351057655643841441411387083909285106826929148984563356072466903605523296187761819238723602682606176344330004917094461810975654817131075455565121138934371619868565504580425686191160812477285226633589761298436126921227903161637612908199393244167355446726897282118875294261376204149850339609681069724004563083609007311381067232473925646069578027737780622300677516445100364747106699793252750054735677051888524002658102983957956160030189421448222972170990732377657723801928828035446465087132651483453851952590079074076579778251179558211282107691378442691849834423589924419531127796737214491953045069044139291363923730946604340301518276955006003175716470718070482371353033399667231057436996200216553174944731907654274047923525861330526318949380072440682454863617608594867607544209338783610719030520682598069149014271188975288753904490934721664930825190061042849616696220806788708999818483011519421981505901243469703311159743202948745177415489723244660942540470840919287996482698970111651812096903931219529771742594735275428176780168492466545780291471531924727151397754530365340094753451966649929628020614864655457527604550151365509683131830737018107190536174188516209834218835382747145203782605156010137507770142539081092809805388080961983646874076878909121732247698154827581265483297556603809585402611892888435273734305528306277109262603213460915814750318735922549220175456534915347351626953821290091178237451403305743616390619335213835345745389445248406869092842138729826646919697143463265966855003534137024986766552595033997336326900012099450255143918903360186565367742262575380138931565748941113116957334455088290492826722781558266470504107062954367811314561106408129045983999001151323869655642648088973429732332185577390888693086357846904872656410331104303854625713056503116272675277666972292468217305215272312919446142589798476934015205378116544180814125851964618061268384627997197000731789489585032580156565422754320303916131632386224435168432357636828790381059115641590416235326787920676557601096148300911614460730568920774675285023885549650160555345540895468114882107058780139622747732689018862961470)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [207956492793932798521290291,3289416302592116317904632903055287481661475814578598210625674837012160,422945898561403265879494333435377735110376318487219010951768747774,3464772801015628648085423707083655819392363916771186375222415867555654,3723878398533818643129607958372,11062481905475316568261130155575482857850417001,3464772801015015554084817579502615070638200693505234589664400895160248,3464772801015015554084817579502615070638200693505234715872942601056218,12549970997866238340449666036216355359299648803900179323314076303277166601913082833945885587746779,425574947808184233476796380,22717774487010436054199505770819549,15091905497508057165963440762466270,114733454310287781233566183637665365503833002553312,57123455032579826851642379010500314419101208398549847075987383230204050354096250177487977943876467049341781913577,1399410589795486788273903433110456326139883,232516966694215740776962667407650182419809403545148483462373693374137659043827,270826835195344703128055797,1339477687708929922118978137682629318717432,28383378299914451115246981350611450085399774907417742982782131387937894398,19960109668266558119649580879196159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13778692879364371895285806943334254657854457906308538946405729764305725887141135976316485941941250776054711412752138620987913214841649264559595025601302945545929582828365631921181138607493831715059081632267542856713496599345893144122415436782712202016842938958210574782131082820799297526087897509825351872464135596425753713713743302308941952149193510535279335512910263664257331732132607517975212191464079105856489423189584843331198121652415813834780878008376105016391121700078718962758706688497253202950665190450926550904680719940106058515729228715406893632468906719051851662187280860151705806576404882979002802241121237778183479629200540729380065375132816723738700496271028979273282988878279180515630122229734876165060531101819881523116834032675190393724462524408451691724439319284478954150444832982964705447156489884234005186588965083414843787954682711058017655871861088331444221006447424759825592060873266317115446693581221501587432728745192505394852335517643390695794174615162376702894689054559460640039078356869287276968290312104636901689001626109243801790336238156883374283783137235967685328787704021419216685837857121410353271059872370333607021054879319404599934224539844686735938977973172027303350705724034785457818214140394599374849671845819080722933450809074176417035453547823857431542604531686141062206235231913331110492841685474784143519445448449619521722876521406659534789820788212006163748903973769352818846133976864481514161777998787291905686493567526523073337692367705328514121359517033188001220619635857694275425550103212699482621335931738938584923627073940055814343093272033608837332725870802826707216512570004250823231097972236657327651484270761366516016694317498988932603613274200642183804733544831487881157382143743897959208006163495753953790189438242838489345743488512343738813766972253801585950521919280658053584542022130205994088648992956958228923232276032270016314726448635091619146191320555853725734725418236685667779827606980674005414904946060595008558250523731347767760604230041150837073503669574567609860184300646310485959305301040459823017245716861422818557974380958894514112129011854871564788859987233231622834330447551896856424325454348085789919301681739431379206885899823057035937755852484771891739284671804752799741498369388344237747268793061113894510104477009468938555711419690352377814901848495321569850575217510146016958646604202188119779202097997137268532628738636564961527154056228378043794662089105231113824580931586746965802021797916663035859911659173970455013733263993711634200155929041825528504708755383706209656098698039388166442618736027132197666211027956724389645326049117810748454371359275075412035719128303364203881828495047374621015060607185568249507996936755378134905494554761113395868560425626120749382431750630030628380390049998487514274944615407914379304168062325334698669896)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51629138007983797104430460624435719053081843231833548949598559,2357267557714295065875093500257,379619974628471217819824482,28383418785917016876360635114221540934596198413884878259106593216167981411,308310325320554328553402725,19797969280834093634738913020621158,1017791214227927064858658581561290757905919002899263851,6302337111484120427767483500649049977244198036241632244076,761583486181348727400754414769398251501154147148510301161611307835984031961034818535086316336291594252658,11240904201946077245576854656297719891614708084,85080734143412216007620714575462936949,1742394607262410528612357950948604772888952,1904776276950936644505843974824949270828361296573824232075909827915847956021162365,3464767862292122649444809703124257483965328636312885213683982856925566,1047163324561551118907156544609618796929533059309859191268858953768682897030038817231147938182,3179097727815043363390638797191,287133369458465155092933479070396985737,232139142680035375204053386,2139352630262322930508833763723,3464767860885733068716964155217962854137822222591706970739881211638156,3464772801015015646883960658738029267594698386829815252051131169550736,3763492480381300689687587729809,270824769051853881242333587,3464767858876275770900883926399450306543072811040934716055037221843364,279289906697023172663292326,36749283285416058597800,422945295518277963585989989248360647788627741113856405643774439850,51629064364377793236139006667573999256599028743174009335886260,28383378299914451115246980985236029862972878592189099972455105825288270307,232516635369974218723469520667279679349525610588805389922377435358240122909158,38633452652437004476247381705020122735047319074937544661943002781704185053101443552894062703888695824836640158207]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 48002266106705476854508593592262012559191156357466658052079534673720828373539274676638635191142522907282099045762641453262889315863651791268674794263951252225629119367270460259129262377132863093608051616255456113714391418638206936022501423952770001405187567684649491912380654625017579379093748658058831263471188510723119048169140417242025060969402080554910012138868806138345050214527100014896361853853708226785162264962050616267296829488738586190567554216537243836900664733935033288432000784853528453134913485834198313912832779454898444758232366889026471789473205336142684110687229950530922911604014177077961283862381381773051990274292995453988383252186799724207424997299324842848332753337396341910061093286597922919040975416922546236566364222862596449414763721006715051171044653569936827778467348991791505543951367143816002344637824202062446121246016403711769672264977317496177109001611772223542825634306313557927531783571728095441757131343687760215770752604828990301298747691383128560610761645026568045762852406221497565778812376648108420751122586317476757321924490598827975828817847352532872809779604149631291561323323653997388036524198573939700463005586317592079211451614017679569728455562028112438657491710340369574001155326546710809391859127856799208686496395558505167867365412039434013741693784162052824866877219326607033543266003513115827016278334926555932373824882852004878795294509466186069233133860678709644334634910281340610386205138211467346187181414890976470244367621504610526488739185698844625667832495074412325124105916881763003237409312444199785639525587477091909917184150327709142515757109922174130006182009073730144436983099078513336240916274156136642039174402051165732774261212215415402910222653833756008013542546512363074317491556689927768527474825474101483875637718392306659786721226579786305539748088038419626496233530872997873291304820300484706547455382627453270377493734961487324296903515189666564467519398358210794488204059838877619247353433865292982590707386114494370739179012028888824615940285265287774497924678816417045153718621988052679826214366279268604337559029303960437810548476964760523065578495497560725993296839396036498439627235947475589686841270725209095267306626729591255188970756948746840442877082054037587302715734482404033331657885901424046193516840891058033431076833464588623164194364236078306950756504165484724885475508117038362668194346720716599588403111469713458912834149170607142672087539042782087115529798829562481653593483259907575076475525784270963273842305165389421680087115430822081122648336142718536077340824204256417818381729996461794316393131147248480345046834983601475124544429210344996379950694597050385721518121216652340698016240410387594778661517189532708552237095417767047859782875769627366715807790530896280566569919864862911077456196940187634238947738936897485462857788977544465983333898533832431571660504706152090192852111461328)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3109856503562993133414639055480,166173459780907564964967657078699668356,51629064364377793236139006667573999256599028743189402498675661,30830530399284500837738257286869967,23204007592447390921342438517289937,232516635032899183535784464245875735306453222003910798304785848372377034109906,15603927238160466833613998744438380133505330932309803735816053991583945536385986016212,422945295272982882190049307425133484033519255885468907736105530326,422945295273045741741336957068798400393431940764440272817697895384,127619843131235898957064073519595566043,13918337692753557303439795296704733971578101983869821593547009902586687501610348402979040448525283,2297877871589706013920465171428,51629064364377793236128117631832529233021903463670285870609382,287759176754980183470486503,232516635262129496143796755495813732714024628432851327083106741911020297827304,24015403004543193405104728184108009,1047161830891606378913512470233394798679733444680573186096307177067623537625979790368423752699,85080734143412216007620734373381944319]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 322358071347184846641563122093604458902173540086044594934779872151053977195311895886745857017140692971350649064602975070740523853975884672205029294205184597211257934424166857017304791441568318256614338392043941915202628885916999006114686713516022146888616338071898741822320467565095579086131690318709093863372869376717937786576942210225481215514975136404850180014495157931604726491671915001126745045030709778667746189708678294405396644385161371480836523693592638675709625713756972782739177734377278963820635050856487082916355576039990105781215026959088390460255667808162207326424578127681125639017526480589390320425139495655140876574008263117854615909293730778331940629553292481586958277970369352408281929544682761763644468271936409252934366453956432146742174728004260328963316636652238184701737385656123645139628304341225437156176025392104045607592369616290955020879849481051450712549813990616948494942535736643907203454610867809887252607038286996261219966195811348572138230218462667904507816299030844094441020903417750113911896895130368187888931269754185698391923776208892919938474930749820408825745756823626234827821659818566864199595953622412964053567050086738192191468024449787514499978206164493753934044495622602923251594472664213362943223893195431769568471943247661596661001069017459534559879355010628079647024322226293567710189459949708307276929547094956055913820900085031882555275908302102387047118618160005550946565733699658497369271880833545363441192052372856379900296224632912060257598039258430770886957572499549073250742245538687722131518886084137610916282890826183384059547009847535699862821820684231881140180718337702640808189679442204530712657825073922370840840245270675854110549637792083190030487351418437251499684029009239808821064888081340610739105464940407621809527944581181904453386167817444726723101891317023455198707679081660395984342864795699628411045158325507406096567643920944642174820220443042652698190858605972074391527248077685724945989853262478686902184219456324616079123081987566108233464436962872622692744237014789034757081171440939520304932844060102742762345937470957728715341563871777691004255493243688495550851883038260828530525124654545266040970810128135624432347897260072793921592006315181354541205916352970041234533873942845708156478078405008718960169914076617202916089529886668695157576149677422296219572530649550043910880912645999455853992123156405190833869970571123815850191230646656453205607765339444707025064337697977127939832759464314768892091191914861440816021355218685493606462378991942504463536193188562702364931131953082557628358708135708631890483475176836444597990037479414716602459076621688716607798258929229204767967690425597760304768975261929092644007824152020157255326951800906741197869288305099596750344744822813807214861363835657158770228491711887498512740508339456977812324541)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302376021042211088395874837350341706127811125871975379968,6302376022505140022421473780046008479412390917899193463812,308310915688428879440491529,2060145019929785963570591347722,369129250526501718416735888930257284584882996564075141600898998841688120931340,51629064364377793414555857291560464360712765393140739644634235,1548275169386144436108319689068841841609169654857956569616200115481825868295553943635243447423,51629064364377793459179133071183245111344728441457075314537601,33832327020622881016240913838126241,422945295763516162239314074022239975843405496111762423758416295186,232516966694243722591122650167661469618051911605885929224118957596348842816792,422945295763477247200592273402962695878285967822868800156577609069,15603949495577415134044992935936660070383211189386377507211312590565804022709844489592,670529650479355126082643342343235149357714134248338835,3464767863899232318228733896231953321204975715308267009975482708178427,127827554267747566705969564410992688009347145932564546727730250016637171689594803073627647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13860651883411473184844719374362826755184913052808521008322437443669257524178378679152504312481544332112907037019142271370798061060159721449366917626859240699051973140313689919557045910035098580120901669763075637162549535671064833293572994276850816116384648888578119986513582792253609058174859650691788139224002869549483699016505047898851112977533451456954823984851543686769267683741569770074012944186701713031508831250030103749399087118874139215998170593193389026618217671679584085039866405372547788697926281226448424662734974942296280046400357761923864930768622611698829685591578449011057458887451873947673705608312045078236017238672054430489521566678119233056455846169638216078560931694133149339468701013427134985384860292121433222368206417506597521507803011464286348604595305562208506556856773366080322662538974527375710500700081894437930104570323562748704900615655929046763323033202157946353190938454547690368220232729788821445738185870332912270143942505179074802667723321273395219788486591826517047392005292618673144239484673798270124107624318025458754519235995938322643261463631933584684605034090222716960440380861909790176250368311152286421297208171168802422379253508961380918205787121451761067971809355458468577436419022994661994499225005672043032925083967381834240262982833974973467915022990971275619841063860352329037613260743396387547380220673821574504880305480124497872871933288022914193057699367686314311089535927699919869658660134484273499218538991199865862436943153006198182096520994614736929124308711112342953458523913887818580605757118738445766723584740320930409042310485810809951570362344670700833812845413710418079347385930975403842884586633829264524519197868012528507297159659457144452748498775522483254490680640208201066103296052107852520857882538259474912337118510643614890437453075409456843856691440348863331154224174165014284402825820370710520071871650733758251675221655742516343583127926636162645290423762365286131498756299806249228426025612580203637924484126562371310691657539184957881731333913319224480181786326138812455319658056546778226232352467136285800352010126567774766295842652902770289008159406908363491730641520267996981103929186133127265166723152238222285222936557929723384687225774454804327553341601033106768866213343122156367588355409079077265871049814915417020921459964457816188368957739163689029401233036265410289504607477037242123254014387748886247882397834854728560943266741375285002004680332436744486270044408541944800101121161393565014073275442693914536719279405762871060521044551173980453963408673296049781898549966060916214771286870372514291287550976313549922381108287342935737449848554812170161509713794357809944758858793951853808759211701284599226241020340367665521923410037519655031988842137646192716405736304485273262668686544265271613981502)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302376021042211110175275548286188283656689808565421258526,3723869934872201469844639758297,51629064364377793236090003347551225802297097001063747461363674,3464767858876275770900883926410359945561915955424426186921909083748323,289508606471590403010042691543772886124569320502146198657161736197001843095540,1904778991159352436643699476986973410363784657483078459099729948511672978843121656,934057775219410456569950537607256166679994536696977868568729256986009595123815254363090318866343313324031]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10531747837703058133489405781462593698158179315823451323124195483818120500084680662739470798456869255110819517089768381265527175012376465705400001022857481961850480419462081607233911243595434545986202779723302395197632870921171133066286188198407398795577455104424272208483160746968054876305679595070431627345839070900077316967727407840802955961350596562473937731694849435011455786716955092914095978281371353028557250738837539257427558373836059660478231327255783617915552720857592766697735631939948051428098669318451732277091652026810542583727371957100571461700602998685377879369708690718085331885960610078302555502192917264513744779959079281974398298095619217724846533493005628822319036430738766771779749745796390328486703541251375396516629177139457704555776214990614196362765122863126541774149532048006885693799275226529054221805739348236512148124203777757385798219975436471611092379588090705005142330018581890829358250846444266164761921473982078691071252180539917035333764975346912321598627346429229581683891044208306406593677987935963892113955537986578786942637443504270377635564903828266415436856290672683222331484975295123439848587110265496991884322455535391796108600940899156551943648121956552837060752025626464676934052399545011319423553769551393733251227919743864665191878280302779363419793492723553510744868306839414482090560576644799636328773039944912704522451186912205423472464722298869226507201683205912985611794655184797639657571794459515192799364767145192997821687080149932173497490248211940358605339132630833215894493534061014491259493849520334858100255501422864646666748484285280665820660875233661447104812061328633401033290466397554093372607869267841308000276783405905888126401510875462728283116675690936940310241257479365076975668596411905992461513742448644060805943484336029589543999114914215657991297159584537406914742864995889373618337589010892753404859493895273434190106371171321155239715158904684546671568278088420133564472647698753767632659273517793141069662896035089433963330059246975162526284929488703195795194005617281041577612035013872146065487202689347373107007455337106518472572526756890388897955173006809506185010276051985627459913505463472441656543563380062663782632601712423551111444044175953624984919695548428282199643108055626064499085128921337412899589907900934924150349640264919999958398530367639620743874263283901357913829610751127861208007881302399092945947446146346795030274601794291749095252405574981864220720287404359813578817810444991822790206025336375709160435578841375508874884497058772090236301274943221415533719267178973893685660483824560219578345216525416501612843767701914139215190649844432248031864223442195906903763170779126710809972152412423012819121001427717414497438690236978480110202817481540)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1904776274189510111525146331102214023273565759193615529205215216507195778855548954,2416735833167969238120587769884,769333010381129283250719358733127407955042165056649257,232516966694242075277852684054642920476068685697601617198811270960713521477682,2416744297419774144179230390323,769333010381129283250394751047786152680879216299128887,310731128312659807428982841,37634745028553745446971,308312390509119293929666624,51629138007983797104452240024578638461810522734815798868883586,25962752094404409668349484321454248,769333010381129283250394751047786152680879216299129201,51629064364377793280751383441027990967768434200025705755163108,51629064364377793414555854632211729816982743835915874791045630,260015434130814987577642650132006386216263993789494078281955391999]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1257782851392255244405524958107615292948743148413285282920443180700662389273880431955419053128844688954422753789700467998681468591703023243760153970251766092398375150429588368817820485935634963178220341114238553375144663713461095138141789032899338602849772621041835891960765403631924510200409656816080303166793632917161712444525217267525626021983616486844550057484637044836876999600064676138480536336709226384921221412073363132870289493577506430303902046225503571386008818925798006831464620775689231168988777650084692939541570580818579463672366070004865312544172296341435930949814265296952488293963287535513705896855073014896498917653578000056716413427439214131789079819259514019007902868027590008980947687820987260159296777478606720581637167318208531469092242525977913492836888148589601825371738853947824836052863907504023478576950191175108028727036275479764337983517638934568884257574145067196706361691688303969892913943513473980667925052013246507983060434367078645316286498906924138665599143187463109591933084755994209710441973568919415348069591734891750789343690695761815372860425248352650279382475930572058886136097994801378913049373310507910826670975861434957433811152246068692645261453095421009028605366518660001572622691624845748246609834277591893505228511205902682402494982466884457615903057164690356545045799168500325501068147244741630245497025797394081833947044087525803266471021565958262862150512970141150901592398237750696275537445187198354906971718216599713771253357925617091727442414314097790700059321227946823969880515974827198409218067261163604173316348409168943914780376569342801770754698178712833597275710643255998700321958732624707570561176852770907283611912720639016179253907443478194008623506360227521392139511142935672201871919169669129889385051983136221240413253036780652371053291283600153997201386534948547651266580769499460429907286514499174041931755721397671576121779649836207780197017313094511868709865315811765427551763072402678333128475968335268053044584832706454684831996139562712536449558421251302997720962027638427088700301549647776844025916988605245142776089086780187745976643843991498736611471266896820554754501851185447858856605422456956151092530232091930580176929586857961115740084621950291626514862376423576302222270271154167942817298416167252612956944923649017421884425192220527230884215438491609541390670641502709897277079164574471544597190423103926672476617716755262376396199079840316627297926433567201421360359170361863166469318866317106075071554894581347661520727471229979115665570711473343316296040120026856247064516119828902386180883892591284697897599280260320336360559643097756273986126551853279109678435066754915894203282095299560591846288092178144379634195877874001637105056768628851446370160020656915508347502153053464180318887282764163816107624712247712136116913803748907998677727124144551745161807268)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422945898561403265879672750289989648941809426500144144208255826452,6302376021042211121066970638173811506903983514181621299733,769333010381129283250394731203268675916464208296000022,51629064403302333547374064815728037705016942258116268708379353,51629064379355262416930408364144108298510044553485517017365210,51629064364377793503780623468974658140147625122015899372796635,51629064364377793236139004008874618779986091418021244051962588,3464767861086600246418894719209500673297500114805970211868745458301661,3464767861287467501948710340476465315849946048795979284818194316180190,51629064403300505242992590213175882931434385398037524455406303,51629064403300505242959919117780707653706642634128159835208416,51629064364377793236139004008874678230122196787025539402873569,51629064379355262416930399723918667524136316698563564442794722,51629064364377793236117230589933052895280920486933238979541731,51629064403304526022940958994955539940516065289788625203280612,6302376021042211121064312019922964845944812508483050322661,51629064364377793503758837421069028359039902013126049879341798,6302376021042211088387233638165739471148398052666672200423,51629064364377793414555859285645945988533537624360689010522856,51629064364377793414555856626946515985856400356448205469432553,6302376021042211088387233638205363223812087138496841825002,51629064379355262416930399723918726974272422067567859793705707,51629064397314194536452536776890988791307737213897916317743852,232516635032899183535784464245875735262889768933219726739819442105665431157485,5284572492056798382636924827897397531993374768827422831870811363916526,5351972358724674982123592365614946608677467629883774263073570389539567,673062993008737649034618463883918993251866507116049626427352562416,653316938320883176528758833693230787192073676728446668067169254129,28383378299914451115208064483139127845026028383706758722135645698867378930,28383378342706810799070696051468996777146397926312442643206732024292621043,3464767861488457452918113553183546901531922537418508475499085116521204,232516635032899183535784464245875735262892427713729855065695254961458711247605,232516635032899183535784464245875735262892428687404370379023172939175530117878,51629064379355262416930404376460101136721797275979937790343927,422945295395678309719672322178332746998101195066063612320645692152,51629064364377793280751392081902696611085349870589042484361977,3464767859881396713223921083306622663626605341634684765152237371833082,422945295910596811450655601856535688319153235763645803167525157627,422945898561436204109098990328464265661202859300652140860305357564,28383378299914451115208064483139127839708547869102661772133879594172431101,422945295542812859112736707426153469980961931223578774642565102335,3464767861287590197383912891677794487626883544767746884518235583331072,422945295272982882190450720840700877174391824982109623844334779137,5351972358724674982123592365614946608677467570640210329331662657862402,3464767862894405546208066303698082609927468706670861832547001513065219,51629064364377793236139004008793489165750001128618038540942085,422945295886076882796578339993739502739887450278388050808798493446,422945295273045741741337006076105863834660060101531165455501540103,653316938320883176528758833693230787192073678942236122893816838920,3464767862894405546209162474538468860225398301928312358613373131471625,422945295395678309719493834538341724486470470480312312486031571722,3464767861287590197386471456223432536958961099974871183879419270052619,422945295591837748450489746150390827030788485955626838189032127244,28383378321313443454305186227858049414156883833283805559532484893756144397,232516635032899183535784464245875735262892428687473699858107114398990678145806,422945898561403265879672750287995806948132052690788433617835309839,232516635032899183535784464245875735262877802473446372890311569186909126277904,3464767861689202013016015849470389458317790464413929829748559368731409,422945295395678309719716923668729808244390311131706982189531183890,422945295395678309719538517707141563259258025385525795297483340569,422945295886091860265759131398094853279787212104270122177032141594,51629064364377793236068217962636713927543237382127321552501758,51629138007983797104452240025146654899659372110516242395479039]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 74031832553753444694761408841500631383525521397619020217881786799001837461039422635219896530586334122654273665893017376299884343646681529131919021425679565670175093696292570372068699118641116519165926477469344407723601372991944060660803555303551193989179837979706360136416326588548441468230071022412831494490316883402400329244235688714096919727705834252968378366044690236603696607673830641509298031073972543945216933622049085400706349080729829355338644466709733121599339174244110928391794684983993702125265250720882530717763416476355576366793366524549315438886466108835620634730913596780337055664354857505741345562458583804620722233173583011586918708190647215039407253293526252224088717404180936263204263402357918479293874244856113817567556434038726294302630343494965305619319481907996414074029493997880004963883501184410579300104971590684198841799064289909669504679176945195411022946514601833446225615708398189927833208690532760869867000895128297226982583953605739604547196161093157677121055945628309587864008172268678061213860569242836853137211735792446568571333553434440858773576501682797469307180596088063979933633935877054404714813740764905418368502629121929870544266776366232423275361457548177970557492461142562991823804784231632390754433309973782371849426548107086690570613016860576535566786627063844661094538079861779574417329877685920296893891491069323550436812341196126285191414239115676673471732910762298823160499521366425746768786239370566615533423352372198255757542426946906658930918085714770591381126078040387907340261176510415506664410900290615243604010172291963409836228654052713480319675032206745537480090681563899735939761280743159566423777071936609975718292553517542788352345634465660182870418653388001758785905242115668933912473989072760387861146942342691160576114671912325626526396522080796034526114206640345258239908824049836202951828430286215713057097268748158187748989038438358950102006085598021047975348921789994803712931493182024160255635299119638852947439796074168743724983767484667049528348395579629075234287271230307487289824555956019006721089395542126312043045767494387681689401954124483960365043984666685186630686611218748852052985292310815108989242607393777775590174349080633134407268533030686019757168959627368119936215683701167167467114922733195441521791404879855487277420956608618152836626885461146468588348329058904999628500369533829036697473239990535942683240953286684591740216473763710758815124769049492766112869405991463881364092262000193952138521158340367422296945700623468789993641943787604610021256198925147505287496344291867937030418317209091120782757426716185908983142457689197787500335222321276626717302225312346949089625552950035367969591249965597206743808656670116929678073499047115190705215040412455818560618508147377766499874783487278909365134445734393176689636506986492613042920367760171699556789275226621502835575203999593708966135338987231028113682365348298330293443256886254258905232699459929356043415772977461947699281745055371925095114561249924837220764861487202092901233296563321330352223732269583051984523620830930583216348)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28383378299914451115208064483139127839708223746723665987251946612439792652,28383378299914451115208064483139127839708548304896241374389343886449458189,28383378299914451115208064483139127839708548304896241669591325254196739086,645089415534277146317983987780444034667160005960378750454449093647,653316938320883176528758833693230787192073685288546649771192138768,651671433763561970486603864510673436687090950013280946656680131601,659898956550168000697378710423460189212004629341448845973423176722,646734920091598352360138956963001385172142742416380207066634304532,46051916393645517865535590535046301652771498827596372938619790500327373846,13084452619153867986050293758352826908156766638758781165414270459247290219937015230391832353324056,156175100159911166103623639916846133128821888936349713030834664557473866782876791111564314,3464767858876275770899421933976944317019778855432953945573189810961435,81960142633229546263728453943037309905625461528760460500057116,28383378299914451115208064483139127839708548304896241374389357081931168799,232516635032899183535784464245875735306453223951259836174960258014657855011873,28383378299914451115208064483139127839708548423755416305997064564798438436,232516635032899183535784464246606530748387140952483975503849628835663517629478,28383378299914451115208064483228336272996477167047638877878510544439000104,3464767858876275770899421933976944316370702111056545095200445528357929,183032922590830846496596783865814517815055005647472676913628766130322052804651375698164778,28383378299914451115208064483139127839708223746689815621454758645743270955,28383378299914451115208064483139127839708548423763879377210341104031153196,19064343281239156018508745107036881485451890739300503377063246924189958953344309214253,11348478290160726419102466326495979003625424908824418502473999676644544339302825596394779114093615,45059722964660854298917955191681797434678100166513078808703451482828356658,28383378299914451115208064483139127839707817890541952089348217159728217142,152215023827184312238058231641702218807,554586664881610813999460682739789756893109524790431876266252713016,232516635032899183535784464245875735262892428200656255288914654003520378649657,1904778991159352426770672133053752308585960438526176795609669406469108388444027964,28383378299918468681042975944698049966617044987319207327869769076157234298,3464767858876766196416378899499273677565557249428614175745558239820923,232516635032899183535784464245875735262892426577726711689161257785341132291199,3464767862894405546209527849947801585954939319616177146326087921613952,85080734083975371739830841334800858241,422945295420198246412365417609184210365375096291636566388095892610,422945295420198246412365417609184210365358171330161961579650006147,422945295420198246412365417609184210424808307435530965875000917124,422945295420198246412365417609184210365349708701634426051497344135,3464767863698021783701417891482737892849632193064735659665693959568520,28337549971198377376911,36750202129710532738192,3464767863899036179763283975607470206488084330182063352403770106756241,37634672962161467309202,302267762221753456221338771,454573966659204268369427604,276876482852898336198147221,276876482906941517497285782,301058836402119036642311319,280504588657459513487670424,3464767862894405546208066303698082609927468706670861832489826908421274,2337507670063300966395765472411,3763492480381408760679576812700,28383418785918222079816001471514028378426353224660941131642342992732535965,9817855003816565987177447614856350,34156647478486546852598143961939103,2816296126886562771884782139875535794726788913514160439779308725905901999580396704,301058836456188620181388449,3763492480380958365525487565987,2525627403056926584289688894633,229721734231295559160282284,2773053392567967126222205533357,30505942512520507894598563736075438,83085918386032233683047832667863661743,3763488853161065929439658785978,25962603507745050016952017342151938,2816296126886562771884782139875536525522274416207067514843203805985637392455974171,422945295886076882796578269211018931180899289131661041893341707550,28383418785920029885115791007849418307932520383396773541511050542041054507,15254214270175963456093280316833070,51629064364377793236068221288221930177588854401609123084156208,28383378299914451115208064483139127845026027947892622067527740182307454273,166173459671961585591537057906481249605,3464767861488334757482180563346745184431278066312607510499230112595365,159656362814779672598711315653873928052379929737055180252876999953877300690304366829092282,232516635032899184138754086658103808247687117222779797852262027485947318549998,23071097871454722227280135289860395217078472017568298461165828221832364736595961724403,1904776275515211644693403803187779427525117437957825865885356422345178822812679676,6972954820945897463542415290700317344769618121555184118817031361056949498538453056269334288746650379168660991]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 142053307549350754173918270916944666603184380752975108228874721521381707378572864763226254220853223806162273218220297563897977255541386378858963289492124825701626979444256396203349591024662135602934646549009461588164073058997327720777818703579060141510231089639821556895182311521255070635698658201891563713516333960370455642574124291393063350407859119044743213279674991620661341884155418368837475608710233399096624954047006946553017543419834493000363205170161860324033334481786059402160811673789063925526028731433815845380792022780900883687926011325705368934111900408684839479537436641905254305210186244255519494704466297670253755379309782208201199041494140762143540586334976238635146075209722032427726303494407051043185649657796125974752064672891526908775013486220897525362219373418888818611769807956447185054218458722262149338705630787273708449323187592173434718881821058927080699286988038237461157538746287433074134408035711888415779164536657889786287411443640949064228997308343335725421838897862419561418704984274444536595628478552652991424327936959759559103674302281547591366661236447913773799894414397334162082410535671138515437037734509017557823392966717122269901703908820952148683608811775718938592364791349811157027836496140207225159640764870587942777617700785459998608525108363146288028718411526672639576526686245062193710272279739174129563783907678536887285778149340329250281747534201616709142561868636750883234184438211212234080939390991358310671543904571523663278613998485705064752959043212109990450921261950970610669772897587316173893150326851397106124097780417788710565643094106256289377233608444523073646785475439061788363063257003119450681760828893257981482524371724037200241485841463580126496452901694035979151992576195701565736717628333443491374097102738420800414960569234967510058273952070954343270226067478864187404643549641393774602522628806217710460425489025756081837515429114542884116464245235862474441752113026225128771010107822846379919312493441232397242392769251211557482847245066946677680253229586596398719670434795169245267872490767691040129370686817498446733117016733332015097681620860309655921625440148436483513369026013396887617955943402687182738139036896470026540102113831125924099496953829304717183325872514180887549221763385788583641710854817166590319602243489484408234804189405815439514310612659470105081086773920014460360991681371381504560220017725180181582706606494566431981663456984220312181316645546843119450275351316995042168458523530719139098816759192829729882053761627717023925167423285105167822842896498639863869067163761011754890164811027862687570203896055555527770962931854528987334895057586994377851788679505569930386622441817955947736383467570928888435369883843854610015521256716962440463825409910861760581618202190830842971151602169004285901253123634954419236096728841486422344974258284171398810523115463268152416589913226440936647258714881546952674662375723945443458004034384748503216444750376262930113041931077872669718463366220169004797209461009935923799647562010264327854714324580307243996424740776756959134113200996582986590119337215089162443767714906609916420045044683901108013364192199186815212931770657174143708430663615370399490508744833851363214099069)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3464767858876275770899421933976944316370662492139289482604959791988270,422945295272982883286666151814352761109801424602727919469504806878,422945295273045741741336935286738827738591669164622315577597542367,51629064364377793236139004008631229884085084486767943831830497,51629064382348418751509450391746119429363978112992478280073188,51629064439226774543759101407280037658522467054174377124085734,6302376029447272843305388025800689440228250797981522247656,2931576218994883743416842469356,301056327482821820817915885,3050435381382128947448821465070,51629064394321040342951946757398630772923170766076402885509103,3464767863898889039234888426574346890438378277645804673926977121730544,51629064364377793236139004008874618795702127073011423323144178,422945295273048737820094958723051252956679087953132795151305195507,1862087915222287744670555193333,316485243743411368444346326321425746109536685681529815217358533661595964933765712165637271851032048065965044118863871]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 535311272720215412197468632542966090806345507441271292404379763451879511164513323524046891672468608640114160703089938503676638673927356732998119638054861558779752123472557770709845117411804483168325668360655957495255098300440678241233914252977671332925104649260531461818693607452977475012608659669488664886273670248159582261991897700075685147349867481678087345756497903108011561051065568151610629964559693834416338808673549927671007135440451632263395752224740340264721772335291954599500392482097780957569897864820115735624528603678571102195665462149366871652901764168451312457699122435941949191129115343248844232407788782355620238104658089490775884060882887144551371497461669721713203018243353668051335298136325158083860681083682636114595972912305154576514692172744880502321008661577850137788711816611772598156821443274303468390269841654204148041689244137459874446266515883528286010026809154110901844598066092306170331057897764193957838046283550478543460613314591370119763452888841779938440680163342329326029741140871782026431563535992822757758318007808390583017031902525414920487187401025653085257955652182281372816446649561248579460142891158207899563233714898026315981994178010449186321831220860751151390293728801653818197449625699244762265647710758499298906253622747922798811584862368181636215047716203143146661158352969230965158707112687109899658908337551571504914622546242422317438404923352778537718391912422775997985139036840644447602426726625133074129514314361879137175532715121278527908553507373522732008729705397570824927374384280974778960555051671046848193977132411443292392989305225006283949542264948447544207445139406829032179048438528001503247511757424620291487241250258996024830692834828266221455544423945860030273057404430540287811509292658424762355826566235538265501525976139967190182285183351465690235155311196779363359427243359407505979907986940664425892997350817082355362140476892051741279073651155083594578465596200492745115399485517437736359257140770560027773427812325991181549528294513719610419228732319481210194789231296698694871910623527441065350821767824914560750167953515100264685710617329315365037935717225445277564626306396934763794298072798176041108521864447594721186916174981047250691073796211779849383366381333198304087189809602576628982261705522793411870765450379491005643891391302111648742009146702897528834341477075958595304602315349404570458217231742472979756056763503170673548281456334532362647404189414339440044145392177800082455300108503361190097558280706860785440255615567384300240838311380157251287458663332207755112068183531904026966528304787383886624037886231681899208271494007153637430163647861480769827577824393933247479925254290441821021760129019693402145661882952615535048043007607280383407371767100260073213304428176519329071623428544750617755926367133916685400147581)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1904776277061364610738066476217241184873422211554797934130028324176708007399571477,233954512971077338478296328818024562710,1279386420509992272720884858198803522591332863064183034946790651938425659669466176241289805850,3109815400085126236027799715869,51629064364385466521164748346866761288487453262602537180381241,422945295886094853422227585690045958664200678946926661225361489981,422945295395678317392778925617559185204195673865582902873098076222,422945295886076882796578269207695455345166055730052499599759523931,703350122884725817926260915474618700269999592948571209942559033555060332037006802144995885922139815952480,51629064364377793236068217964746094444355452793066829501972578,232516635032899183535784464246606530748387140952454261315686508926619939225699,187009140817317937917257339301949074257905018387737560115978821687521953694606132629520485,276875449727126210991505511,3464767859881396713223921083306622662815269343407360816025550548418668,406213244093423620266147958,232516635369956117771359202217723028930679467084637190454439962574670582300794,422945295886103834715476609298501349317415844154963997814196322430,422945295886094853422227471349187930194325055564374072837081972864,232140323001607259262959747,51629064364389121122729949290237045667656820588073431573250180,297423793991242603572084869,28383378299918870611740411610372436497388496123193442880766477609307783302,28383378319668541621368189009233537976523997268289753144457343725089374345,422945295273045741741336935286738827778209377199213328261893636235,225987339832713302038835761147294695564,6302376021042211088394545284727034185225576705735183876240,276876482798848541182443666,51629064364377793236068221288221999522782793316353213405118611,6899547187021019832743275513984152136837206856664390835171205403058725039747514051313699246062796380318777511,422945295763477239527307231325071740567855462033971233259062083752,696981374102783336584288458179772557344939,377257299096744082354467557663099303139504118396016141756834890109358267744437,30830530399284500495442688662487224,28383378341059498215737413858937184311970334855035367197907285373237903546,217629966953473944232968380,25680714168521618997438,12716844985047559440636777107010851618252985079743516010112588861976263054676337081091016633106637,28383378299914451115208064483228336272996477167047639320762504499807895758,3763492480381408793662777606352,51629064394321040476805418609418984760876206345436746543841489,34805823226624287072301441459667155,232516635194724692962248189390191136427336926712117878532052371447256848842969,244588336937365125875562251695423996123,232516635032899183535784464245875735262892428687473705903326508207727661007068,28383378332831975355547649885209098053832335425257101905996224405819408606,308312834077754950122193120,301056327482821818400784611,28383378308148402561363195629289892168011082684087699469738868679076266212,3464767863898987118948041360542151555849132628933823181485373920690413,51629064439218369482004191893766959813570779495796403734888692,5709671412662073766546101329695450004703854886,3464767862894699905094570406647433075256063691144739474549169783619965,232516635369961055289612642786449255408459259984507217076863959078027373363584,28383378299916058273997540643552817647027906674575191652187135467698045315,3464767862894528241642903970095594358009528404825511046487645187522951,3464767858876275770899421933976944317019778840919055041753409966096783,6302376021042211088387233719453825748155080844133341806992,232516635032899184540562178460900546552920109868505101312324291234870687220113,28383378341059498142171639028103471548854301555986490708809061996376146325,232516635302559542112646347859632931256994491803755704878121013122977848672663,22342597036870073825685337074801575627087569436584206053097278030513520959203244655000,20284826335856732030056890752549273,51629064364385466521159293858244485807930601867729461168095642,310731423892980938812473755,310731423965038532850401692,422945295640907541697662935197692623352707993906596538673932845469,310731128745075759459647902,51629064364384005554832420476303513556109240853169439325340063,232139881090491989483897248,3464772801015383448798885387906443558735938791418968949849592612307361,310731128745075759459647906,164844069446611613178221938290722390435,147223281904535006544826759450203358007013677999055353625769438222228385757984271198929316,285340734711847585269072293,2060125676673878196547737534886,28383418785915007419071805808363584104128787419744933893058599851341955498,28383378299914451188812756545883859193863891556162918832384792080243737003,51629064379355262416930408364144029065511827010689406774591916,295012731618624760841421229,51629064439218369482031415813403424918512769622165970360779187,6302376030178023618408714830782099582633012033193885614516,28383378341060904335565997783136726996267183446879518954072529261955432894,102809362414532162185373103803360092053163573401994657587115005862972351931873314298384459423972082126,15603927260779643078256259239502949299561752657195820402829229822931649554032014705136,257255552115633730314575853750697555193909954769192831565385630781442134203374846337819046868592734228412385046352545711305769471]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 43373417571930188144459886573388537139203461260168822594580739951538525471480802362262746442281428850968133662750527547087985532073915543533882210240944522542013486710573098873582906326852437496126194753171181149199317652020821874262005303109774425838936953842088842603982566583875776462445420768186885409221841298765118404557381127888287476360522457328406896111533666564317553864926073254822187003186619719057984418681469197419344970901161855241934793942927179053104099153828254164585766130297354560636052045402175291893328874490837994181582900314656856354738412034822550345973518791100438175988329897760186248896923760489523884402583998795763484018106379121797070662281050879176482247191751074422127190643160613513559590981070391425765415976078933210556691994586596780444664093927652577617408071005150252208503648845779769182071875609359110416165496732859815671872559598603211564464506802763766363236895106920472583944328889410829860008045813440370387456960532600259957972257164677195027204563819246985937863664662287313728263970240400741760703289444100411630372925065012132800512574976571009367316579090687285967941072325887856063040869965318944461031559996808890312787393728523712353531223908843510832448223833401571124506657301439991086065280844370252036258663810201026671758328834721099836422056347326416372930322435303158658842630539454321632362631020184440298469237216033997973325928359124663542225448650888477662530404445652051159972825006773001647233153636946400732986662284422088540088590672091456733649244994748221541544516113587932229903118004610671956441886686591385212637589711988799320847893602991045761440453678496719510611352915632634655007816563954830951364236563081274222725876696831554215976093459134102396676173614475050540759265538312826993836298443526483503769411501052879473207536156379700768225181253787826441974858071789886194508427701171403614833274923252693730946206833190039455304042792185427740296579065583240504334595642741140387314152469553156556659996174387378811697407739920738979612587867572194463242326181591481050774646557010790150789733772551234371483131124718572193745682996195692575961652939631462463082259064043916099384058538062953512750780991731345363155254715069080412060806303413401808189877745597235478627269095845351542303585055793170328095166584710148555222511961154186225508784806329366715722132216893807973770016213132209780814087833283833278926575065661263566215436457537770467093965987121140542716699519767582909327570244063399744242231836091723526679865449285003406270910353677469987147832927070251223656590183734988669038622609861288276890595457732417970451201906456817675882629647450003926982716389861017005103233561026039463885464065063719437901534364998574568339175318037425005208650660482828510711308999088895384340864431975418558516626469567033901849656456849820768587717267061849169062057241051885110064606026506307910822695364031165903202310516651062618139879543120645395394018680126709910068425692367534714721757514437956773822754979703139991985116893433591361311510830981879788515160516124318976809063639376745204460713584553978478387985447727316062460184031897842197914099245444943434222314934331764548309190395747557549442200620197771673557)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422945295273060711903009610812654018869829320875950242586055459358,422945295640895567980123692442809510113794757578887252532591378992,51629064364377793369954364235150483533911306714189186607661739,51629064364385466521159302498713236212565974191265098910450349,28383378299914451188812751795512763583043482448912576701561427191745790662,51629064379355263353610708693549606176615640563165789817193159,22828264259926506093415202551507455353748171189909370131345071006039478252794501448392,422945295272982882189870841549919960573703467069510359878963872536,232516635356504118014718877453226834466482890756102403589458234310696065352498,3464767858876275770904172305083444838108951864077674052549439669978040,3464767863697874568337195396906678628599761308989182588136352778601405,28383378341060100743848430527061604117893383159538356411448123053742867449,15603927260780306144727099877080008140611841728276825030495502238512783761657524700155,70273840984951257784066486257665174140715281220034905632323085570500711228678289339302080808129709055]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 428411942658559941072206615939623314401101110479213949127103059245848089609090099638521143604290493073083603693686350210689641384935152261094189546167192437453709910973565643940781441847787021851668833096568527468182087137828507885351143566921656674934177048552117300245052949563208066826028540994574828523019545787497995086095295293947725270893308872444431466763476347117153441659269591645244630797511497452238625819859884455502882097135778191292495912080846636019280715413967229651557910787953079293207319145997509704406418671363656961625090767538385531539239258007078848653337681020423788208544571179972251709775577016992043632790528849853758769558329838666481388288961878110067231896451466325354016895639652694916346782720469174862253531820753118963260259138841607238783338897029759517655044183714736613440768506210195737767788719268132573940114191344159760796263971716399527018296161044185908540249971481312042109852300557963761550258562438799849684669912053233518747704384720532832329760061104638528429363658496147576785189611604430232309331562195119120891051133443988777636128410351977689252271188610638398328413178189623758535691144375745806756675003659130017496462972144855748242021098647586289776553419177435947152935441942745063391003505288121890825283823872077517511408488729104433843221633084665965492749613564663119821074268622054649820632302729354839737954116538680881960977192926479250289856976222358304316543826171913117690604063547002813541827312750717729409154387498001449876501252586671938515868307656412123118235539984793155883774880807681434936130420013824896279641046477555326894062574238763674618229629471377767557799046672749043249533998085560571985230504825208671654230100020744996257518463342063246345243653931451549548079003394467945546217973339335578945322254836070637889246266707395806815012082621204495860523821428721541903277957356809305320553713695042186034997558210261997536371119855243012826152902219398880600525540608455804276586481841500612958816706871004317937674791257964021233195797973564656310089473072388172232520841409231019584161313661094497363582879167255168448756867673422650314406101923534799977617918291991006369342946785568419066975592731697200896395947261932874440436084166370999465521851143087425176747817093406168049032672565788423234783258482265348093824508968955118883930025904362359115696031082481488733203440974607243749770553552263517364015726824271431281784108336560324007508304573109758239727908161125188955641933100088252672414592831572586355315817073103355572588730046356387684607765213320661176529196116144945655915949248415512233524287625797802690962660511058960586601611235591219007311990312209607721211130394538239381148314775993628575029755555371109081827953674022304614567537277572208437671755017534586128785519930804942506593559260529653091985227038527005537532094607895039906682226240915935279602268)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [36750094003724708791336,232516635302571061649080054353885592744178836526667583668238358394313079309355,422945295272982882189870841549919960494465633148689105252022273148,51629064364377793236068217962636713927541171364838450746672254,769333010381129283250394731203268675916464208296756351,232516635032899183535784464245875735262865176024579569395096905735363747431865,640643558616569128300820985880018336442548162316457712511027526539350519299842193091786704211201413957058,16718876815424441586996226716651307264808185079332386261966741577928996643628287661882972218637615690237639456968183530492629591624173019,28383378299918468681042971194371708272090962444315455159579995609702385116,3167655376738889546871043429145566607023311185811143448807619139259145342535963518727152526846260217516878225965209273827,488886457680508903016623697069393501879516949898611328101394634587041243161581499731888554974748906705045716839187944,467947076757002577675692197882317877254940736798348181733020501260963070116003378502279549985949026698149523692111359]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 38039019249747140467120121662241051329401612277996683606485235862841423291398774978290395820313583134610780052882291740366010167663978339145894063168583221266389120067880477925964108594911061674256590650944176266630456333344596870811068267917254839415349353142763696805005275688869750793565084417322454516020308132959798943361769810951326622367527912465590620524789923031032690171848663986532412547919158568069225552955408162553040980336291388992962227732922961032073909571680830104569409956842273246770347388784536108855744167862827324316129869477293572539977808305449420222257272316557319100382509414622960868660140807887680208251812023053651116333269411131094988874793519193989015852408491685285055623663868411208098139437713989524815109860883339296731817947780986767172624407971544698869917560939985617222926731305467946884872953428134039735795046980011597350569228931118913738502794088067537437718678786806525802173646006287584679953873460313193555903378063191188020520277470553573712517471595254733418066552875900310572369967092349720919623325113747321068770617474567237023758988756285685814488933379992153133851246384565260362133704842503805039296406016191850290925833220361797568374029671812581644252178044805796922809162771364532030807476795778922747144224140864910592601401203474175317086597825256457426044661059661000194286960708028972379075841607357501996348352913931093053499238141465331008089230540305771309737256022340231221481027208918589450825929674025024696465035925125695645501133215198769267267394132778727760640258891537550916746980481424657873036067957502798350497282400656492795967455790795109129818274244889544440074818624415044107995915377877388967881498375499904992829125898464699256609255111686303666494615429906490536553671020080231026958756345685477189488628017799966983239633810749999951463834313373159286109323552515220536147346918258158379184259520510291650444290621196016908267876350724139716802798924992029324965348842456086692975202368388789231172799341075618178872596408494995775924840986582860884015005761638983867718922615558767882595291110619176834304817620348649670020442561799424837969752076274182781442343299696243326098726137067356551164140480419984876870528606636115428701793973524196360869606186906506299792181572840020922580471986114900066625869302890877058283418828994855123869003233289150886789984080935268838816046256663215431419192165230767081900206159897506606972086502396086010042712709541016506579456289974360809661726248114789768068871881947634297021832543886771197546933750571660227757464150068321986449508415614390775334524209794694648839010740724902706783224626882273701718811717194735203690653289917229691725855511138935036459206074548585748517530454751428089123597255823557323522985427192886349855841655338389503716095252427056383418460844636158775124546215840604767524)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28383378299914451115208064483139127839705221682687935717138877656981096112,1279386420509992272720884858198803522591335854026971556875277334226839160707507728621450184374,6302376021042211104730757352923643009510657542487501227703,18580935525779334989997342729717433,28383378336121979545362268275626185959618601182054218352108986392265410237,15603927261686698891166240573392373024452723064964690535110998010993915021404967061182,1241477690801010660365193401130675263030981,3464767858876275770902345517299676958090110756862987970971739683604321,301056327464807408079783780,769333010381129285910067776325519827261309964673927013,769333010381129283250394731203268675916494995428001638,3464767862894528247633233583098180708690650197564193346818783638243177,575683304614263285547330569235806692741612088626429571510589433395276539064665174150022212647236829529966,3763492480380958378719895537519,6302376030178023618408713775987823992441018488854584543097,6302376021042211088387233638017176993108053123127622027131,3464767863898864519308061404797786388472452195668325582578869087815548,28383378341059498142081835963470000134870399878896815256968826281346254718,8578349728613236403327495369320301222585345250080587169081057736757268328782936516327363038201737,6302376021042211088395874512722811847395772558911137433483,3464767859881396713223921038694241236170490016608754569753363609864078,205417567735113337932400148622538411484643025589901143777161516705679772865875457283508169,51629064364377793236139004008225542050125352304750607086176221,232516635369987386375661310502472175519648846434496499029215655779899624703966,51629064364377793236068217962636713936010735669864164784130016,6302376021042211088391222214737585193727332949005404784609,422945295272982882190406119344984388718188585755681575387784071138,769333010381129283250394731203268675916464208296757219,6302376021043593887051995762968388150227009046228103383012,3464767858876766196416378319619987548947060616671876542917310730782693,422945295272982882190138510402602021240490157136607986419471009766,1904776276619356199556060050325928512636708858475243825981600939521397070939604972,232516635113839915442689952012408683695497851175388087501459158192956357527533,3464767863697874568337195396906696573258952895683251424650879281973237,35340406063431585333489819584039719740439820344098325849740135112365099001,51629064439218369482004183252892254146075346856479731208996859,28383378339412988463818309442276730759219652814427350656661555810670004223]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3659807177292442196950815806103741873912648231467212359627665881715408501613417304613832241670490946299839342215106750412129703528954622770035340891665378397291430419819211600730358962183155200285275795590089637659153106864245646199481643916152877534359148607497634119117166711325067799860026715799147136101139273764219899290818907814426042789117075129712216824748443150908352125046245264694121288005702292843442176104742599334849795903332821875615608005649686801429738634789576713830634854807798556318050184546728679864595629669398255765506777058700911976044733430630164314466418780032934778093613722102813336654124262422578750589947656969542487865112902420317801443934025702463949475247828949363123255317578137397085745444806531069089620381620668831708125282587762804184165947271965826081570583290849479813058795618192904605381372480028315575061549285777040127835309989580157452911253093792212873934238210157947562251921202053318232286051906307701170047536569013842695560950363376976576767756491690911589301293249766737762833462230141950428215214238547918918650229924287885369056640624076502838601222601619343388951439507479307388071569934468158086984751561365541040425257443645503562939098363561207024943143500648009186674528793870004553382368138536497768129716454612628397763129126125189031686514971727788356199413700434319625465389444823696871637451550213337392065289902696938050998859341799243264121544256577139736536426933895997511952246791941179943142844659557430973437359993157439425486436831959682357195262202551457988961604968696004803414896914628207241226298769624811996516771871357324842720323849037556948301462918578187147045572455585170663136044225502822546605371304054349056911021428903609868173665588342502599227192962369616503803215197566365290775681781611806041700706074397306561192708816570701048747114406151984158431941690961595717977519663478439620513251977379944744161181920835224765445697784766672404181626944825526414674890416830454502189307604371736419646751281192783020690151833967587196463602987051529164754194114029856173620942540267151464325539402888157921581938542016336594492300874758560112408184732325028247906208623711265611774693665577436575851893036233566723094077212585244499426891301986243657791788542776129116652220493005363354778035865001490370331679429075068729003864672074829288289007058203545682355418693804639791861202044578468165710547134126841245697713404470297456964497547605072179501477335654568712992241025768365413476310022318373975651115062965827036012758890677102720869498756041217777181890434001429271910938088467434677785641908615123158276391653203894508340547377127377132402078299195818196248973715075987619092834641363051794354632603690629389664590024921121504855823946674571598501179278231122085073031542463237073796619229569665439832223724825033006396382667278384561911952370024055972635267199729010903332897843639185562557787459631313810034357350360359042616397258097500429690568748828823152482357374561783661440)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [33798380764743577290887,34831632655242213116040,251482546324095706861848713,422945295395678317393581801446695540842862730578644347940848846987,3464767859881396785068784303440402888863464415415667667766463371200652,251479742346921315980724365,3464767858876471957275090410589943560428211247060382513368723119982734,85080734143377150074437397927974029457,3464767859680529457689719708051774727056099077928594718792902709135506,2545509407122580708035885844627,2545509406532086668922415794325,2545509407122382538657165265046,2545509406827648975638646802583,20852813030505413053182519050553501,20852813048640481029044084531579038,20852813048641071324854443237230751,2268180606174235228270086080673,51629064364377793236068217962636713927540876144849289076852925,51629064364377793236068217962636713927545893389008163339552959,4233134572037923430644911239503631935721526087987470455420126851877059,34677838414134668743843112874013752817430741999997865084493320570610698438,11463955216721462911511761334291401885148039439,769333010381129283250394731203268675916510388590790930,51629064403302333547444843548047592905417324176462076496365844,11463955214063006959556010845615956561359325461,232516635383464065686990525425098925961191613102588252495302400768633765939478,232516635383439382114196346964826552208175673232922534385114028155061123991833,769333010381129283250394731203268675916481801288468794,3464767864099903447267183046836973997334679478124515567469091005712699,28383378339413993584844448503189635318103100773327651014870207010144831812,232516635383472295017705060822592333804441208451237385721874760668809853716809,28383378341060904482700536944529963175454633395008753263084661994627058001,6752848385897858118514406178404553726021625801653326870461253689474321916825972928007721069437449090163329405,824322312731672133110210073294267609643617076912237164379023420398001611430455384101253370839219400132999,28383378341062913130735932028743290687179030709820234416997255936199674259,3464767863899036191735905388736567770441140379595752794306141272459669,8578349731100398923919948058652303069712907332367070032242765789730473008899628552332919405070847]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5395926026925613462093257458153450576211054050164049878512480777064914442633731019660733928692926294151789119303857006353006400292972146352996537384119326905390110264141241662887874157941616593825554517784284794348503445412506063144457266834462948756150172378195188476534797076323790490416375118314077222316654259326058979688343559094549690360973155888781303590916881509312761292805975931554256763826107500583739896911805900697329726102293472734713148949287376834073375929513323033915452455773797894978115424074905194429523110240876548049503597739370261238477894765899128511700899266228506912715706707327284160696862606243238717552193751429034010992158070294084114892714955891357206347410746786320132318028277954517838468121392580185062095257577543466901578998049956161207279476876002124786656308950587091146295699887787728533583478409821582587828777317187616667716167315232808616376459352496244309056562796880500929276481953602512436665427345524347046027406636466379045135747435163724748911720792205769939860759898696323856218147079438456972757031699504962222789452772560483494967029745171650357806583918300977198979864473860246319526437779730512616219484103117565600953485067648181521210224676282089510211547168726586081895371296543712916261033521479325425884871932582479946675072440917251305037620389228764526561488182404004354843342040816654365980332693179105206164326050539998530363919626393044490809533964199624094301388009748278775092624641702842139178548048545308322120178173987961963790422259574438184465937131588651706603435266443063783822786733930009201566218693453978674857050100511840092344661433036703204642424047178538146892336400368234494530388923067408738782303613921020203232150154709324866569957556712947365222576618672271129297879795618486612949484262798847926767278367169003231505083129551903630300311314266028759103321954367681610986040367772102728652450020556826769346798841117968343768881089161171633173026896126763257217208936676553195461751034029759097212796619315961952474468218721317473119901567732636110474573968651104850056069590643683336886113786198001585130812417767337063371744930201971373015935449069857152475829252233346162741518777380713372710608719447278351662620980404126540175737561453466669787311095494020731784450129365259536067086270245353607628507851132917175894121202995067805643970351313505490818893041314180006496119410478772800758490970864833072231922004222377274600984803357069204719066388775377527991427952803270824801249037009615218835086983592612788435901552410961577081089652771007695312157351942021340062449813564728023408679661309219601693148927487686257342903934716396428866670676737918297520973367132551681056974822335969051694338989002322111538165034559539070327060662860625589988798212610754378337215730692879408251150486818846489182476122844225995380194243500105715800017158877097882356556205012485137248923526718752387057621711232489818777011253301806416535411118595142316490209673506307927677714085459714425086239644651249748608172813702963000)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93912720993790195709276700586336508290584009821064]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 393 s29 18944 (Replay.Compact.unpack 393 18944 16445011287311847647504553610471483739120160364138951864324363445087866174509584161427484806682910811415402089300990554750721221676041176027097336780732855693680498503735519645180999932816448381592427159546856648332476483641986992720326984738264215484136419876448139302812055235601551983173870036510273662858790174438125633137903668668222726851293319703012274954180549628474816474195790402466531779422530846839344791073857215618995065862694599569582993465924604361784296944587807314261343049225246614903984839778555265276487515009760495637849920063730314013864787360515207169401159979911224267293848566874913668829366545061861002442483721329603935258792796212701404230586674318906617503735933810722067871685911054990950331398095599205838669082733558215484892007473906928119885128664292174307004322876586089171637708381441385714666425221549927785321074631558326466647622778626731454110112494894200644193785771771243569462362798216209696777079881316543431774028259503070048850113154293177579596301328773567056456475573000738226077391245731576892211708811060200731833943204774313660842703536932781589086047269925524782648802088979752934390638316043287608636717895030490577566778156476172594659504719557810868060327567485599449211853512930762981750387357956358588785324137927276210232644712309313187334906198693837131990080982102825249326622198190185568252589722422220091457786231453232956272476453912144720620922371726807673442949160541518698381856369311497015417321830111315791290752896632581990280259334804538771374770013352320001491383665530115523479207912443790703376849805451481117809718344652316431437967102534923668817560303390899708853362356773607136154428768121198933721348395168892055810097442857147457412046934415245211371002738389243990635971348373209133545625344998317160763504495971236232651951482628209605025107454391351320759247285544712184279572424686576617873832927094667929831979255841516056890346368104410731548757236767897888018356963781308616799340085853368926679533915950892459808787694110558097499315283642807061455858899777532877132477679818687259996226201824908399943060)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184078924599734555158449126539770596756443053523416405155822812446851072 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19336
  rw [show get s30 19336 = 238821184078924599734555158449126539770596756443053523416405155822812446851072 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (238821184078924599734555158449126539770596756443053523416405155822812446851072 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=125 ∨ i=126 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184078924599734555158449126539770596756443053523416405155822812446851072 : Nat) < 2^k := lt_of_lt_of_le (show (238821184078924599734555158449126539770596756443053523416405155822812446851072 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184078924599734555158449126539770596756443053523416405155822812446851072 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=125 ∨ i.val=126 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
