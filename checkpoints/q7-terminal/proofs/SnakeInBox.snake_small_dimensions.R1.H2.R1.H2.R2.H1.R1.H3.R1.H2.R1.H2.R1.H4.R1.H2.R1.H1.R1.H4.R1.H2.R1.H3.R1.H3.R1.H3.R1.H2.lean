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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 20341569134595) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 22541666230281))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316510998665) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131)))) (.fork (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))))) (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 7822230218758660702340))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 119307280507029)) (.fork (leaf 119307817394327) (leaf 119307280507017))) (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 87421711769747) (leaf 102815008792731))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52228882882575) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022470673))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 106113677910173)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 98417767637123))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251)))) (.fork (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (.fork (leaf 56627600613411) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 31339370061861)) (.fork (leaf 31338833158153) (leaf 57728185999397))))) (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747488291)))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130304812884139))) (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304812916909))))) (.fork (.fork (.fork (.fork (leaf 130304007577741) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 131403519221931) (leaf 131403384971431)) (.fork (leaf 105015105904783) (leaf 131403384971407))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189333009) (leaf 62125695688745)))) (.fork (.fork (.fork (leaf 62125695688721) (leaf 62125695639569)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751783057)) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 33539064422427))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (leaf 105015911211163)))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723570860061)) (.fork (leaf 95507501207548606221221916) (leaf 106115557187765))) (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 106115557073053))) (.fork (.fork (leaf 103915996946589) (leaf 1564735)) (.fork (leaf 34638576082975) (leaf 106115691405495))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (.fork (leaf 141300197744829) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817)))) (.fork (.fork (.fork (leaf 141300197744801) (leaf 141300197728441)) (.fork (leaf 141300197728433) (leaf 141300197695665))) (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 1613893))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 70)) (.fork (leaf 198) (leaf 5302198343))))) (.fork (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (.fork (leaf 14698537163) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132727140427) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (.fork (leaf 8855446076609906933904) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076821) (leaf 51132995510293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307530437) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976533143) (leaf 1777753))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 121510733455517)) (.fork (leaf 121510330736797) (leaf 9298167940976811344076)))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690034719)) (.fork (leaf 53332690001951) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690018385) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 1876069) (leaf 59930162520133))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132933) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143297191))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 59930564976683) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 68727060930637))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856897071) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 2056315) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 67627683373115) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 68727732019261) (leaf 68726792364093))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304358985967)) (.fork (leaf 141304358887647) (leaf 141304358887615))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141303956250817) (leaf 9482770506747171700960)))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3195149) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277077) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3522847)))) (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3326251)) (.fork (leaf 3457327) (leaf 3375413))))) (.fork (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3326269)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3211591) (leaf 3490121))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3424599) (leaf 3178845))) (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (.fork (leaf 3359079) (leaf 3211631)) (.fork (leaf 3285391) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1695879) (leaf 14227767303)))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 17046683655))))) (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 1695755)) (.fork (leaf 1695883) (leaf 14227767307))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 94567664025616))) (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 116557896908816))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 98966650126366) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886)))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 136350985551916))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 13893009460))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 139650057355316) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896))) (.fork (.fork (leaf 139653010145376) (leaf 136354743648356)) (.fork (leaf 139653278580836) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 3] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [53, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.upC 61 0 [60, 53, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,81367350284304,81369497767953,151738241945618,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,332092513292320,340888606314529,464033908625442,340889143185443,464034445496356,464035519238181,94567933251622,367281180872743,376077273894952,376077810765865,499223113076778,393671070552107,21208797228,23356280877,27651248174,19596021807,27651706928,23354118193,27649085490,55572729908,62015180853,53959954486,57720410167,62015639608,57718050873,62013018170,477242008440892,512426380529725,442056560644158,477244156055615,459649820430400,512430675628097,477242006474818,512426378563651,398961164933269543421546565,58794086470,63089053767,55033827400,58794152009,63089512522,63086891083,34536232497912903700557,204530908565582,178141553659983,239718501879888,239714204815441,459650896138322,486040249208915,521224621297748,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,21745864796,25503961182,29798928480,59867893860,64162861158,490440443531369,477245765029994,490439904563307,204533591281772,490441517404269,486042931925102,490440978436207,481642737930352,525629111111793,543221297156210,512434432610419,525628572143732,239722258862197,525630184984694,521231599505527,525629646016632,31947657337,33021399162,31410196603,31409672316,33021464702,31947067519,31946543232,31945494657,33020809346,33020285059,33019236484,26577834117,26576785542,22281818247,66311590024,67385331849,65774129290,65773605003,65772556428,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,60940718229,56645750934,302267762492004626020765847,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312835670175,257312834621600,257308539654305,547622564827298,547622564303011,547622563254436,538822176313509,538822175264934,538817880297639,266113761120424,266113760596137,547623101763754,547623101239467,547623100190892,560817241297069,560817240772782,560817239724207,543220758712496,543216463745201,274910928015538,274910927491251,274910926442676,270504289996981,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,3723878398533908715133967536316,33946116849130403926207,295012731564574974149791937,2525699939344351588941450088643,2476109802223759500190707257540,2476109802223759511185823535302,27451673835331179581641,295005647204103767823323340,3367337155829698736959615799501,30506011840789485172599468301488334,311907879299243541086212304,23909610725211147210961,2416152787,4026765525,6174249174,10469216471,36780085465,38390698203,40538181853,44833149151,3490025697,7248122083,11543089381,37853958375,38390829289,41612054763,45907022061,129756600832238,116561923903727,116561923379440,129756063437041,129756062912754,402469848453363,411265941475572,398071264547061,398071264022774,411266478346487,402469311058168,402469310533881,411265404080378,411265403556091,391704363136410020340699388,391706724319651455163306237,31289353326164871090430,33945864629959086248192,191337842970881,200133935993090,186939257491715,472847183614212,481643276636421,468448598135046,472846644646151,481642737668360,226526510551305,235322603573514,222127925072139,508035851194636,516831944216845,503637265715470,2525699939344351588937154498831,2525699939344351588937154597136,2337514919485463383937099796755,2476167837747515523381427867926,110874169623,37635807919851809476891,93181881081063554290827707446968378520659747344670,257527913381994995692802336,2079954478262363281442927644961,276870726549865660946780451,116241502500,111947714853,111947911462,3733767402735228284338795843879,473913975381508598435877160,494455678061052546466844970,2416735834053376898483818205483,22068380863841420033864592079065388,2060145022143449308805405741357,2476177510334592010144664064302,113021456687,2337464144601039569515252420912,301056917940763964056211762,291385511383846930658562358,85080409585223917500413821525277937975,278084965896596592349352249,102286266683,2188925845225471603443526668604,113023684925,102284235070,2436495720376259463441191375167,297423793991242605182685504,28042366043830084112706,229723062631056051436032323,478750269027835068952154439,484784271504135513069195593,102285480267,3819501137640591693,233350577761484685413060942,101211738448,28485177916386451001682,28485177916386449789267,28485177916388061876566,308304126367774272855937367,113022505304,27747218134252147839322,307095643360032216690594139,28485177916384302305628,8600633083084024076584563507335521,28485177916393698759010,308303240906006947791933795,24501764877506079494713451443851620,470287788290532664729211238,470277161668759962972721512,67797605706495997883648211980384342380,24015571433298488652639064568369518,233350725533615477018628464,3763492480381354750471275680113,4169522301286625155102571368821,111948763510,28883300220580992939598538756723064,301056475002715806500065658,25475914766627096899847914416869755,3050424501049752422387882791292,102286004606,111950074239,4129922732009881355041239863680,102284038529,3773381483992414502928971338114,3525797111177821447951515521412,5397352080218443683328783474561547331010957701,37634727005355653271942,301050276302176920407773575,114095001992,99062419850,284125610047548079492993420,295012731672674566863458701,10385831768338971542009828030419343,1881880445346907620353327534480,308304126367774272855413137,2079960525695456527984223687058,2109671086638305654581802668435,2525695103050705262467712061845,302259054529800367040696726,297430878405763610013012375,3050428136091370625695795515800,2466237713242430244858865783193,2436495720376259463441191571866,2466273982050450724810612576667,36749283289814641971614,308303240906033336071000479,37634654943360616010145,114094805410,4209071094055505535069445362084,3763492480381408740881655828901,302266581756288516842918310,3733781915305984538622387294631,36602664210315653419434,101212262827,28558900509164714133691707377095084,2357267558304590876233798455725,308312391481982579375968686,301058836456188620449812912,4594126867935236532,24989077542822864908519858592584117,70456386216624323759461067773664432569,30551105098100741345724,372358007887384040822149566,2198811232685478125122112393663,115170382272,3367340786149004507199608328641,30830530399284500837729454481379778,30506011840789780536677421177147844,30551285380632888611269,2436528362258832773967503987143,479948568225676996370371017,250273620792726850219020747,114741616916614465504853168477511819004349599355356,70457359891139638563532955323616924127,115168023008,116242682338,3773381483992360453135567294947,1911609144309554032844085170661,1938453072505124126963317885607733932200422,28558900509164714169720504127623655,308312981777792938081489384,1911609144309572047243131654633,302259497341767518455140842,3733752895034952956850416652779,22717170333583424789525594194350573,137590757465848976712127070480303133175,2416735828444972180940004954616,19797899912666431536179420566295033,114097164794,37635771961429442105852,4594210436187886078,2047375332365407694500056957029573159162367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1289659535989883022292250582616079116317961419340390341017005362715874035937009893854126630423552801786638675646505692197943479982341328901601485875687742321791900317468028311584632311746484610409088640579681243041025549914744292444987824204801449544615667627647377850395102261287309425999774212887909875936663669626621165733184592840277218823505023341080758738526187659685938380198730522806407254825455233793969322988435446651507129183831878309723766779160096248067619362969398342430587283742425657848390046869889785847066810132123046290091936738910205310408105111530779426439231952524490690544228634038400766991901676664158133765808962118568928853801495720311529618949458167881215212596371483324068439939786033530117288478811586580075184365886828307482096518341922884147913096289248918222167266052215158594823610488421279836843226029792885181261002323490836109572102591725540623853504227039607708660867648775390176741673800931043370577274228012126700987483555097917737544835186852170838898489532086650117102780879200141265806390014122613841401048069118157825540791147211921942940678898652520142090621820059922459315867552206003132770991088048847376299673781473414054764297121016451265397983086980689454069258940634305714770892485793527843776825272368361722190514397473501330240643663048997268749017435493261612851509591097622980548366475279220618275055424200934646871329438976412490076271026366091264467151076900126492953795373062630760242300827634133308590632461879794311436246360804924542837480160044376462447947927665921148417981511840160554879608914641703087720061076392092269567053128067464075350238206097273371673616203395580599990785748368902607230149310434815778874042164171562379378744519645115673410746654716957003241292393564894232445728179770108081451546702389700768716404814156943050361868623427684052303777337701085707039943118644429081161247361314914189847366440384596999503387836680245085896613861282241476649481694235174451024513898284840486192426950877777648261006514733317766023181825666746627825893289089301139958378785674895807690182975010090580531398901772971672149453649491589088543169174369825415355959004216249841600140978893472997011967214885757530969483604764283594004184696651524775651631733290954358579930439967886506418430961499963094695032884254959149081342382157231557011600286585676230880654658419218674628771701388576254101755169689725130488193214977766710748869464921839589521315330007568061401355842605836369119118207271481509297579209166045534282968157509446427896831439427357136041661118176495538282290993307612766633361210530650220866699519715787880486234895786258191849233589108484966328687978014949137740244007377745708399112647214200588722150382215538971723997070900224862192326446981733056428974736577586554485460187085498066492182782978693164113093513088263094339284251452621992696568585600684974821385827354479500132790803823895052445169482169996759289165343930593393129405644800814522410477794129759891059906982973369652614805417603548970229779801360737521024472069833451425666376525459835477918356694105629100112953150434699260174692638839681146957510873432073410712056087772158372468831826571467866816227616508260534557023207986192863348713947996557709709276783853179868609081860100460792501457346467528894861131540866904442070460798030911090047651557483051542584982611772823153690604687667623696643418709376123745037758749146862635712244536360765728320847988690472945227388631717182589508553065528922339428070016940579902885808312566414420562543971506795875383089918583697857399742237732965819655234427502424146951850777738297076471083763308117294354419355536679899268141035700548906615191429704408457390856550421105690062404098924287836611767865394260451098279153028008013777410006674307947234067202989939722599579805888463836303935872683583873333106842256165822543470078021811487708646831150481049446483585251086490592620247470714989004251923866223994491229051494103778545114439241747886320225607320048544988516118234220699588976243838354324103220367581047732595011728057160765018858569422071448086210805277032202326858666018258743704977805468386084135995350712675106833079390321732715887146490933517908605855235547035179009955753892862161886733257907904543122474806087905989734143634627612118771975183247433384113162187127287689338468210048487720029205001203089410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [253228318989209752806616308309103350277,4129916686052365480618986967560,2416716485631858346873209000457,195868859424670205243167242,3723878398533908723922275439117,3723878398533908688737902825999,116242878992,257528946796050270118875665,1911606725867618993227567108626,1911609144309554043844301951510,2466271564641623431916009689623,28558900509164714133691705498047001,2416716485631858351272060949019,2436495720376259463445486866972,115169989152,3773381488715303467134850044450,696981374102783336583550534367036677165607,5709671416650001142840271284790201343992959529,28558900509164714133691707108659837,30506011840789780536692826153063161,1911609144309572047242594390779,85080734083956028483959120700346536701,3367345621852282965716307153662,93911472059502938805883404982011798664428861559688,28883270503974387380156560709915531,2337507665930509660763399033740,295012141268764605510226829,301049685988345562901713806,162184964378319173067663356096038966159,113021064080,3763492480381408776077034001297,27747218134218052375444,114094019477,113020539798,110873252759,295005647186089369313842072,24015403004543193405159708329284505,302259497341767517918794650,253900692985116129179112348,2476107384224474260752938898333,302259202175810550217937823,24015403004543193405155310282773408,2436488466673677744486849549217,372366714822651027402134434,116241765283,30506011840787714231125196656087972,5397335743342004957008384139956039195459457957,28383297448057268208642854738441554146606804661851741670603694998331626408,34831632655246777521066,3050424501049698372594478257068,111949288365,2466271563903663596975080739758,287123632921345234632269049637967238065,70456386216624325530816945786311742389,9317956058027188911068416241286539404453251273538647954361,32470161148251430589371,454574999821002989960434621,379620269776376397172642750,36602447773617727247296,275660471844029208750068673,9048440394572617665615235803057972311657391656886607156177,2179007819572186580172700783570,28383203066849560936345171259138045013803233260292044646198519978548925413,116241961958,29938104371886057809117016161915885,3763492480381354750475570648046,277154422952952319776017004200585204723,250569863037254002317940862994978313204,114096772085,1137445807864641639355219710939088339268073976866411514,299844891194440769243878395,302259497323739922316563453,301058540605664723817075711]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 51111273357956474467053817968632882759208685139980451965737265693264533982820398430364001165244750344670642426753881444712989923138138763244307375713649283859569143547125848338674068732347450621067885577891255413561654345642381058105578160907090657352249663396634568850296361649017624717260256497229161707580056150992455971555113812938774326704739482042807781938746965097123732475656884192803693728929935730554491623819502357746049755757766701642919563006677943732635924558585827421025233044779327635830669670687073112306698368190551875669924960393215411816083258425195080622661678720089962577048819891265386565102880095254221213823222509614714969915791186595262035269119385675279400867864054999975115043035682188490581992348730152028381813763206990254110541028262655959432766960789775845147767921293886120378417086195816816171077957445370124919791766723573197158821497785865062363152023329404333911931627170170616352258998747366263207853449144436377238590588615623401942635149184900070590532571499937288456346649305681514731270112203599988801838283501198336651664963358876064319515208246768626844825652653047961716867107543874242978309262181223425312575006216557367257177182852854652310854784085534536760933924721501188436981551196230657108356517681555222688635064866211859053713731542459006193623210489178647234963838970998213608815412973288402367574483693896719626474896383849013908285754582109668461064451644150098992395016158784641070765379162169603686282739521418423999703433008498956260388063433463470283210281202312573225894153976269878686988301054337281619788990005576650026961324822428707465738389733770792086055094940266876923446767183375533244039536523223968445860094375752764553609765774018725808173157623654695749350976739401253092586136342772542130560590493780947391138843838701366161858019338425730088453049952422088424123791470310687186544017738431035003287366450575078719192838950166034207086950113727544597970771762973106345094794858790006840951603587040011558044037056233650023706773965993217522257660680975517396486314518696892931418255624147745475235114861715882020283728634524181720336260026699323300852742132098140072855488535053334887837176575242898344911944663778049389726366248627537796533851669576619000750681276706673208451922924606815628099871795102177961325864225220370124693482877059752148457042965402735723392031787124913573290103869059887696671806080587792682399840308432343276572850273802396096292666272907331378175728230540125899387013040856174146249047722027668862627720666565116374822542435308428572913049000386821551948220477933228025182060193816739072287213306357849120249384283494712277667151638804084813743143641320675674273586866157548555907423002143771596361192198515771961364269273339847016493624178625963611537638691131759227100744729478787483273190701770324719075246083584446917043196471064451925429269489199440216122847544596978948256298231541313723133089286805438891890580785079032071047705057426948111794279135476281355946808862298232831032184463232989747424331077526908218869523417772)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696981374021574484519590694426090201551901,6302376026524269530524644879828935628999703047986667099183,2436495720376259463439580763184,2436495720228595412469614744625,23909826915584906826803,33649779844097590301749,36601258895891119215671,163513542920994511764422228051204248632,23909718829193849738298,2476109802223759500190170059835,166172485690399667443894345174160053310,34684040540910610682944,33059484033738884518978,212794558696984766614901832,2476113429001218344082526770249,128623608018520217049522870617087259285180235355216,16772098722737419833344466591986353492928369745,23909772878986988360786,32321614270791040504916,256314707179050564649096282,32026394321216353145948,37486702611429177889886,459410703171527897864082528,295012731564574974148908130,30506011840789780536690616122512483,33060384698677232178277,276872497779647279658538088,15659872394787220599591808007345260,2416724951802412891149093475437,422944692818431650386826057928166403309003309207901249739823551598,256320758431814621812233327,422945697399953502337621731372335686157997451541374189538095961201,51628770125240159125727536477591135893772320857015753253360754,422942885233841153212249627699071982343819626016099583392971265139,127827554252944273343716379314051950966665059084351370276414726813451158947842711056847988,51629137993018020695028384425887286134277612577455541822198901,51628524925955447460556862770714546438254579016384482045629558,51628770125240159304171616338288298589203922507161510213882999,51628377803391831108030967654694455050328440044525850883036280,422943085953962145693444000695724327994873265095021301653019333753,422944692892006404683719542657816669157475787298015084445854635130,51629113404246429143503635577283831334191467641512513351488635,422940876193436009812821902210657492211945983998739252772345255036,422944692818431650387718142191256438018842403056153748710907745406,30830530399284500837729461193282687,3763492480381408751883483223168,32174472690159508329601,34535655966782998516866,33945143970446965806211,34535439789602838221956,34535655966783267247237,27451890065298370401414,29517817271173190390919,31583672463447323907208,29517817253581004346505,28485177916388061615242,31436639013189729227915,308303831273912288226481294,302259202175839138057458831,442485446296811935570007184,324003336069812544786797713,423142632894712303955416210,308303831273901293110203539,308303831273901288814711956,257528946796054668970464405,301051014243997462827766934,297422908529495076428682391,297423793973223807016080537,1267801729533547841065361478810,3723878398533908715125376586907,3723878398533908730530352501916,30911660032861337989466484223644829,35049271596843900279592537636476062,696981374102595161235098419262847787504799,4090253029095270880087980479650,4090296559280619463344416560292,4248735956100614165207198209190,113023030439,4169524719433412293938318611625,105503954090,105504216235,475112864947218479671547053,475123491568991181428036783,106579530928,484794898125908214825686194,109800494259,51628623005671524557487090196087472900548235291802062445384884,51628623005671524557487090196087472890876828734885029047735477,51628623005671524557487090196087472873951867260280220601849014,51628623005671524557487090196087532324087972629284515952759991,51628623005671524557487090196087472865489238732700711177786552,51628623005671524557487090196087472883623273817197253999498425,51628623005671524557487090196087472886041125456426512348910778,51628623005671524557487090196330970756933364089582878933161147,51628623005671524557487090196087472876369718899509478951261372,51629113434178348051395414889117497475274983017631842900939967,422941679662461129174934259229872292620553860101266974094101091521,422941679662461129174934242894324838421830240049930093584666891458,51628623005671524557487090196087472865489238732815061193364675,422944492049255832994324582300081283445500769228320972472807888068,51628623005671524557487090196412100395347970771278667938305221,422941679662461129174934242886348577971580582567593368954971362502,30255578934535570724039,34682797512225863111880,6302292201365280833361560243440555182302280877123560576203,6302292201365280800687806797793153931761438283993896490190,6302292201365280833361560162182171003609919632745046512849,422939670229683245767867630982930836202018212332354003951661913303,295012731618624756815860956,422939670695591825033009064810164709879377107240330128382689055966,2060145022143449308805405611231,2416735833167861145145346495712,2416739461273719756116578145509,37487134913011061200102,422941679662419220980591579635512611691054712493141413590455325927,20447046011897116604632826269275369,308312981777792936201655530,252573927969500865507000674673435219180,232514647329971055917141924700102744817157550866115486302575086113048857416941,256319725251937743998358767,252568979091303194586183087567119455474,696981374102832883205835612903788915725558,2179007819572222628763344966903,2416739461273719753907621893370,229723062631075843718976763,28383162636802588093784073163565529052296119765193595135369563474498983165,2476164203885642158507327034622,2525624985795799388758018594049,51628377713584380497694923378598556774923803219508360562119941,2476109802223759500195002422534,308312391481982578569745671,2773168248785530329362929947912,28383135660399669823087096142349106655072609381559926755715283882305950986,2436525944407211570107343934731,3733781919438559667073521161484,264782796933714012697236750,308303831273901288814613775,2456291877425353621063954339090,2179001772729533281170834887955,411048357058066173695497493,101209117978,85080734133502651064185549435918652723,27585226001110549700297291700278583,277153449070441320806481346283101099322,85080409565402373451361176314947867974,2179022327420179975438831588680,696978715322273223973710376501422668944714,102285612363,24015403004543045831202720606360908,51629113434178348185248886741137851463228018596992186559272271,3723878398533656513547049145680,31583672470044662273366,29856974723800044570495395517994327,4159633292952730481638818846040,299846662153940440689710425,51628377803392927234258965831883107813952977256790592832443738,392916535835196397548016987,3464721778521565167289303752534304469216131119006126721576885026067806,422939670229695221678194640183048510599957214985394207398737253729,51628377713584380854566740239350460907274365553673240745121124,36601637270827585770854,549962108708018707482251286044621739857255,277153449228916991009307096971806905707,36306615475246240863597,275660470546840765208892782,51628623005672620683715088373276125664172772504066804394792303,51628696595391232663370516265974733828882020928407200840586608,3060328028448395935792596391282,2337458098201018016701543388531,307100218566825491315856757,28383162620346939918772489084676620738239774301334136839014277994064942459,19148892559436573398894741836928381,357857391305911442713318783,2832520458062155433599218324865,22392978635996709780170508754621827,4040787420632753455921579234693,1125473186273193690495435806302118689965776031868654985,9612937585880030404177053209725538007038655396531092526480,3464738239794930577131467887949087622935135541974283326045314153223569,51628623005666408811107370560975640797355442340655863801615762,28383000854079293815918027380864029335331366794907540501487566285520016787,658856453806637001160085835856969646347668,51628377803391830171345214167679658269885149859864768322770327,45677323562231731524274072920384882694458347558296,22068380863841420033864592078935449,295012731672674566862411164,29856974723800044570495395249558941,32911838036754411623838,2337507670653596706381431477664,232515751690299296517953490306692295178805816203547062982015495833386422146465,265995560126495510560413090,299849025210844260129281443,1350402617231220314772453588674158735267236,20365995605281247586097345128961447,276876482852898336196400552,37487080986365644445098,3464759633764803591346394207204591023946395666397268148909539595687340,85080734133499023252970383310096471474,28383000850790494314634279266987760654422394620651785818811448967663228339,3464721778521663255983385229193203281068497419871921741666657196348854,27452052210267646137784,232514868293736730234502687084792737376269160937675363935520738618270664660415,51628623005666408811085582519552565603093279451965177487201728,696978714185903634628921937929201616295361,6302361055265801686319676532306338145717201835231863412163,34831632655242214118853,29518339723916216669639,24989077512599129068293971209983436,286547741313379242513241550,85080409585228759254296400410623382995,295010370201167567220512212,19797899952564673418709661704132054,516713542176878468666013457419403722997683510306693115406431950307,276876482834883922386097638,696981374102832883206426034821534257518055,696981374102832883207163850541287111136745,3109856503562993133419739551210,308303683537808117436683755,10225193418219527299371861103900852836386578946086748231167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 319232976416502795674196223610401281463995251809682578855167814809163634228492893878820948815348853892624187686446590328815419516692442550108401858930628735999462184156237681105665536825103795700819309275765302336886085590955185106485649987601113907441818377126366011026954187325597094481834159605301998729972309634638293533213823468862888467043611312368477248555851813671476955218266243032796973552058131057413490188092303565758044660035397535296049669058944121583637693111613398507658660023281863097042633355510506325880496665010777012189283613149914906122612180414838377903398869402087008925538308022684436878864133370472229191517927381432000713453772699785976749560536292469740623197148075547075405636742946532740056176754992999369464082141081707725420750096304156109220559653227205025751715207914335470815784707144516625186692989725495761235929016592862888902968541566368225932365986744157617584975707697530767144297319653494495936738055507894129885614654359297114941344024706798816684696625809526728126009367037406492677353227432359024404704763781919452276172739541604085618336306070291955001243311248052915085986247106440171144078135922959281833183122619198031002638342555580070756674488819477154012846562647915861107219397412559941196385098834845882725280169979801360225205663292433463108701271111388123735183673844092462104822276672634157369633283639054705451623925528188549488389914496886052564486179989326452703074141584545722552155230439358356201962020060171442305775630789496413438839864445468445406198641001840121093076833377901593202650320269110972044668476376199394558225087005009878277282053026219545888176881170072290202438394695909901970296396593950744168068807058179335912945606809389076409836861159962363626780589205917260445169710979121439236768563795889281929078168775144298716730863587267885883906406510503265740396739519680477441022993413698173400645351709184900013722029456385870211960378040855464194987373874081888164966533016550265407059395182173063168521644478771596411515372750509727172094630607467741549343295746938859794528399731601923762842163257849844085084269369233801429589970829997970322187994703553040489249583357948234736613543495489974339187894956195593130830105190827956953183338112972716211740819806576980817389066737944990951987937132630139690803703615899763162597767546637113292196128576498423301003248453330315553630730682185638614008646248314535253841115219787501716180573168866085766317134326756791813144988970962263092271357285412642102942067199567407423727641880657770073124363655808290997913564762603435209094718634240067064208833504585029474185449464386753605943977573013803460261392969709353420414052155841388297766930503234384087011397890468744815128087519322492966981855993497803572877485811081986003815018913185153829387611397652252264961650306592495827881268794937931169376413053781906469135728395479271073891211601170892361735753317295702252120304760802122700178720873272771793569938679455927492032486468680051176319017790587595114610771060420195915581405684838421904996013785479675103075247435938476862197030075579509626690921565670945309679075469091656341316003192242908811957894023104158858947592097017703190206397650395545961537352304358206402017863878981193273860440839065089339646588501256051800222600866656813683880495058421747094613628279149518822136803742465265150737881089286665530451097410742709588266038035196845556280922666684415650161062270783109272704050410182778312793050520038980760629762376627068846621331748721610599242220790283386779634361323927455782692392151418189348286298359336973578992076643552085708790797162749918957578321784715092299638252025694267735239770101788643971361589854611688581261778965039159414169388560517186192)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [308303683537812519241291264,28042438110221288936962,227305653569584767202825732,2476166622032429292946103637510,3464743177313036972957154909614441996925699245247243192511254349780488,168822178809387606603971444087015478794,1862070986719092325309359887884,295009779833293012843763213,28383418777688489753461973238227193317594648212548659240355175958253442577,75439314450,285334978570979689565918740,14118221077468883868728607644390934,85080734133492979066594167933251491359,3464743178317495868230359919902722953955474167739524453307848445957664,696978714916545798906591495885681783772707,264782796933714014039348773,2357271185524969736273956116006,261155133526676654000477735,251482546378121308857996840,736385646435851453441022134830014390995975022057887279,3060342538067312797528396535344,85080734113695610434880810926969329202,259947093583189105867265588,2476177510334664067738701993525,276876482852898333780481590,2357324384901914691888170341943,123626479682905264308842688850356737593,94766929466,3050424501049752422387882268219,696981373615817302942164531988236096935485,2693894148418124077380078540352,301058541308287839143499330,51629113404246429277308106768467570183405777277402682387371587,28383405259865537590734716831359849590558668209353116761657510693034038854,34093618750726335108680,422939670229683247960120086979285213507545461406778546629700261449,3050424501049698372587767830093,24989077562165678022353925388408398,37634727000958949561936,15603949493766727974255738891366623481906238587464776471745384250553353922031283115601,3423140386208716371,4467966688095802966,10142403264407387126731452154418775,1238086335987229873867779774040,164842770877160502116455030367368549979,3763488853161210035830299432541,2416735832577565334785567102558,1911609144161998110052523808370,94767126131,17525824341162468728607610947966582,261155133526676654541411960,222466703393909317098968698,233349840089919731243095675,422945697399953502337353953643251968961416826309269608707319436924,2416716488878863553430177355390,257528946742000473762338432,27599554059083795338884,308304569143664240955299463,3525804365175551058874964514442,232514868185836052062573479269600083012131526177822225853798902000386124846733,10142413177601617588666006243120785,36602447773617727248019,295010812923025336249751188,37634781048553328580256,6302292201365280817028006550086053809418495023177897645782,36749337333015270102743,36749391391605303514840,422939670229683243575347538820275509767744836027059337407736616666,44214974365898902536844484252674918008472383723228,2387032521352044518912463148765,2416735833167915194939288622814,44214974365894249751705042562472903095274088568545,232516304045701425855496852837449117013225311568415268446121236683527873140451,3050387024349290319090063021796,479958309151519384916858597,302264220284781517201020647,3464738240799365009346336443564395032310868443581266199905451042445032,15603905025986841574072641692263750887093402932875836264038519111291386456665211836139,35049241881443712377145271124760300,30830500685096632955841576960923373,36158356792969037354735,36159653829664943249137,36159095574643086366453,295005647204103770776639222,3464721783543491763864652965581340873317975196762810994075920235796216,696981373615926269470767868599715203159803,24014927624686742370886763183380221,2337449635720280714297320445694,33797732162838648166147,3723878398533872664338930374405,67797524626382444011397843746247808775,459410703171492704633394953,2327604145616478826740408555275,264782501767774641478080269,2268154009510857614275298367247,422945697326363781168237049280647242864013038957039769010341975841,24015373314535170207209913720805218,3723878398533818623342425708393,2416692306525116194132773705579,34387757689040325973868,51629113488055144097691490942414293545847250452160468527388605,3723878398533602450560311924670,2525695103493445145635467237311,232516304018746415702067309314801682007697268847712750477196244668421669951424,1260165177169609706096111527340017896493736958324053954,3644650234838800546445638768580,1388518230496991906639430156033233550907334,2436499348039234091454317664199,422942885233841151018614471047254144290919505077037607117881907145,2047364698541441415172483304642159219185611,233348511491954676949620685,3723878398533818590357076350927,3723878398533872664346716018641,37634835091749663348693,2060165573882382757501375616982,45677323562220431382320058271890768614548440291310,3090603056093391974888020369862323863619076770524553539062198334492292237231003647]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 311767485883105470170735567715011568615084946670126631987841616615989494646506888084647574144234241979671580140038647042431278854075283464333824974774913645901499544974589161867518739554031567141647466840240993356915721930298570783864905129474802058549287067769681687773969912740226383524959334028994857576493241482393736769270476636014401157494482388552826241805213417366560099321192251544672695267179585850976462188996292601473542659429669320612850964611097171245620651181375883757665714236897563157054078369500887447860247250988421149024219469699775815746473950115409550836064845401142374110218603278497061638066554589278007062482024599662667222467176246774346583049456637182460636641331113841490278003414072616814170738285402226626232003720001503592414484964730698554453192693723848182912923031678955234919928238970610113950513718012553799997028672996436331252815237394573195358159301944927210579702705076169544059976788184626878023596136767311954866145435627447693556423822816691919607216473345964776372130361429293448101715925633591206038416863056998434951231314381249425205357800179569316422804083359263712866939119894023687483716625582109465101272989660113254965729170695074090237916144158926677059796818430770342320396646914800309469621000253208448452097353364990404032919899351368733517171232602859058936900775666460266390987662080882916786907757253457676113651298050738049537265508717834192172933461577888672398907205095716252681659369968551490251309534461655228722741657327639142051352182335307279334131397708020722618825290052727721877574782185960855436349369327730460333254413112312012303724292598101889751552299860437025639918018486149490370225907162310538529592429084631994241798613238614952286951514891993004297503253703257978392591930212874604444965781034317791950072446074051365675539287449565986288515025720624557521392853868223749509375544834677648976184405331358456622729043935107137418847874111905494843520290283029460908333605721850925780799026787939392554794270794344206206512578456849269694182909993932741410367388835366639216232814683605323926193903871084783126494708304990983819925491709975477231472274621662741126264339217534432886275253338928061558038175402629200281578839546602525613606369208787562539255200514891620176167605745003167582598043111917021092309491878793032438031087331855628464942235087747551742999418236631086180974951033469728003445306827409629701569403032810244401909075320099269620878730470700971186157020374995810926331883569525683803474997644127791698249789632338147599553812383656685129611538367652211036736609751678333868550082168619523964047174743302890434464302411125727402313139620368768309907874024104171570675314038222805692649301383382181803313820847544319386189151686853414764052869183956477882641520729851418204958670485971652318909113918125827144260382654665878830075094112814849517705505311137622615903863744484031931591048550459637863153431526851874307763074546474627940378668396556358677784476219436190967227486113971381406696512847846268208345957100264195679083735120478272038471588399928994924481443075536766137401553962560627662854586843471366041519000028757501386122392893729007330874238224999774897987305501217959031411026520591475380007710230756460048175181004327814235887211626578064986702)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5575845161403293275908102450942037030537992236,33797822254624552359982,276871759909884328860096559,295005647150023189973276725,51628966284670485773464519254309212953952271099600192562042965,37634727000954654070874,85080734083975374691255843334925359195,422945697399953500875852316312349294156550757727314718617595320412,299840317068524611945896029,308303831273912283930990687,3882326258719940343936451811425,37192960029470452226149,51628770170142969743407979077247647978708966590473376242112624,33945143977044304173169,3297028587833333874,3549205980934084723,51628377713585842490008542333452403441321391472583065713547380,6302292201365280860584149515738385285021768012688008714357,31436639006588096059512,422939670229683243575347538814293578138520641565583726691449346169,27156868263103848159354,37634745028553745963131,301056326888280691521788031,3464757989264803248125348478699324755019584817251004568643508276336768,308303831273890294772242561,276876482798848542256011394,422944291231055125896776636615007713161000815780072360238170544259,233350725605710460357810308,287752830210208947914610821,276872497851709278186281095,459410703171527889005484170,297424236767143568129857675,243019918301084286475344018,454574999820965605759785107,251485055405562098671163540,411053227052551430178740375,3525789856442185959491767670936,3367328694677325181649181907097,3763488853161210071018967537819,4090256657200985375872209492126,10385831803404904617226887637538976,33831970449157917228006705197619361,10385792185696870026159227760056482,33832128924828120053757393903425699,20608176124192823071773857920719012,10385831800987052239343518724790437,15091123008167146522075523541244070,10385792185695836269885367168309416,83086567492511346599498405828904491177,83086648750910034172654521025814075562,85080734143412215417198796830121138347,80427462463825733600299865420486711468,85080734083962073113039159651401111725,28383337896203787335876080668633925416653480416066315768379747252122720430,1904773562742426525465749712831989659109586095983243041749069903375793593882286255,169496854308714830139764693340192053424,1023691663359497750948041213714282748483761,5709606065818255174862397303896967981438638261,1248192555934793988723529972610682611881254232887859382,226095842306254599969642685,1904769038509566904334789725085510097479116597050888508452893382167864049763915969,232516856104530973598608845007796805942751512514970863520183229805131046623437,28485195987986680092878,1911609143571648241102979340495,1743228743095197694121862142161,3773395998924552176819246733522,146890079366030557442249367263327885523,307100807313395377035974868,3464721783744359019398123143888257925050680851721793546703089775712470,29517817299764519409879,430393531643407235837728986,265991427046897935565854940,422939670229683243575347549710641209400306314188085844385646024925,210375526448060995361052895,3733781915305984529824146790624,28383162636802588093784073163565529054290367446677123235265921806717196514,296213834703536110908840164,1065605694123323202886403400936096342299163153603369192,1822466577016127052733388953834,422939670720111753687443160371550818164263621299851452869627910380,308304569071606643158718701,299849025319003227543574766,51628770125244544032091061032349141059059254082704093071317231,28383216540236858863679875779309171845882849783202256818055119249664678130,308308849382854663074552051,2436525943521749829174854392052,28383337879748340028152963172532748552341929866469828917754206956283009269,295005647258153567937763574,302259054493771569484634359,631635859755516942799583328910709858900216,37634727007558166059257,270826097595949486737201403,3464738239794538258273371774271088708655163594706286550119154147694845,422939670229683244671741402984754377884367418300796679178436253950,2337458098201018029895682922752,422939670229695221677793166875790697538673475815062125588279236865,307100807313368986607196418,232516966667292004450972276470911287612251592201837212747480011881460821956867,163512407106055497606972960848680130820,275666374730075200696228101,33832128924828120053757395245603078,270825949499464973626775816,308312981777786339131889929,3050356800613450073411470661899,3050424501049698372592063322381,257529684737870812538509582,422945897874752474294302040044758867032549075805323153284133067039,276871759909884336914471200,301050276284162521898817825,28383418766171966524708990478018645621721049270665377575846258111358998822,85080734143383198392956350007671036199,15603949493767832401947639836092497869174921178825289649818552650773082939925898500395,2525699947904541684425098729773,28383418766168953368756432217331232095840739379985566056507503545830119732,127827007803206874396123648207974961425863918495496127444838793014653385628422968238709048,232516855888783927744944248501185571721319654202129879802154091764816958232916,2525699947904559663630645041525,2109671086638305661178872437111,1023691663359497749737934586297354733590968,30830500685095895032000235791358411,3723878398533368230394339826125,3763488853161210035821708483023,4278471909355921905637561997777,769333010381134727768265466218684089910183116587506130,28383418766168952755749236404915927684972485080249683766139088622845204947,24015492190628864643013307981306325,2525699946428766116524559079895,422942282386845333612933932587344031136740106199683751848814352856,163513705180270131314024237252435712473,2179001772729515266772325407194,1862055270388235384555915581915,302259202175839142352951772,2693850619857224027070871640542,224886916450593578097121760,3464721778521565170284286250487163112136227966901896517456144150862306,307093872184388361979369956,3050406367162404153156858845669,275668145617477685215926758,301050571432061099081243111,17850679645947489401656219202361834,3050406367162458202950262364652,3723878398533872686337485445614,3109815400085126236027799542255,285341177433676756256201200,24015403058946036005546125238114802,1812555803146926324958976580083,19148912316906225125729595191335414,12549970997866238347860359747404591866408191844457301730573648639950152834901541561833259081538039,1904776274189779727449876689357210095998786741265825137468194701076521097225181690,12549970997866238347860359747404591866408191844456204890618345640786752536858071311567260118817279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 72272271052562457549827969292454054531184091830676292185625348893190412013837344577072121404601157362020142959897916972051207332004905704323400435278401294149733273578400904603645217881473904695615080045022937441140479910904027464410299125673129135336862262561468447117474960922096907360875931881636708290740354445576104865552619254943132451993490312578570622322721482424637795410355859949533573730213087320392888698361900197438126834553666571887973051462013394743461141899506423980098156695689629390749577389193035446400951202790711384230066623672543521245341349837494731301434675965898716656518340768184904456449804565842545129435350495554802835636005032195203994068111981308580417364176828175204421675276417482424104849241567337648154534128891425920558471697217843445901627135637299473818195882702050179566866142149673423741965954008449434677074783615161318007184297048449192888250670137668076372046596419351272186736505486569632614481392383247105126074693673652957991963696281999897139823964838040063462556460478369619848853750505502083915150913488230065664069118109019976259577027553918352078478607056883258133895830727297477728193653107871536114106017957309703506991226237490050173575249254905460418769088338559676986933840959201494109048573373638972149454382478456582836431858157504521116975807599914761036066048590902113634800197647207761217369887924683107723884466591812042264908397745585998663811318408534718953439345282750247777256629803681656347867986024942412465225270529431373423929083816080394821590211724610954953280626765154096069177589568306807918226753203721359253903296082543494929264464990234992087711025767235061882990565310558657635630333589282245755685529374631215353897943315688001572038981320686952732494369313235506583862111211467851482402768240724786754077668051426477267889490571027397428913659890490515074839543411278775525381467546597897529902913002997464326990247449767990783093688304028474560087730497413716069296878547149662715014585721363695650095878064822354176549181722597090114987069668312634056100784052164031581834333196352355536667495494873079367235198262734589606647097259018847295338438239097041500762704827374243400756335928156060300641183302122737447032475154940324485771344858955582254967543248084879444871124269413190934377094257982113699858815364600521032002928339634036929618105865750765914869279075945504995775796084104429791127200649816035220998673561812191749962786175936606484071576943231580082367343369922175456387948023852043683632668334644841706334261016442167732843552251112611897485017131239121571917823982947423393291369111783119726953242429489711293395883613219572501872269776461830976319358898437650657108644361761291597075018407209084658116209139227924936335057272202684741377474234181277651227226854539869655466037663300893670246946146296531357112428815498043215860070225354551491442970360436047151223615063855926487770666034914960924884410022696567594355862633964910750705924644409603609810759167828166081965020579144983415207988007429733285452535620518329772778051021407744981224889455906861373293611564403686626861840103684203277344752932008619852574746982225498217830035311256398829033370410499886246858604632815427968798046316849684300846938465249138982562548246278466527006584054778240517171301342058059156690358994698691787173415394280250166677214922189754886652321869203924671515020466662238427466056653877325519162358886024683841681836877089346822113532601053387160584755561524850404976379388)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723878398533530359980925164032,3109849250008075445639591139841,2198811232685460106325556402690,28383216540236858863679875779532222856005937473792265196755770045466188291,30505942506474107692912768907483652,297424236767143569740569096,233349692191672781339007499,1339503611224640976504080513083081382500877,2436499347153718307328715692558,1911606725719900918852208073232,2436495720228649482054496197137,284124281611710407660214803,5298052465390373705527413688694596523811339808317301584099393570740756,5244132572056072425938079658520557262464065519472220439137186350242325,5338492385391099665219414211325125969821795599911745175366039929920023,5405892252058976264706081749042675046505888460968096606568798955543064,5244132572056072425938079658520557262464065594432853171682177294047769,5298052465390373705527413688694596523811339883277934316644384514546202,5513732038727578823884749809390753569200436963697626163948222452734491,5351972358724674985116747718868635785158614097162382729061600791239196,207399393510119190356055953024617749300979814009858713221866203648395125044048159488285213,1904776274189523591498479906422111357138008325077734783732882312453619594190592544,1715312119445572296086957932684943627562038386442654646021388521359788063573027508820998560291,1904776274189523591498479906422111356781158277646211791270386798930510314758871588,1904776274189523591498479906422111356781158285622553420717169103003966494407334440,1904776274189523591498479906422111356781136496252064529779399488467883734163659305,11882475049140953947111915464226603539384644079970338726854557162630153471926659555396960095705642,232516635032900829040341785451917890275635779922451995706983879321556034460204,232516635032900829040341785451917890275635780490428812221021205165427740842542,1862070986719092312114951920175,15603808667061198317195987714997977816852242400245470677610982229572409214901647874616,1911609143571648234502419421753,295006385145924310243318330,28383135660394647626705446682047594629712166021176849369489533860158380603,2337464143567985852795798985276,299840317266700586930936382,24015492194255641885658020816919103,295005647258153567938288192,27009276309283224033857,15603927238160577261555547393409936237674564160913878192518841775327767171672010070598,2139382853850607218198875576903,2466273990020326920764349258313,411052931922660649335396939,12132781526162695622101298452574958907067669068,25475914821029053948445597155957325,270826392851934456319056462,27156904261108635736660,16415341244740042831715561625322480512411408983,85858169297451882131785174790576824026534262091048409093345730549684656061286392856494438295634319960,232514868253286933991870090776333974173237003250115251680297816584697123478105,422941679662467111466065178255569357700358257288273820808838945370,36602375751213432478331,10385831793732464285973217432345217,1911609143719132115099280382597,1904776274189523591498479906422111356781174615853338945947098324866512984077376137,1904776274189523591498479906422111357138008317100094723544735282503524975538018968,146232605647910595151068822569648396953,1904778989171312402216106477769057417048569836703180328040742655434616883786324638,422945897874752473928748170301942384990133406597739242643441097380,308310915688428876219194024,11062411053626450785311927541884719139659225777,2179031998088632935745348803250,30587141469529881176086430626650804,14318835261988242009843737097826248920103280345043154370852132437487312347371537096930881949604534,233350430349677102063459000,2456330566888990515666221800124,5709671416650001301324408101162603046240819906,28558900509164714169720502517013188,28383337879747938171012315928830524939748252754192206718510404082559392454,5709606073129982796464839158858118672910162634,29856974723800044570495393638947531,1904776274189523591498479906422111356781038467677809505289643645065400114686859981,85080734054256347578266549797810117330,671417488451416443357838904034087372297817078871510752320055188179,19797474050411551790983690829241046,222469064811362123680357079,2693894148418015977794882181851,29856945013239101721368796059966172,2337464144601003520923533875933,696978714916436816657082455755576763259624,2416744297419774144187285805802,32026574493789018430188,90624074787994814455689503248164587532471642135281,1904776274189523591498479906422111357138008319758550715114567028311139096098708233,2337507670653596706383847398154,1241451105997666432722067779858752833592084,1285058431381456079921341849630519538654007,15603949490148225185586314565235106519729039972593126275665216596133128000390194043707,11374730451209068443001492577892397651958995783,36602375751213432478579,77467972860644097860901011453015629775868684671861,89527145450019997063893385914856695398487108098935,127827554267769279710687641170070398003633171967757472065752114304239822790621942420085661,232516635356477789941826258080455391999976259437378233186028872688860740230051,232516635356477789941826258080455392010865960766570177295416304097061805792171,28383000854079293644236617147594074587907492737368085110558019595374205872,37635645818847963880382,127827554238119267418551236875508733359609536743710209431249998620209704705986224513653704,232516966613355653258195984804965347681509912557164615809110526429694644231115,1881890116753464543982989548493,575684125768007583773102975742729816383258395091828316190430613340606946379466699169756040628615089265650,2592647119752527503546022579165511588538254481391987115754499538594475996191614048545261532822303928941613116802493881343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9582627766641654632966121003700238964596976435883506920664528141414489573173039894735349383141774956092552567552771362116554261979910801573632179560623088223459990195434660149325029910277501044476977156606346417633166756534815695400614204628857904449280117495071298125991021485332705029825172083909251294224636541395875242127279879177698811843140738410746406338593078549815349646961732273898827821191642294411419326113701553158534588782104705861852465021070434377313361734608043234338977899925241308175789198246905442127746497966651393706320999250751869044122245081025502682678973732910210065182330413519653091653824590079528637656153556959103083557288193652471406274979962007084167737139597082117217613720484073704936775734720481059228927784038973726610284098496082357212847588584923138651634839445777772115231899082716856215608554672044391499767141395926366799778340830787012850313414171587628767648771712652356064152552171588287526175032056959784104001616382787485601581659638961663712422584135116477853754865481136965002152873285824289330511914278603489985195350770078899889519805471955766927043498753915497355758366532467045461747620926890503267068253637170110542397382378470283941663104731376673615847282823041958083675843647176476200246879133195973690411185269904124531440468550209269830710041288462890421502331090016910684755046359506220851499360643025797087970678817568064797562654899386426330779992326436163742723369331938879643224179741834483724740524576916793364737003779221608599765245454883065880900346562575893577801163708037648190589910896323820304043469166378854727730417844815113778226920485059527489205629877428640230378237484455389965372898283766160150705514527081097654480470064685422186897516462533894473061129111196758164950000068670312411058696543058609403422925573832074370052093299827364366592525972677198464029221850771837487072029111735725499938126220110478661216331577873453974285119246618836655782371288673149826382871593123932540670992927913404913179506141388821884191337129383979231467744816187843891328539369045083342484716302558155170549300680255451475564123148704962978879929278100642399636634620779717370078563938804438403544078166932559499553984170805267366281360347473857001570501582768603681149614078489890598953579461329045317546848648456073222489059219526798302366563620394247514611857906822056209139855012651293527170991648726184863315679264852514934749600529572971389728769063524530029334778555338849499192138598936467518917310088401695248272568814630159301443768515085642776248306413110492244600853530872422888710542520270230482471013796719335391484714643805936526659293262103057828351898423145197001245805703171394169867730501917916983969328652491373203335736389400124335862893911133619731339538698382033090706068902896495474326823998175317690636308138769187511594160520327318811076569543009551151389054551988539683498157538520611477285266486649789215127333793076415982498630791141107470635494798592995561629138071226977994002566444198359460786137320782480824571904136433195598854484323170051848353043884985194948697756089641224050378617605994304315745972391243445580771575901413788670954203046750851514403200103769746013026832020054909716485997907485431555637111978512322943344863030)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [73924937316823544055386262936180588479989107918657723680726070,148889195410207676079087430948350467148,224370586222855978234609918861397741703199968074354847276101968661933707631705,33797912324418076843178,20689919878800681120893375209020639,230706941980721462225189978217022735291449523437225298886398576153856536485104,6253324192576018515180687960656010454766420126875539250451,169492229295344178032479590645125356859,2525695111019770718121760628030,232516966694242077689044403124366442817541483265179173599780264125570370280790,15603927238160577261555547393409936237674831829757255981773332021836740353500647726431,1904778991159231100428651750394809899561272606987251090558518780599863612582174135,3464772795389972254448029620981642515700581621219090459346980729265602,2337464144601003534117673409987,1388500946232789608913899178813433407217103,127827554149180086050305755299366144946472761900129137052086064890777885198595143756979706,41967578736291923113452763225616644488305556474136991151960874080443604479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 662841078798767883905615401218861932512500035337623118184970755445950777814224759019841434619655219973483369280284546437611856958746387907302317711739334689233736715483400856033443530132870104297074781861656194350705025904954205788029868097358365842032867959047563893851467301463240099118357920039347209618176501805675087348558151142871990774172528556225724621515980332317313796786710500349871592309236739506126633923382162690772149601344863879808081750506235757119267850965824243809162389331664901913025908558771576495697225036828565183478259168373980934186905675474757174476070181540009068409078348398688792869588547760699338638291616490351773361721468789097292098698359925890899042015813638723128911129031593091071911195471124472542053573766607687049845386482293655853359835753321711835877124430129927604473329653110629746442314222081125441970657119638143031311667466699248636769769530865447397997865028448534412083505048122887398354926185519095133917675935911110825207147900589092840960502809722073856717769190437175022177202805440066677485968094293877027716221557733808979745009585746455663882717009417214077776725796574288857338310140324398176389984377941418957828748827211137742410684506548236992253891844633381436480829581696865447199289340617230563288400986574869404424135772761827254921068714599937331331190464662975845373888970850141454616358004724527775614513541787086831080756354401372475641329459747204581153791887725490469139945008743186157823961560544391376708627963807066360699974228883030891704156126616178699322600902448371776085441328801680264020053670531687903559166928811413127236914927837956005126098881017089149958958247130963848310607965736320439542005351001766331287585657853953291271223833567545971233037749553249442976235364539914774957265732246654243203785062776471182958825184629403285063589812354840437900195695352544916314557151109999030514192510186393142196578342506034145409553343280277421867699744710706268634081895187780522368867619643029453344339207761773515271190679316543099799793861662722002930877410450139902160153287197406326709522613589921268305834750379010899462479791852265237568126410936461154093286894529362545639374470555097185621918651135052351072421064446451476974888278959788711436728971124836686437714045078097853673532510111197660877823611320878450282563637719100321739382659611001462501639485130842276067351142366248966154910452971721990373230347610177912791329544127300883754457250384776667135563653931906565335190027733664726816966130257225183270722149279538162876643771741689261124340083439738503791610784086286800242300678205939323991534215352169874665499003577478554980450930398437317724306830704791772458251808828191772269493952097193820226745447901270603439206871413062446541214709216242403402202707281434694838695056192743835449419307286248028665866675801390667513023860065399053595801123831113034049667833097755305150687032941495268)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [127827371935011448926663044246814197659030029695474813135268787238986800147130048644783715,1241465727749048596121599325039991371112129,1241451106241094962046997383162326944587458,3763492480381408787072150281923,5351972358724674985116747718868635785158614115297745943001497805659845,36601583168238294179538,232513542632653357013258149224027438244340430639424613728019577195602814213850,27389203306616804989368516149205940925067019517910698221443860642273730286,1604554069186609504696944336680,3464772798604608490691314664147974426599449539429959575676972233432912,3464772801015408004657095717256761235260041952619305612749515724726125,4129922732009881348442291052398,285334978318753916881772399,233349839945800144047218545,2416744297419774144190507032434,83085918386070918423489461105858223990,10385831793732464303987615941828473,3525793483219698919139366248315,51628990804592197048850468426235678587551849129102692937146289,85080409446555289696897444731498536907,36749301304219057397709,301051014153925468938706895,3464767862091230859006677099346398402382887473735115561108265267142611,51628990804592197048812354807298539802270141817359744476946398,1911601890016640474734555733983,10170359506162896309998876272433813210056663010,3050424501049752415786249101283,3464767862091230859006677099346398401977219437144605388234104254013429,15416453767772203485967539201744889,1904776276950855776184374448652980842647600864945794234554645984636865234439806975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3021829724212069957202291904539227734624493109170298048425888469792272760093175237249848158519013854463892220094621539743005905744450911136911634066228862837541723549648351051611824007892694012188177446222241833260807050587886079915121164923792051236928368940127201301039945635092117020906520875317672801063420188366743676802536550925229188750753054884202650381417210232309294925645338066454002430014413927961334908531418339039852042179492569922025163424143801631144753428627637192121517165378896100772312729365103392433008097025119313436746392530218689516089152593813089014126895681823866388869135637717818443277251669962043181846516814126475788527662536501837891119594354100372454040529338097945752290512914972477914186553028040405280102793538445983211001984081924550528802202462280710314964438415135710924514363733598173849505682911625585206723179918832350331044376176352621972611073124688164181290768573702145617813561755256573698607555836583752723506631212979867516054846457658877636064267926767854305308967908887105324816986591943220985932579250832783124635980826938350137719291622741943036927384385016010762549990562261437340060048677859332695228666590430754659840684839537089050631040691977120116204774641153739517997335488708486799553159585762785267801287619452880664815085344396428831227357246489995024470800578626844094122922805297144927081679618117258698687681638547589890381220183962427529640512928562117354331491993161980021757157638750455807832366724502448805323057732688665482938081300920219817018189927210859054279329182645578428599180498337006092672804441038271313871788910014052547193999487108208311880513619538255789603234345308216257519938523440466083593006939581584021243932033066096378986049080065832011812208832708061126717229804434718524756584430509629590657071744855934808161208679560894338842382548738082540364977765710057911819123018623167886715285789449161157119593320903868722949870061231886611029136970352037633824166832293342616047710187645892674759385496904625165929848474107100182769954375769272441988731942694122431695054637520730387894719415437057037626532273808507618667090652997509630295489026442395266521694742148251608429894060706550169100140445594024321256625107589204949565385986687974040538002639687879159381238541322793615945144309560670948410491494528239733176183948328752542053392985352465216104020965236887713038325372326302533907815070376397619199625231022775954667203966125138671906994461102847400967798242446412925812608412896358734056022621578118561242408529285955729021734805355523669402988429529674102883928695197467722220763289212046307930208953461429062854587861139622502207417544755517602021583804267314267298855379745510214046091471910557796889355885960492920399143233514321093842595434528124210102612307969020738846221661970007527728899187703805966643467123832329525491562980635793201802071528735151687092179664916219027804051526059496596077)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [301050276284162521898295302,15603927238160577261555547393409936234751382474846630286461930043020915649758957281287,422939670229683243575481370515385275246783103331188153831210131466,275662536672268804435386381,116986263029307291246060154489382936594,301050128710209930880229395,2337507670653596726175056699412,308303683627880109984096277,1862084288445315304944275398682,252573441568105699873661650736127025180,1904776274189523591498479906422111357138008322417655931944092718047120119423967269,257528356446190115055902764,297423793973223808626892845,291385805829104797376520239,8578349718664100164462376210212398016944337804247413971124206383881866909414376407776275237904442,301053965632928879660015677,2337507665930563710560560652352,15603764202901139814019303846702952661263269026687265925701288161249776224441224962115,233350430385732287898361926,51629064400307349934307717679661337782616737155088252686082119,37635303532075701674058,1862055270683437321935680577611,3090491794200527524293302789697315533473786920455973047342673604127637590864240716,422945295273063701039010354391191396680988911286841348530537537613,28485141944798668759118,28485033816619727233103,28485069849815329579088,499298908349729660140626001,372358007833314454061359186,259946208121448173377921107,51629137924164120352630391882561306455476234841869120020193364,233349692371847553833803861,3464762924773918233766151846781069938934112883823269503869602340577366,3464772798604976382410765350002833145953745808843843529930317342482519,1881891329073755308344841183320,10142413177600879592782470374498393,10142413177599551355144972179087450,10385831787685474004658636735684699,85080409446521439331226377345578442844,232516635032900829040341785451917890275635781220526210340690786454180116766813,15603882788477401524832317945583991107852040026502215049875945316437578965571524141150,11062389331387492655402693179588931706115891295,422944692965572178783311776804969549040554636761602246675768057953,37635591797640520966242,187009140817317938027685280850598094856861112184169961372291231759537376259321153288609894,295005499630151183516180583,2545513032424336043826134098026,1911606724244071301171686973557,1350402617231150981663492685019304260936071,10884026937243897532069148304969246812118622603,3464767863697874571330350973227734745055987831107205295477754720199152,2816296127107796146893575189261190640599731951541154074261160481718236099711902207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 308609897328845868833198043210143711787501975273038089340428246138840135587584019963775367386022191384089559826929203849836735955114640479082285574741831366504044098726583627076144973723838059140563429789050842568319334422874213444252403400100667256799905905537585813243239187653776394970802524586708267970930714016949896141004006332956309847199189495723055729903277906120517492852713300628654789806411550979233236369643535757187189678299730783209822146217717626529656744485120184037725438826892154016720778123335739526140926506694027605733468987637641411654117954925599258651428977054223903008766445706272038592886610439101406685399144147338587017590993923491109624639174631861173041226023780479533622266396110361109223994190100820529583501655980341760802931768687598250486688823596228941605451228608862411549968605314997195278349112481604302218531635586206022763857515309329895295640398642795257917787710167386434602015965567801465156604845285231849903840279381059160830237597487976569339600650098484748210685495695796974880245795252354553130768265886355074715027501855972550838498781331332507810357764295653718625529072882507284255883235172237410945702088750180638737567413336062792725856345276017025629934632976313003254277657065242139402274089726771443275780028009992206764814021542800389963388596304301754497591848024507130098705409110686461494948592455982309975789595155347067303885950552892400992523798729920511767950852934280036416860636627409901796616001597510944695718491326538946916852640349062244831744990036873989680695016279024863851686025593701755282013317747847339659714129163569920482592785660954039886751859408437764856215409768121147435474301145577610703665443998302106389199846126156815778540385897656314014404326669161308554186830254974109691904445304026282169364232984236036159816351446582735498440576191993667865534910041793355899357792956943428269079502688093039663702060082326343017827483277558136321922496633918037544830949890630988448319137436038903724464997078934242272486901114244581134833975619486702680279413453428799991763244105685922588564438093870570532460093440088002718249193618563608347976960987206529190820895428694732002501169224102180680944936873133211998817815287846889850923115366127413317717262647521264383708011359069242810589806304215540734642781209813705242766678332592887305257546280212242947906284399298899213050338751604454007564871691791096929557859815486888506451432523448596347193247046376815261058816634054406119483742515231530946582689228543206253694301021080404983773062992371220281894724231816776003680416306553659443808463629408994913301142885285141427005911313207517702562078803944625105877399147803388812582552439570294605889866658668047461948977657105867908512278387448325169931353053836949537254864525912835072577071537264931835354838531738090160634447873791122640064094371934517208500644149492671104614155122064636007018898625405095788234516212681326169640546519209023860923203126372771465905690519285337532985093075846362971651430692521374755554759661726330769046680828443972900957272967728061828697614)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [307100217071630416103383587,232513542632650066004339699168806074179767158444800908569455799894543309251139,232515310072892914453012433929809359390763318937395126839714493696138978566726,4468072241212072520,308312391463996776758846026,20447046011898444968406301624443525,1267801731894731082500184089224,51629064364378158611504780591151511738920689921303634404221624,301051014171944261736047290,307093724232047617803330235,422941679662419220980591579638836411906686273372873675795709862632,232516856104535910112280808625923270850299184566485811727780130544721092453125,36602375751213432480665,51629064364378158611542895540046832899367207036497766038938538,422945295886076883162087564690015552027516528035912977430206522293,3464767863899134238512656576218040690070764994441389702717912527446971,28383135660396857411781448251089152159348902199123769495686838345809568701,51629113488055143294810211970464551190957774942825760129590247,3464772798604608490691314664142528579500718739098672678151003661706216,3464767858876300290829903156041426406791012603531284974533351203709947,3464767858876300299813023192952279157234155083754907947718665204704255]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 52784984883381314285318349399444446886167379700311506606118321475896969432906248553996256650836672056833443915211891772787324800492035346042284631362705699516070840175567701711674010054753333876676711293814687240545079335506144207478403442327143794998910623265753289757131991606118150376428922805391674760068396447763615643222957025619294124488483927795996979783982482049807153796650435273509883398397491959658250704756854719205307267884235561395814167640953352321674891082217520896528028775268093550092602305037412153284634013221599517080286552139903204128558495057608010293941449245355561876611147838620697800558451090602849390078690427563637713012092111726399808004140002863789943050210075922151779633550256580183281341002170801086879462038435640223138881897065556560680494941955499492100170489052273625906107376275558075613273976997690120876709618361704234643041689190279430738445671351574324268777905213582067429205992027442472042969275483105947489344730772550074791906282323900299061981043563452926018552904983061887310709876497739463643442885450180230011172416360679414199221386002621907826660545407539292331764689335996383719729587274173323868171945246342137597354724786296649622056485067484900547216886676024686988571821382116426870602087102535100712193314364409520042321446517767213968249757192583604281375190451362948960791238762347354586995317165146538688658873050409905076980584524569912918499671847753347940617887752826297515417764371298069802804956803054851489729473857963796526582512054161276334307821178436359273540780011148013980178489883385368495572551286038431758990714397724476348568653449105473431094511751956234229029683390122251978341444355722188776999171920567536768672412494751482267281890365278222220767682803077472866758415296852735561203261660290028776707847967790594701466398054742309096353236594259109437250774852642159745077881887007008339106039750361048212402057949076476107594256214708129218872436336941751193376130015987337900636495891465060490988962234069028857460326223709459905396799264990147031887841358877611817861727852769158443479641065734430961450834272254346548474822459581414103949728036875055206506978417384708567521068867666648658458385804806862129479391166666915764013220242653968783836502653405140417847795318878112258389523957934178446916303681714108937615443645012734663140425049057200744210861239577128285707147483370758895505729087237945475957519113492504985551637815051908053946523692035762927808408262772495851709023297366012541682995751537769973486175124595527493749983613620363511029876810994626674194224664354471683041045484595325047944855985016675009100819981359227018720086815656687955764426372428121326224612667338317527015933070093329565032471004783578821561957288566009225279128792205369768373771529556299693366109128675796153809514654490327575668964182387770826381022608358437299943833618731699254241003969383091555387654107421392698257557675152670972644371224268717385591588917214)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302376021042255689880954662005799772817467031405108438069,30586943388243852785925835039843382,2003751406560415623746463194551715368313912,85080409535711157093089782210996249659,2003751406885726478373141060648229789803580,299846663072683562106496062,164844231250270890557362369942523749441,3723878398533872721526152504387,28383216561632435453966201803012626124359259254484128578776114455284851802,276871759909884330202276982,307103759260823715799409795,2456268906358843221425735902345,270821817014423907130975371,270825063785559854794876049,270824768637654675441984658,308304569143664237196780720,1904776276840481761113489125832550944923552864679105800160406314090050433920050413,3464762924773967288593622209105633454339797305126178620580833661330680,224882635868984435608429817,275657520292891219922822394,6302376021042255689877630861829747234198307865233466893570,307093723763662261440521476,232516193536873454181698627282091266784730092794681728931220633353318361769239,422939670229683243575347538814293821507621591054354764779829601560,270830672514492581113636122,27451890065298370503963,3723878398533872699523302991132,302259497341767516307957021,299847254161309967449892127,51628770125244544388951984869675726462369472388548051789456672,297423793991242609478182178,6253315216762196385886517618095052669177927766012064703793,8578349729608307797885728539361488896564809119887778315244944155782599080125475702885531878991169,422945898561403266244869742768103464661297526666289765865751881064,15603927252638011817240728591791892684451785221153213260556718973990476102991003034990,232516966694215740977952531565682657856998106946656224690516185419920493028739,3723878398533818643129607955916,3464772801015015557077972932756304247119347230908182213910954650150349,51628966296647492538874040695887512625647746827322215731078616,1904778990496730831251143857064800872940548925536540744359401370112474863581144575]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1532118416483271835782626212486959987275240086217709980900561577565379016070087780693422437404030112243178740937009243228399670236219128805013532186347648425762786034580664436700187189391052221689176065424062099170188933201740082841492400509113787688679513502083264947362428322811003629576270868437593896271311471810161547240335965496896479504606077840622961517426808682211615782801674057376765398054515845885683318686078467805491086076318248956821777761957302734914844614274778910528689347750712554072943758902152421233143176216546131274271386701354619926416890257792476066925364970080575623950310530044929434042487827096706066426246342379106741078350836129565237205312644150162287972618963442018124707641863531406908790034438877822911485114550113573790901910415483568456054029580360839855182048108293838162331490498275584411094947861489825879867725617573205573658627736913472355554318005564927905513104055361821824930094365266480610105968949751802724554857125529987293249402676808862936139307525363282671223353564363558410481733886513965119239766398803170622337989650530888502887299880021663900569499577916239550321464510195332415742440400033396491232910008898625968804951638681180587100948376451225984771229043946622557885114771624722023232699912343575872609234020238965129054559741165691922924763294713827828251137352148907452062096247966462018711515596396374420868451107956826651344809566188699213327148383560379948994003648013709457411038753363474191703469985929776616055050740113679865531590847161632464697949847179302051940220247917703612671528610168051857108951725981657939573406986646766947816815084122768448403153187790803740959867864778154335968379727927910951326989108495224719734334252633538290977967909508311183769469830556952485575472631580002641478049067143627560195523310272379195547280557705682460692548774400766557666464129375508160471483898105647643037669645030971949592026670994720477655563088538554120760650363691804001548699373493982097691417744615347275057262582248702718894357272231637639953722031437769873211272058701432388156992002059364142517124167780953012595996945752906225854787262470523351183220361450402005895779783294770832600613379422465589244449935594944131222202408024853998769140711801812369649617778897547722172704387988086148614168294972605554834221064376160280546674972438663925211309308160487921355897718010693182396147858860035159220141717338494108207485529874850576111262018771469717473600326654752821800014333809659282601888933927982339407812124156608451022734523862643969328876216661652071546184783291009087584149302200754502162920645983436264752818761252374700078528478589673276552502096192813889941105631377801065608446209743095401115856431480135010592562403391416026418572097038995056195512031882680103651955123929589111696746257726141082656493102129789590836968884990703409272874895842306674571830261608142042707225749876804234782820193932639396336976788924450376144136652099786621416411131283338315415972299139135002545287936937904254020340468223001610974973622525311182792164734)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51629138007983797149031951021496965336153279777130271961556514,12489756788864857859476394642291799981470557732,3723878398533656460770491016750,11062476457633402208885824193790385682314307122,85080734143412216007620714575462934067,422945898267164122398931325068504075938154601855767767294611334710,299844891680778949317240380,261159413982044247963117119,422944090486405224931229557237853251223686409128882747222950979136,308304569089632041884657219,1904776276840266055203440706207067213188985478504798239319951643420144814467098186,1904776274189523591499283645256254091357616846841805829873725769440918519480821461,3464767858876300290829537780621184040095507215987872615880992159475430,279289906697023172663289576,232516966694227265736861298159851699723160474720659351976335141123524230686460,28383418785916414274519201435261141211762209931288704658298421282101045036,295009337021345648611600173,37634745028551598253871,51628623005672621085128501947151969706615436891213916995364657,3109856503562993133414639052595,30830530399284500837738257286866741,51628377773451141807500210592763390416607852552117096610572089,469074434423568045751543610,6302292201365280860586808864403572939000858282754707859260,232516856104524391580379560183628186066019953722695870831634428287039361558334,422943086052041860309039293592247107345145525770493176182979471167,295006385127916516319831877,257529684737875211390461770,769322778486972762631328687240429262222428925255264099,20689969396405056711434942072760164,28383418766168952755743249728700206502702609497404455382183932840130160491,232516966532456065996852698711053713738928906111854021168858278786016820373363,51629064376362107108299988985759692154975431929119337226741729,8578349731596386545842553684328357007983011767249616209162189048995382490949192355373032215455732,232514647329997383990181720517671759990974714463691818207239911582181440661497,85080409565408418376039506800398018556,51628377713585842489970430708438635559835957274283883511949311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1013208597352268465839728954053618145673227475209395728045297338657651012600757892463025224670065667877184538779343115933810214998811588727657358957736784761898375413519129618537005851238893143777693396732616448170353735141408226519416653858096169315520256244665290701656307738656866293562834774670724556497700808237569684243368898893387694921561685226700775595329795992522888046565170555032913622093636869606618481867036116144602843422822221579874569631503608460841031738612012517979401552739572175009552499141478709614579993112269628064910963701427996536357534793771393296921860421528354763258884952011359426902513078690215005276745050927658383804643460504055049123155492463449844080441916692886433375217419628726884386239360416551700093672338475989093716862895126544318949767207435050843177750416179668068279870705125308758500756044700528412453169645114795559995026467976152960818203142341760372271655544437774017411184586935057921619845770192113106767021480669057886180017532905581221287910636646630240888421425783172775089134775922984194134341593316033898285840996809597538868041628973421377730416906425332306180703314236828934062145426025085250813825541883444606735892245116192634636632319638708982592207691960616252749220735294713422568497389536861778324954417175958754170596414397666153247913561678406767821188775366179491592185195288186992736845667910199502494249790484591496009404816800404005586573574036609405502526907977225247203515474586879350617204932444096262448793298511748653439851352734564648452290285037166258366478447515277226085313804263167953006165570203807918985996467471580895279052766198428150509519109423298273549219247739395405698879700422738379007290642836431244326156448758510928985379852810929395947354693018953960439237931423385149980621096082734100566127864253994883683275049925828793566357093656513414115137538179652420977626324869573807283052007844582636252551557551028562115561093258789149686779501062656380023507414581256001581178191612550238651991894597267497353155364277518400708288039450652295776001360271697707183746480040928441504711803837926864192067319942217994135282260509780704295770814106216740613583103451823708864065969753944103134342997560172241574312925001844947138748292337630600882931218254882749116704098092238727369024592281791070288547325661737479601979731407107628568460910580788155818304176928204051037573665811107742220868264469047211707002781351361483236620072870075734612214387896795756801349720954728304175606703365423570852235080907687015660073257232564981166477998055235040009495920007257198147464363959738429884475876637614405212467529112060744611179817637676470157549081060110634579249220072909684051690130138371206666127633571657751460549924237991756128953077667934828644391414740611731536727421687477561550085379977778553917428879167487539565729189342465009798376901855551184998699126501580548515241033340886913887370714633159196416497919741850678341506218805806699485230794025)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [369129250526501718416760408858911138806616730116509546547836898667643058563139,1548275169386144437012945386235374618355817975238330849719871870682142774853816318697064769610,3723869934872201469844639754467,19960000754931576289883107172821404,769333010381134727768590093748542821948761073348028877,422939670229683243575570589829733009944395492446259904002108205518,3464772798604608490691314664142519938707429941123100141904306703215055,28383418766168952755743249728700206502702609497403246456364318210955454936,31436729082983253715417,30845982844480278112730,769333010381134727768265486063201566674598124590508507,41634798731699557066097275437043227096936341519863046922863494620797708783,1047163323832887205632975034527372680277613993470693279977806231192171605043719205261278325236,8578361952818933813037586133632241559988184492828773026270686914209389083189077993131103506180607]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19328248470532004367982466396771990683488068057973163608447050631034876651423658905818010042092816949430401350339254622128056876797512185600885043202049031450694171996036995975407852216727722504638897413171634377825693440212608606593357073930386563262858323592644165191289048556898921249815096249148103239288003486419369481153309390002156995002296082091161718763843406886629881369495811886957308016246495114028074048463915055394830734768826749105051380567206216420999131140848249393144409540405325532472950720841400674875772395907391048775530848039503572136058024227298862260169089450086171683688790608449354579677067949166769084888190654128253954955045159601492850494645674907203963137675994454540695569820997444125256442728584493590904615667378816079370682080753995517439977999123244805918482691235357297496382109939785634290322889317168162636481626821899880501711797693880821263024472979569331334433399066121468288592615285884856950300036741371461318788399551936081806472607451399716452452399840101841991276189711338568868343127008627976760651069806442251588662812268154197949060112866936176243000745569579409916184703073627796956541096060804271727030992443450242031574969723999458859000969720590302342133820306514589138457653008912518411713876224879351714691345707826741052557098965415545894632498729709658238834957058461724039977356808028858521820687904987485118931845985050724786203856598877135061856820204344023493481836767465995885960113708843579494110599219982047947435483863378634696860289986421757126712432655696307110468808010557074654624814217836468577458892387912358221893017345980680532796924343048604384698669961842981759533416194559698883444562844558888960631244466573289608588729895933791484993424374440921556190055771264890363498488599707736881289395919709937584218407699281582813704017313151653353667272842497629427299877528707128076275449307584191591657255215780832407291081023186508398350776535330399938810428799024858556934000574209606541665210920617911038850674977388052726009103237996186153428891446288157649146221810893640977411953525250665968102802340542989990258325495028173243843290759726155015748266493464689606647468901994400773335382745331544247731864126700423519610971453430884283109497466477369609038514628575838003228773206392020337407035396252716511576273483307604733824434511250676454861088254916397504089747133696470381794857992367857369674456990624365577042397373884999115509356938874178584252478521506772313097302640948476438496011506160248941094684125281005824850655930326964678230553537075664518601985889217855040245261063316379192333776842713770174295145999251342373189307122451074547970059023918004018770246232690563499221168196326913749421488369369292737403528047215422732359031584620194931170735464774262316599246129708976277485221843694803609990365787186440484496048704705234591797751040125827385734818923148278965872887618106656820394)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51629138007983797149053730421639884744881959280112521880840867,769333010381134727768265466218684089910183116587379372,696981374102783361977044017006524458642094,769333010381134727768265486063201566674598124590508719,6302376021042255722557367699420094578340528810904633256626,3050435389646270299072333753011,422945898561403266245092782892513150674860283644638878538696796953,51629064403302333547374065480342035597474878710019798848547610,6302376021042255722554709081169247917381357805206062279451,51629064364378158611548336734604169701194270488776158035094300,3464767861287467504943692882987250900407571173739878079925175163595549,3464767861287737316948528330415585439295937316354642316711530404817695,3464767861086600249412050072463189849778646652208917836124095306312480,51629064364378158611548336734604229151330375857780453386005281,51629064379355262461531890120979913807207753243860287454751522,51629064415277878186774381816953225825002150380223382701779747,6302376027255020349191426540591191674187712929634291329828,6302376021042255689883613117977548056824873185577186667301,51629064397314194581075813221046588278381458617210997157702438,6302376021042255689883613685993970189638593895841442081575,51629064364378158611526558663121229649204021070817558267210536,51629064403304526022940959659569537832974001741692155343448873,6302376021042255722554709081169247917381357805206062279467,769333010381134731757166507125851114158835933245647660,6302376021042255722557367699420094578340528810904633256749,6302376021042255689877630699412022542584943349389684157230,51629064364378158789965192011375496909741716695115602993654575,51629064364378158789965189352676066907064579427203119452564272,6302376021042255689877630699451646295248632435219853781809,51629064379355262461531890120979973257343858612864582805662514,422945295886091860265803754667893680256159810116948069558378605363,3464767860885733074695966907474772091201013427728916469815069979749172,422945295273066698579136129012135280869891713505930743162554592053,28383378299920075643628117869222176736659530011648228592690979842083302198,640152901862313528556894489565497712703132997982448784074363513656,673062993008737649399993873216644722802787715295120381341335694137,653316938320883176894134243025956516742994884907517422981152385850,28383378342706609637450294151432198154868743622595503519253121120171502395,28383378342706810799070696051469002221664268661327858057200450932584000316,422945295616357667969735727110672764471304924512603691873178266429,28383378318022434339587943798081299782316922934389072455865246790039415615,3464767859881396752136767731057199863208937250935020495367728994233153,51629064379355262461531894773521347419793233821276660802300738,422945697694186658046021196525667113435385046902335721939915811651,28383378299914651982487546120395727683024635563420256626551021187246631748,51629064364378158656160724807632247532293528941343956467493701,422945295272985877903521113625795553766670587660868572773522647879,422945295910596811816031011189261417870074443942716558081508289352,422945898561436204109098995772982136396218274714645859768596736841,232516635194727982966266361521060914840397552714019718370738262577022504315722,422945697694147733871085300018189056014304081947851122670585555787,6302376021042255689882283889981772812358526295550303972172,422945295591852716420668163790123751816229194064130150917635091277,422945295542812859112736712870671340715977346637572493550856481615,28383378326248952299517737235481752563043619122014997154084205032505650000,422945295886076883162132166185729525306456864535488713390304832337,51629064400307349934307714356266809945120889767327497482185554,6302376022870515437198718110498690834465590653822514277203,653316938320883176894134243025956516742994887121306877807799970644,3464767861287590197386471456228877054829696115390285177598327561431893,3464767862292073594610397341832292541131656505447114819575334426684247,3464767861287590197376605205085183702595328764623841534283780822707032,422945295518277957373715973561492342254157436270637048952379452249,422945898561403266245048159620721536499053260869859188531818441562,232516635032900829040341785451917890232060359823951355626177202766772474882907,51629064400307349934307715685819324283695189397917713783106397,3464767862291803782605561983677718858237852489710569975381774442998622,769333010381134727768265466218684089910260083207744353,51629113488055143294810217287376514518744934713511086166158210,28383378299914651982463596856923570584970090950221556649763566735553866627,645089415534277146683359397113169764218081214139449505368432225156,651671433763561970851979273843399166238012158192351701570663263109,46051916393645517890055519188900523386505051262001319876519616455265004423,28383378299914651982463596856923570584970090950221556649763579931035577224,232516635032900829040341785451917890275635781301764818910825891594521203616650,28383378299914651982463596856923570584970091069080731581371287413902846859,28383378299914651982463596856923570584969766382158763264483619287198739341,645089415534277146683359397113169764218090887169662205246276152206,3464767858876300290828075788198678050572213231358883106203814807251856,3464767858876300290828075788198678050572213239825200766273550616931218,187009140817317938027685280850598094856861112184186305561269054385500877259800022888885140,3464767858876300290828075788198678050572213250701696220037881602550678,28383378299914651982463596856923570590287570989395016360592457974834932632,45059722964660854298920948347035051123854581313050481756327706832676367257,3464767858876300290828075788198678050572213250701696220037881602550685,189003472597475096579947365077031825554654446274004395566123644263259086551930402564090791,34156746505225290970786595963874229,152215023827184312238058231641702214582,51629113488055143294810217287376514486103789793638993248398263,9817805476541227246130353054198712,310730685590804238764616633,85080409486185091712195228154347531195,2139382857244862179753859853244,3464767862894405549202683203201490762436085857019124770581437769624509,51628524925955447460556862770714546453970614671374661316815806,51628524925955447460556862770714546437045653196769852870929343,51628524925955447460556862770714605887181758565774148221840320,422944692965572178783311776804969548971200980341950200181224156099,51628794666128209031347518491140541701759690169173682507000772,51629064364378158611488447037944954907717219711547927921208261,454573966659204268369423302,276876482852898336198142919,301058836402119036642307016,280504588657459513487666121,3763492480381408760679576808394,422945898267164122398842122088375784497000695179746436921626504139,28383378299914652080588213919768473924344129430281478148266814993335626701,3464771155510850647521862417950502844730932805745751854927308117027790,2816296126886562773530286697196741836881758096071510944762044591539481862929001423,3464772801015162769441366075320172016662528652241732394063951593515988,3763492480380958365525487561685,3464721778521565167289303752534304469053812419845511544518119093742588,1904776276840212084298862550756351564112573712870303127795201800361641280175123455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1203437122866689866340975000303691988701132980701412510518945879161886170073784853037259216363495223023505996525060293838689169609311720663800328522937728460920962993658857135295597004676783451989524041734356621782891831602638920924968319356454886133632759303828190632613593654699868002789408332058449845946192737430525006642651411728210192388159319096009714842612188655720662456974692272208342851697107226244196663442368897261659213675500612379831876455586689018588481011046916353316998178507036147269273925765130578693636899830874634617788040041433024975718306964779859532558468568900264452942458081241440145817088018138098930596269571401545124105266874083407931099780871023166369934581658124120251831198642329678409599091840863147480969704029273962230964125761394493681974160368864176754591874730275040632835771010387213511183318644412106350914596989264968332241588404814165091700519854576270239332439377191973702140138334360733766461123051406348346234855141939336929841576150004796773604751219680926431398548108216278335100883061338955915988453136665737547332239445794734367191229573726535818938218928296617645478956736686343342967253906851662787287210833649490551200877178037401691089202276914229126988082286467737640826586341410327568672545834589994253155253793140034521063666304264010326799839119545868861543118282178517336824647210322807667291008625355321763149653362106713598291970526283407611577973313625967826507391814594786851273901225925553612337575999437249675864205096696013389609409477955974271725969819310262218053509879401585875874011923713283687278057170313142488131442559753707977851223053111981753875686584689406730445508740028891479907410279459899358588576556308857464046779600168420795397474475822209620088671390045116142741342683532131013090017792189791893811629669322906648144443346346218680041959191784210167746721358586569177142718804511037272539787722105081703074138323841054313142733831336213654979135074056061590265386320462871631993133516648732121106743996886180811759324120659891083234475964513073015891069981712247463548115284042039864834809935440895802281799713768890595243306927519325809726762959450640311012734335653958737094023407205206888710064903736279105265629093422691417572400107173164194261988684480015450955025993637852970661542258959488057177679106018839454866385199524769391806617194021224789827401622259056639159314055455027952589678246471965469853646303646288129055601212379798443785222158081264582979512815477914800976485544335120520927450366793242569290217722806719971406016908613598331206725371163914669408544496412598942033936360297796973408987075811121319040952546550203481769206686591031408212604317881186031908201064271079335687327969465007317505758787196497059106136173804113750479123072391311335686222971414401425397812060544106916768674942643703640876428255631318825839960969798512003105336512100338015820404190055468588805950377286059528003682260838530679483935976706974529723220055297460863956675822172797020725449970415341220988866106540828853194249015034181940505827045945876634132272646399010767195956522185627653057543100705095832742092565255862328913378503200679682447596551078137549281091611811159129785155604776558829137851194399491523888243691896974159514408758338383235786889637452787767506475649982530329270581869269665861750673555050780308426477)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3464767862090936527072457269928670812669654600235554122867451696032783,15254214270175963456093280316828711,143572851294904696590314285478445198376,41634798731699557066097275437043227096936341519812272481215600952033455229,51629064364378158611477554013951481098797033472364037067287679,1911609144161980080254408764544,23071097871454722240760108623435715114411979561078113797984400433102650977147766844549,3801447146244123783,17850550900183403722107629693611145,422945295273045742106712344619464557289512877343693070491580673162,51629064364378158611548336734360780805293263557522857814961292,51629064382348418751509451056360117321821914564896008420240527,6302376029447272843306052639798581898164702701511662414997,3050435381382128947448821460121,51629064394321040342951947422012628665381107217979933025676442,51629064364378158611548336734604169716910306143766337306274974,422945295518277963586213111041868271860313962028468675313411599523,3109815400085126236027799710885,422945295886094853422227585690710572662093136883378564755501657255,187009140817317938027685280850598094856861112184169967355196565242248138577206520210304169,422945295420198241296797427507613628859527391396909990530308680874,422945295273066694194408209567440976549371304748303889532420664491,276875449727126210991500462,28383378299914652105117126424187341493731954060047118035682428963479923888,36749301304219056876721,51629064379355262461537344609358800391863597707480063246904499,422945697694147733871129912406262084092111002542121243926431313076,422945295886103834715476609299165963315308302091415901344336489654,2307781390870665064049204145335,302259497341767511475596474,10214961017167940884230437153917990902329748672,17282643431281156950237106657602753,1904776276950640058758205417634720800633649032739878469010398183206168682980224200,3464767858876300305800430471702556334684076407628526772641027937578185,297423793991242603572079823,28383378299918870611743404765725690186564977269730845828390732959155793104,422945295273045742106712344619464557329130585378284083175876766930,302259940063625287484910804,127827554252940653515644080584006774685492114063207373432645959408523566179245460355853538,3464767859881396716217807365806718279711428798569627358618114663427301,22068024277871707647563658317737191,51628377713587303991602317093486104249805146287310432323808492,6302376021042255689884942345973317256662122002458195832046,3723878398533314187198811385071,276876482798848541182438640,25560142389618937612875669191553348713547563350838251079656750950386380300319160184062,187012236982943724282254916622537718675345979264003177141009691600206466751255737468071168,2693815559385141724338364525826,1165312405835261052794477596814411122319074995366024537043134226487150740215605003892002270547,51629113488055143294810208646501808851249502794770354019249653,233350282343354756218891767,28383378309793906628225964756499932734524506693454456186957728918434786808,2905332102431301627025257594130022109964935374130215114680012546935917003775192570,422945697694222574082000384587664916515788755847874819026652016125,28383378332830970749481921116023565165406789707639731176948665779832008191]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2179146924466304442681336889106197411388261137132807232889948597517106403456774161444141843294076021242552871893003242776504512762316543077098248528805262646154400097877005536967030270886755900933384809280877307692394175143402888850133471490873370876487105398479603106700717306045552731222530140439960180655669184421492041464158861005738016336251724471054723640339381917270411207511475702840774338695585470832001938719939449514640385710620474768698127627874252246163085953936819240440241837928782287213151000578684663426040400399935525811112714984491337625283830118029614579272496997175904635048829541925462654407887458584444894481542543316406757938709547376811007356069452997883575462870628031067365024078787553860863512159843878812259016812837707606419263281752449647870509043025675529409789152586711966159992647882019295265971417660408554021525978914131515305917621530123759846840169048271644834382409432905963686901203434906214321805350645238297656005213239505697893018844727703533567723807511825938392003576565873507575558062396762342795234068843473913268186095650264243811052514882629873637593583473120725598682388060947993971402706107520517613333985680534970940382848762087705782424569705588472212553246142739535149734206774827701273907235020459310988329245769036091427848373395500237954202135300341297828543101227587245392147790948450886753621959230351036395577360235779801342198228080035968390910187683751261078732731268351278769765347699723026697304693630330185837603619897430946194833281041395848099888967112802583887363834126871932304420378485121139234339273501343300207771891778758988882749807433578779695386429262070740624850761219117476057413694574428761784285331349958931330400922127250658235607545812605922338650862208574387558694416147429607042229638926086554967871785789975610904447821847573292917203392899393453153870971872238468083723335475202265362747658159010379405118953731864764473032486709637693910334195942772078092002968694890974391627412325047716561459869564334937240693334990145094524509765079413160586510046103526309248249301599683264026145088355592146974789447937967486031131494726182054656332037596306390917502493388319052647750030683961793994534903773740378893061651137075143525089767393108330758466052283829638562584765945061925946530311169110795323256097534980929396866281181144822602760948347771725133604586103672270837271107013065078015191204413784077658532087249836648257193649467336866516409141525691640948327276142414767711602452649911664290751953563482095770665139910056679072858633900601756459024256597793458562884737909188993446867057737289774885422091379196829341761274396002849832065413514438872851986831842901824989422248185166364669519859853238760532055867087983497136361582277876220729008520549108104772532230329074458350737177597283446817555187592958829395346322157191578798453966942982946046749609719673331158715692272388106693471248886189969090977756812048707375858302905063281537603370996382296605299317445582941401995290398578678196815900263753537148878281691117791526977022406045460901222548136)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302376021043147774140721789034971007768238615299467030019,310731423965091317998464516,22068380863841272622072378266529477,232516856266300526628856599039430056355255519376363690449887466776638578798298,3464767858876790719340015207110486615997824303034040781315898177007324,68697714047903646891481162340115259156244784033503,422945697694147741179039534253750937262962027726242444353457139476,1108275398497895442378961117538948533809633877419750626497957600049891770024706896716206583608,13471261718412845546559947063283918494025330491,51629064394321040476805419274032982653334142797340276684009288,3464767862894405549202683203201490762436026426225832515411209214013262,2109704938332592719011907383124,3464767860082263992703364526142374171174055304435768832250350373482328,3464771155511071326887054881758036896705527174004083663983444365717338,422945295272985875345224138819168107920543813238392607041282944859,51629064364378158745363696960880301859841297526369034840616798,3464767862894699905094570406652877593126798706560153468268078074998700,25560520339524429099029189183245197324202454351792459036356270820361162611916472102830,232516635369961055289612645779604608662148436465653754479811583333377221373872,1904776274189793207424215042391325377677701418563239406615018712913484886435999668,28383378299918669572833404576649106356259929167447001970076265892812206006,28383378341059498142084828022697004043145100150976371463606044025871970245,28383378299916058298517469297407039380761459108980138590086961422635675592,3464767862894528241642903970101038875880263420240925040206553478901709,3464767858876300290828075788198678050572213245865992941579364903727061,1246944812687953816026674530636868551847894,51629138007983797149031942380135679904951487001761166312550397,354654797660070999392731639908449964595329025162379778369612700972417901441023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 25631259316991239270201043420159625340455400396629110879149115481875220734488633063480833662218504613559402548981183589895875538026984028559919347060616237293217564658322398007226696155387882487571789909291079950556643487330885267118870742436369565310807989039167817927017409378728516256638851394669851203450913322393324171880474167806404647123613033917114633459667061875903570945889292764621162733486393070033070523396423558135218132485878966321389454176215136824013842240070418530867455949167877255731930527024860486653722009774214749741103311621668769302337527129991162835345853209483841624072981918151738571213317533614630620393685908199109295451361921491132050964071830038796474707409339245933866712467354795633122294981741711635050107153120166044642461746214850679724261893293302510406091620746795764252814164188980128449525290963811064846196927013432393131114529526530704708188892166457977474465730286866886887214134001739036979495113870378269626927969456675647056747230269301326884257504391782975494923066696013994076702771326633696683332775443514009955764932339697936547866187170312377864999030732392180613784664592398391008097864869605747511047057150650946720991098744505140447682336884702167029181199176523935799010663615638036880773000677124643955609337044252162018889782067959635688283951632653054777801199748883620622941096544845310217762786705122533581533093487784045153026199146667126280854459703672503407407672395652856873527497017876562234666679047327983471001687137774294894706598560018943478258299150391083596616446830182607333781344156747025632034420810487733373232366061436699309734866680305750430552781630537108101673659773989334116220357924237926545614526887749581828775764805404977179167651450657765717604740079922147736402162664475467084122816116653347982536583724468359326627207968251736549265708526073967968796600670444443887914004522302958333441348599687761878074955070558908151450143605689816018800735839335347088642618049949567527972506086343601920379468797162718269119486400991897005932771615276828280230619159013461755391490425036985576931296953233967247952725631064008161090834874743927821358886974732281829159434445618143428554184685890206358343050587744492443975076916833993113922799338083322068198043234220872452834190414032410784618815281403259890469327431736873378789429094208036399239129286047233673499784500902161465228628330204968393167024814194742171724049256026586104421233663402667128119288176135365889398062299994956050331156422272217005280483901798147764570201927458606974880778353675737235236317500800894745749873800208084446909962674152848664319997454812451401405528245611079599332417119244880840560970311502248567312655052084363505187466831017450752851942489671622462140341006891662482188804691625142466040092817708732609606741337961736534974581054204671285256935043733035138001123221626696257061718074456403409385675830395462880725283805409561908986638806124)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51629064364385466565760784255305732091002038413026184180051969,3464721780731350186414343254282852264615605365218898092909022089097222,3464767858876570039980303195971642329549181104254378290066543451877383,13203173734232287590394195747194858656085717004,276876482798828737088073741,6302376030178023623853232701517114998047005752102176993297,22828264259926506106895175885082775251081678733419185468163643217309764493346306568210,3464767863296140060268161522905638096836187019938615233780569586577430,7725143975924664598405772751145457305726338228938995300505686896247081138165694030963732342509348294957871536,769333010381134730427938511340935241255028872965304781,380875801885410213662321406476994584702664067608658298340225296073953786507727,10480733556817856705540182469552834964176766356746073758031888366787776699342687164979144209445330,232516635032945264895223748206599732492433539069008536493002817215161783595477,28383378299919473139950215925516353219155105849363232000269594126709993943,51629064364378158611477555343179466972938889385306955223183832,22067727163798470253404377688846810,6302376021042255689881619275983868265163878245728416739803,51629064364378158745363696960880301874348407361744584937091548,51629064364384735814958462327155581519442164039088542269616605,28383378299920075937876241547041839635497869628963673471578053087830782430,28383378299914652105117126424187341493731954060055580516419731367702868447,3464767858876790773218638621134971497280942247184644351389784159334880,769333010381134727768265466218684089910183116588134881,232516635113839915442689952012408683700942369046123102916873151911864648905186,6302376022870515437198718110498690834465590653822514278883,372367600248345565317444068,51629064364388024193626113335006851210867726673993327600513509,422945295395678317393581806891213411577878145992638066849140224486,3464767858876471960268245763843632736909357784463330137624072967991783,43292821979989135668058061512261958568765750141892062789259336522587222504,10385792173606578578142231270142441,33832327020623619678736363153404394,85080734143377150074437397927974023659,1644441127735943058672994666559974536589804,6302376030909265227699752129351750486618833238919719727597,6302376029447585184407260966162933368156369032371739341294,769333011407137793602023948684203734313560840114319855,6302376030908774584082795101967559623746866380425131241968,6302376029447272924973820700823813129374608485136033165809,769333011496340774396146441250346607404154286138241522,769333010381134733086394502910766987062642993525993971,51629064409290836506272099326443797982648662485831469503918580,2268180606174235228270086074869,10142413167927702076385557813441015,51629064364378158611477550688366264848749055215604203059982840,51629064364378158611477550688366264848748464649564668545577465,51629064364378158611477550688366264848753187286270116124013050,51629064364378158611477550688366264848746250986215034610823675,51629064364378158611477550688366264848746250986215035684565500,51629064364378158611477550688366264848746693762133589207003645,51629064364378158611477550688366264848754072459763077322682878,51629064364378158611477550688366264848754072459763077322945023]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4511194229359030396596087927747147791883203817042882766321240768678224370817462816045151999333194999668829042126007546340429341868112703726083961848026185459159882847136679490517314075178557951748722830812607118771160111521522699345878826007792886785223762031479291019852493590920730569103365940066830885176086026513925715983945872546011483827127611331594240913151407819418986163434754559836909424392467541996034173338486040635960067151468335934518165109711431859645089668928208619547546100570005895103217647716169667089587382757891743639843441951538875409631912887434492113686412990140463684995571862858117604796424397827985276679601625727781594116409812416586114407082647966212737556192481451579864305982232476261550143671793493252883158504248716162790772032568033520391481767542934606657751471798666105957584559192656782577543629562205049557252873546911343713666334265149075042826616753097585475740673232296297651660941751281054420861386796394841943125417379225939115190020170738893454791505342048794032412465413452508535550968639371132499289732742993676411201636506844591249617796110955684429256382823197494400670289157867483759977319976259934717232792268874200754072664546053419115672026279440892298890865103571946483239318419102888340444367385402077594199103479137993199272426146188118737964501259260724640167589094490783678518547271593298286267639745207259224001509857325768278320717203465710808674153411411743464864216028860543670470046892703748925952023902019286153218674681922254725227783651926093715967176335554558312397403646879267989449418148261845563947954637682375106254204693231404770767790041042758344273969518458516393506168554852641026371713881897167836770544550310079858720685619449843912829166251181285033270331368114017839253448669959982112572885566877048369476944904786698249298688924997238351743011542217556096647761321287439345953678474220052178455676414897714563228117097943186587866897208924274271301091664251008580140066715748770300073042813065933652329959266637081432891727693829684775220854376640843006147783171849370923815424029746268289976705655123986823175290610139018688451515312755865201617050477784565661238420908435693093626999864564308675381365000695292047943088606370073976308987864077523392561885126258174592753580182716836538956619998378935938928403357335894662316726877298856850720943933788119403313852761284915161848031297285998271347887358867380506518595284728927029258020512556775044680888848233508478384882947241877812872348053885810313532970201930900423635004051981501820968086574880948969353349645662515542543420030635491038097989941242828224506811049701903611801891371793971459558035123880753895368784496573713197276402764240321083527686762633662016556738095488113680323482612890664444509728691072903368860639020940748170681842755817435673121193960292541742096026538948039075056376909950085650047505368830904521146150257587932750649132426994835269863108037933553232024292647391100615470646906405758697019444533540080697010094776391873159252548919016631683048056775355647322668149075975895489545874535842243029757163562660575970622)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [31585856050772496191592270901567867148466197327646626262327507825472254464,51629064364378158611477550688366264848748464649564668008444418,3666975692027759997950059275929908868056292634827551012478075051323909,1904776274189523591498479906428098033398374558540503306468823069275804813931590152,30039864869091409903206885588417813447117149066438100534379179059184087562,3666975692027759997950059275929908868056292634827551012478077198971403,1279386420509992273625510555365336299337984174407479706791001997898898522868980366818743202323,30039864869091409903206885588417813447117148769327654959725449617552454164,51629064403302333547444844212661590797875260628365606636532254,1198462580961276605716740125340,422945295273006831087164729822323108682992845585397816460106314427,769333010381134727768265466218684089910200709579846545,1904776274189523591498479906428098033398374556544389336259985176743555580705420189,30039864869096231477487387863379775146841598371617582814664923350264230816,1241498963154947534076088156455413757555618,27388664002363938351161531952665684001257841106700080053421895090779534246,3464767859881396794048250407802960150754152424282639731998851660559273,1350389322679137316051125133455151295280076,232516635032932095636044880243612434313139990592683511554976814086644630336474,3464767858876300299813023505200825555356559573173802851845095780824063]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 71525322987211764988471140816944682899754458646180758317046068470964395091760861286438717758244261628588922992277492396861759668582239416653123467846959642068440418323322371339451664843280745972670334834034353869550109669073847153258086533796797217412324155300834731773853697795109109156943661935000401419066350208443743442794040414359254611363050793378798991587885078612240255980140345457832476722182667994440007408571637339802907418692722349625085766442632869977112040946096940679427123602335792760888604569308651970735603428036939372800682166478659526537332765224269683259055905252659373588193392760038133030178509191411318621424828899128267867938053281119384503254677265163941416458165754895294754145705034094567594568377910192714129496655701980251828980949671595037868659382401677494461047488250550744523136464637216271636667077979533048556718214652957759078448171276005734336119293623387371496883263363271510146552689407941093884494309129876484970101442725004961939959772946942287449921485286686927885770524227003083519110578467905855669413224245486742376664990941260989557605517373028712807431695741143618230463615558536517491261408045772792168089849185676087830726647170085294826457781348854240602092441535731476287299125957419275913211631832620974784028669958733205712936254751931383179828252303092170530688837848848904148566908537217451377689598785914266128285566107549718835886608302188176847230545034488120421396717876033480884462596289491186209065023003475828923398665104066111446487234892084380343613962839999515187839933456506331481385842089463765222637977881737289939644515334357648584428370825460612936985472752777086315433236819675369465672490644692287635322280922297858429420281837761840120174558760649114617369355306802950393278489081470464921672822267605492384456943687754286103760134909482067362024199938231010476502517778543017474674579884777584684781073338620127229471115624282723571794482368414603746904405678783743085343270566640647607119838673638514843925449950204385857819027749776853542514497550822122828134797230057573288481034877694813882566185825260054541007945390471480627056149324833888755611770600564810812586386139033516512872644901026507760027112124721549485593928613991512076192476817740251877563516816372323631116979810425018014881547663840193689106118603482074350329529344369417064468488348686704858581610771847229156246226575909319348378767636982915185163335060973777307069062977092143523954834977481393034762117755326265206926382476457548973156225178251972460850153529258778663769344416570480475340883341727938508453577961871547919005388997537148467420484910805643245732510457298535636047122932679909685819443387607768569844347652690484959810133253187150300096644794930350504454895722757605723881800117635725355678480699903598240951636587127843138526211924437876019454679633284239643579410212486955082045876243868530391017365993320804749373007901800525184811167001502737506318073450221596624774)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93912720993790860323274593044272960194114149987602]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 275 s18 13312 (Replay.Compact.unpack 275 13312 48199752904696378688825055039604649922124845733375577300444259729134295029099715319203665964282040879567364979089288964283888686734498993253289288087634817637527365365746552178406514424381473866595508125525724524115330762108618113512500979926046391296204591508534729875672893849390148234816319395617396256987594573873413627787835016346342350958338704380002483066841886107661842607583091389920685570920339563917963891388204996125557555292158905042160570664163828418351719574913250199235113893388457784428901951689552835306171238879705056578499126916862345232541695498421663637242907058655779504950742763266340741825944541257746916199225384508255835291210519267572860169844726695178044163992569204368552027723454866657882507339522611664043352638372435310056978816163075568543529884715603083978081996543082092365460284019117709780706245744395202235684767678763054734351684428939916077177550147716817298180081296750959881651063028641571989834758779422532892350258494027373229188737445094657295888121696138131268990487991066809583025494344424784516993574031265904403523783954379428482866456777644731180242413222766302252351493578314414696020567552258667088551329856364639575981646783139996760089945520581743488778052253179257295633877053497672948622903772884356411915721325856147797645767791772470506471688291674669480207853867863048606387353316505930530540457410111860025163147061743275686010307821958148082762704673816598549214646926248635993610736822358898974637701186328089481238850864)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184078924599740832260184513220534432545866261189832507511267276481363968 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13586
  rw [show get s19 13586 = 238821184078924599740832260184513220534432545866261189832507511267276481363968 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (238821184078924599740832260184513220534432545866261189832507511267276481363968 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=125 ∨ i=126 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184078924599740832260184513220534432545866261189832507511267276481363968 : Nat) < 2^k := lt_of_lt_of_le (show (238821184078924599740832260184513220534432545866261189832507511267276481363968 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184078924599740832260184513220534432545866261189832507511267276481363968 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=125 ∨ i.val=126 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
