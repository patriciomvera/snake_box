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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 84122371432581))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (leaf 1237015)))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (.fork (leaf 48932092846101) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 8043618172539877081226))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 88521223397517)) (.fork (leaf 121506840682637) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (leaf 122606218076311))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 106113677910173))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (leaf 106113677893777))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 55528088969251) (leaf 55528894275619)) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156))) (.fork (.fork (leaf 1368103) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875298467))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 57728185999399) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 97318390292621) (leaf 130304007577771)) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 130304007577765)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577741) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510375) (leaf 97318524510351))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 131404458762415)) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 62125695688721) (leaf 62125695639569)) (.fork (leaf 106114751783085) (leaf 97318524526737))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607889)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 101717107957927))) (.fork (.fork (leaf 101717107859607) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 1548349) (leaf 68723570860085)) (.fork (leaf 68723570860061) (leaf 68723570810909))) (.fork (.fork (leaf 95507501207548606221221916) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))))) (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 103916399599773) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 103915996946589) (leaf 1564735)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691405471) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 1581121) (leaf 141300197744829)) (.fork (leaf 141300197744817) (leaf 141300197744801))))) (.fork (.fork (.fork (.fork (leaf 106115557171377) (leaf 141300197728433)) (.fork (leaf 141300197695665) (leaf 141300197630113))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55530236715013) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907840344261)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5302198343))) (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 114912455614601))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 121510062301387))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 8855446076609906966728) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 8043744303020015894674) (leaf 51133264076821)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (.fork (leaf 119311307530437) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 48934106488855)))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 121510733455517))) (.fork (.fork (leaf 121510330736797) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 140202699612319) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 53332690051161))))) (.fork (.fork (.fork (.fork (leaf 53332690018385) (leaf 70925010329689)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 107598678076773038304280612))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 128108474425509) (leaf 128108474179749))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 57731273252903) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 132506789404901))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150666052579047833768) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (leaf 68727060930661))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 132507057873069) (leaf 130307900350637)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298240007367613317292) (leaf 1957999)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 132507192058031) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419347121)) (.fork (leaf 141303419314353) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204578857179) (leaf 140204578857147))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 68727732019261))) (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969537) (leaf 141304358904001)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 9482770506747171700960)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3260687))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3490065)))) (.fork (.fork (.fork (leaf 3522833) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3440927))) (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3309863) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3326251) (leaf 3408175))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3522863) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3522875)) (.fork (leaf 3326269) (leaf 3350935))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (leaf 3211591))) (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3359067))))) (.fork (.fork (.fork (.fork (leaf 3539291) (leaf 3211615)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3359083) (leaf 3285391))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))))) (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1695755) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 94567664025616)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 102264245534736) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 98967723868206))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 102266661453876) (leaf 12080242740)))) (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236))) (.fork (.fork (leaf 136351522422836) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))))) (.fork (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271)))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 125359358771296) (.fork (leaf 136354475212896) (leaf 136354743648356)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.upC 61 0 [60, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 6 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 5 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,151735020720144,81367350284305,81369497767954,151738241945619,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,59379265671199,59379802542112,332092513292321,340888606314530,340889143185443,464034445496356,393666775060517,464035519238182,85771840229415,94567933251624,94568470122537,367281180872746,376077273894955,499222576205868,376077810765869,499223113076782,21208797231,23356280880,27651248177,19596021810,23354118195,27649085492,55572729910,57720213559,62015180856,53959954489,57720410170,62015377467,62015639612,57718050877,62013018174,160547220000832,230921334984769,477242008440898,512426380529731,442056560644164,459649820430405,512426378563654,398961164933269543421546568,55572861001,58794086474,63089053771,55033827404,58794152013,63089119310,63089512527,63086891088,34536232497912903700562,178141553659987,204529834561620,239718501879893,239714204815446,486040249208919,521224621297752,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,59867893866,64162861164,55570829422,32174977212080062009455,195736424386672,490440443531377,477245765030002,472846644777075,490439904563316,543216462696565,208932176760950,204533591281783,490441517404280,486042931925113,490440978436218,481642737930363,230925091967100,525629111111805,543221297156222,512434432610431,525628574109824,543222907768961,525628572143746,244120844341379,239722258862212,244120305373317,525630184984710,521231599505543,552019000922248,525629646016649,552017925083274,31947657355,33021399180,31410196621,33021464719,31947067536,31946543249,31945494674,33020809363,33020285076,33019236501,26577834134,26576785559,22281818264,66311590041,67385331866,65774129307,65773605020,65772556445,67385397406,66311000223,66310475936,66309427361,67384742050,67384217763,67383169188,60941766821,60940718246,56645750951,302267762492004626020765864,274910391472297,266113224183978,266113223659691,266113222611116,274909317206189,274909316681902,274909315633327,257312835670192,257312834621617,257308539654322,547622564827315,547622564303028,547622563254453,538822176313526,538822175264951,538817880297656,279308438048953,266113761120442,266113760596155,279307900653756,279307900129469,547623101239486,547623100190911,560817239724224,543220758712513,543216463745218,279309511921859,274910928015556,274910927491269,274910926442694,279308972953799,270508584964296,270504289997001,560818314645706,560818313597131,552017925607628,552013630640333,218839483159155665702949072,2317670402008590994683928187091,3723878398533908715133967536341,33946116849130403926232,295012731564574974149791962,2525699939344351588941450088668,218841106616742743149580511,2476109802223759500190707257568,2476109802223759511185823535330,27451673835331179581669,295005647204103767823323368,3367337155829698736959615799529,30506011840789485172599468301488362,311907879299243541086212332,23909610725211147210989,2416152815,4026765553,6174249202,10469216499,36780085493,38390698231,40538181881,44833149179,3490025725,4026896639,7248122113,11543089411,37853958405,38390829319,41612054793,45907022091,129756600832268,116561923903757,116561923379470,129756063437071,129756062912784,402469848453393,411265941475602,398071264547091,398071264022804,411266478346517,402469311058198,402469310533911,411265404080408,411265403556121,391704363136410020340699418,33650536567599693697308,394124871286943072905269533,33945864629959086248222,200133935993119,186939257491744,472847183614241,481643276636450,468448598135075,226526510551332,235322603573541,222127925072166,508035851194663,516831944216872,503637265715497,508035312226602,2525699939344351588937154597164,101210296622,110874169647,257527913381994995692802353,2079954478262363281442927644978,276870726549865660946780468,116241502517,111947714870,111947911479,110876397880,102819729721,3733767402735228284338795843898,461828554846805744978694460,473913975381508598435877181,494455678061052546466844991,22068380863841420033864592079065408,2367220645020199975997378335041,2060145022143449308805405741378,113021456707,102822875460,1911606725867492890238977347910,2337464144601039569515252420935,301056917940763964056211785,3793203039553154290014651683146,291385511383846930658562382,85080409585223917500413821525277937999,278084965896596592349352273,110339330386,102823137619,102286266710,113023684951,102284235096,2436495720376259463441191375193,297423793991242605182685530,28042366043830084112732,229723062631056051436032349,30550979072081988686176,30551231273664879989091,478750269027835068952154468,484784271504135513069195622,102285480296,696981374102783342633197795423551758405994,3819501137640591724,233350577761484685413060973,28485177916388060402030,28485177916386451001715,301051014280030657893831030,28485177916388061876600,308304126367774272855937401,113022505338,27747218134252147839356,28485177916384302305661,3783299521305122794240196153726,8600633083084024076584563507335558,28485177916393698759049,2466236504464184582819367489931,1812554594516146522516192956814,105505984911,470277161668759962972721552,67797605706495997883648211980384342420,301058836672367999631790485,2139382857244862184151906390422,28485214002356463538584,24015571433298488652639064568369561,233350725533615477018628507,3723877189608053071708579172765,461828407236833154376339870,3763492480381354750471275680159,111948763554,28883300220580992939598538756723108,301056475002715806500065702,10304702166201142054406405964435882,25475914766627096899847914416869803,3050424501049752422387882791340,102286004654,3773395998924588214412358717871,19797543375053751772243895710323123,111950074292,4129922732009881355041239863733,102284038582,3773381483992414502928971338167,3525797111177821447951515521467,37634727005355653271996,301050276302176920407773629,114095002046,99062419904,284125610047548079492993474,3723878399419406515654096589251,10385831768338971542009828030419397,308304126367774272855413190,2079960525695456527984223687111,165507466301828424719526007485348647370,302259054529800367040696779,297430878405763610013012428,3050428136091370625695795515853,2466237713242430244858865783246,2436495720376259463441191571919,2466273982050450724810612576720,36749283289814641971667,308303240906033336071000532,37634654943360616010198,114094805463,101209903576,3763492480381408740881655828953,302266581756288516842918362,3733781915305984538622387294683,691534197451538212190534726467527252087262,3525793483219698919142050632159,101212262880,85080896432399607344424866670119424482,29856974740725743986936139547644387,3793203039553154298817187156452,691534861659828491453551531119000725000683,28558900509164714133691707377095148,2357267558304590876233798455789,308312391481982579375968750,301058836456188620449812976,24989077542822864908519858592584177,70456386216624323759461067773664432629,250276129730064859008012791,30506011840789780536712606355067384,372358007887384040822149626,2198811232685478125122112393723,115170382332,461828554846790351815905790,3367340786149004507199608328703]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46081744522941788239163275820742597931437135859044103079766437720515495460658699951953563480335273431657593667568981985581258295033757143121026108107273693536588231042353759330169482166370111719196680105343796837706344400195482200434921654773801276452710690024457177060023867636757296353088244301671962895017631168169225618971804094319226066318422878483758489934938872085150472056485773005448913900211365143541772209070643610988103320639116441493195507622451160283500418902925976244376263437532745735418205167026785305900125151288113242322726269639001426662566366516392866778722838812904111196362594650690120214907724263780379758368511459194492319679389104992306220997181544082106745970496501735242488072355908718686923767370710655233916019133734524277559458095796795965836002382283276832972421015224038927545008744359760487876666968321913283464450980434720149553838680710177897852469162651047534556145050508919890814684026177763861916032892926440705247423778881316462183377465008979721228941819060678979302510000818119243806561310328908489025969109399721267500252609681494083744474160098109269012502327350677564624648724896972068568540751902629133567193495037153163688077561949398291246420297985402570134191098466073969512888210281290822134272364162808329764021392851458311922679196711846855736884602618291718120644288387304039545977244367725694960370149169718936923374487458162580647950072871438275427593285115442767851021482773933874111636182659508712329972290039742184120173363633508404706064482998792411009212774692972781857306250619742219044166052886573080944862893253513745285745804415900906205201860175055856567347085873573163216041558124986292088307363966389332216600314599663536871398222097418554906799982987116610450546135529952291861212587118885115125150505018481076191796917136224572838691905545700483881531829717675849185732402497651979969429074073454059853253839705392021447399103180654941044467219105019190977347815882460816191324042941880103577283209952154826668557561411151826658920596438721290497165880634854191841598940170174281416981266570226202432819327548304360968385990819537521524012465644977933743302148948539694182699611228414884969605724219405149446728680100372411682906473736897408412568858558973970002283286138390531329681679128072632634488250458239482684451474894516970670374791691396263886165474180643139581560940022139567616257090410561399606512436922262926009984237656840849951332170807027730151622429277558466600843080889353695926878946560116195845739377919231540131238016777409577002825480481374597878823469691989109994696790924402783553837349404888103951883610430110029572873160662771773787465939066696770040784919544132246296816728741892413502008122989004140683476041198314481185773686494501954149372124126805058738179659743904193124955076686844071222708251486570831806814277119889579541351371108503020300399289001119076289931679289463832285481280516289405279154221785316011640228165412752922223807014493516740495978531576717744913963804457668835578557604868421000354497072730460341154556746438558355934855621453004284148140199888765079910700559162743707054606178882186353302554270242722159500498562476640547745236477753966071946883539353319172139405667570215141526833142037191822360541027108328965290062099020815755738153347756658599841544134502963701024612545606135780583676834849674683336684897959050254353021580731092144360056059840566019926133347541787862135003418106001750255348948008857879516148038668523071579327389712494712736281824108129941212092365176801499900289001540323089286337366899445807861320894747485223674993954288616235612087788469374164554263427475523030405997899226932034157676060973462110174906715961351813343284460233656869687953192484484234099013366709732614533520493528296761966892703196486097389882061272260377682307376884645847774988524974319702160096891311176786891320687607072638906323839554600460391741991820306542481088163678797365595814806330127078360359918640109004961133993294998883602921322690437311218048851142326671806012173573865794670518812908222662081165809953246625956737187489538415603159125516671036399860858954630664477641607923916783694555668642732531810369268637489810129699910665506094621942166639965735694723396753792400601683177615052051493856378437137841010724145857403135624956449327207198023804142276656047226275865165331802114655136881586907119618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24177890131257704209623073411109377,33060294639880435110402,30992789678531565930422283925426691,3783298311641415349487571767812,30992789678531565876414272769593861,30992789678531565930457468298039814,30830530399284500837729454481379847,1938453072505124126963317885601132298506761,101210493450,30506011840789780536677421177147916,30551285380632888611341,2436528362258832773967503987215,479948568225676996370371089,250273620792726850219020821,31289407204406810546714,70457359891139638563532955323616924189,115168023070,116242682400,3773381483992360453135567295011,2179031998088632935745348997668,23204007592447390939370031166296613,1911609144309572047242594652710,1911609144309554032844085170727,30551285376234841641513,2832560357779561272978568679980,1938453072505124126963317885607733932200493,28558900509164714169720504127623747,308312981777792938081489492,1911609144309572047243131654743,30506011848043778176258150432543325,461828407164757958756635237,250276129856198639027950184,30506576349910618165313542997447472,30506962682709048025230721529189170,302259497341767518455141179,27499577300298542405938726364804923470784420881551993218761624698316165984,422944894028966180260815549740036555770544722877249797324073636783,301058836672297609680688048,3733752895034952956850416653233,30506011848043778176258149627237298,22717170333583424789525594194351027,3783299521304960605267365434293,2416735828444972180940004955062,19797899912666431536179420566295479,114097165240,4209150892753042071183292896185,31073919316944844212372974356173755,29856974740725743986936139279012797,3733780710070000138491606799294,37635771961429442106304,2047375332365407694500056957029573159162818,253228318989209752806616308309103350728,4129916686052365480618986968011,2416716485631858346873209000908,30551285376239678165966,30551285376239673938895,1257898213499594034883698889682,195868859424670205243167699,3723877189608053071699988222972,16795746757340377300407943035229182,33060294639880435110911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 717769658796885979794355251277586330465041589118979179699710157760777891590300960423740475297919629062141858007957343076664221480122342627162109279869203038547050160893467624733951240304243864873856075653339622822066258701734986153132055839097873722164586989966023829381350388976584567425472447378960896311360770991902378509794426778861704180083825482158240578183475336524711485482140977312225637190288155966320200647962662125778958005566065212828393865493568044726997032037180342500097461053589508506059141803207442400784905178308286731722988019969902516866168002118902022221520763354247193802427902953356012011171167407511472196797541153548204024536512349528029366849299614328795091155151541079185460644039094963618662654903294582065845039258453331709253371147495897932631605546467170798414554711989099749852505094700345981857675397083160953249492866258346804705156212896395731239482802964317557526947552342284402727377287825467529865516122421545367853777853812872550387145852110269506020003693868128484933832009639224819360142581434820504599506312491813742610141139272221133746132008523382931182123269424820186172855514348186091957067847988400182943055356953289092296732069435376307014106204512449356244325544228193517967728690437686120387861178215573686692305283970437200043341854843314666277767726669064840680696732155919859476378242047706987044029804846609685795322049003705573616776752812410807343080724911607543889605030578898831545094450930256693595241995183590549016318560167581671627644031152420421872117124609029585999730531621573020390173308254532212259561195310118470557125032369474901059919498645184543688311880630101323619573810034020697473322458907675367227679419456477417717076352310256734587902812848507304972756592427453672529921702910366326039956893615120080969799877554565128297548141393915356581417721419935472912494737119775395362645358739259292687478950335742336907268978458094974473990394710736359014475528312054433376426159632277542777104535253099010620369298961394777983404062065848240095316208329356173142813547173915611669007194237542630706236109751561379456116577436846691418949948365073282175441411348023512370033336772484008067836075413067860088175730360739866650636043146500686846235601862113370280617027013672803649081153987821707178026470784408976850764243811485748063405594760917745257733150653965876219663331688646378594770658336413789314640327791477859858867624058956968194725925703244348339519869291551291278024351970106913071153585297916977468613661038102711405723031017897018530357286736800438586843937162565480702126726491098037227944357420792908062464274635897070958873602129673852971669627748182615756529587928171622490118127999279656575197547850840262140425384822305185296452944277314803631106294454958349977872072195843699405700718383778367979256709666522463948559846495301988009328001911490708503043493479883453157254388823555775274403554485889106648581962571184784542957208922559649821293495012312166654881404389828197776170320255381933448160215922)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3733781919733707576651456386051,3723878398533908723922275439633,3723878398533908688737902826515,116242879508,1911606725867618993227567109151,1911609144309554043844301952062,3733780710070000138483015849166,29856974740725743914825768682165505,3763492480676610742045980366213,2466271564641623431916009690502,13470989573612521290281505942024016437256328585,22068380834827200363113491885987215,28558900509164714133691705498047923,2416716485631858351272060949983,2436495720376259463445486867936,3773381488715303467134850045412,769333010381210957665812788911498803452467359562110438,696981374102783336583550534367036677166567,5709671416650001142840271284790201343992960489,28558900509164714133691707108660714,257528946796050270118352363,30506011840789780536692826153063916,1911609144309572047242594391533,85080734083956028483959120700346537455,28883270503974387380156560709916146,2337507665930509660763399034355,3783299521305122734857977959924,2080014525801965732134944946546010033034742,162184964378319173067663356096038966775,113021064696,3763492480381408776077034001913,301050571450086497807177210,36749337333016075900413,27747218134218052376063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5384295317349761468137641296864873350350206956089350025800023961733425945497135319466264055461529205390899892017357162420152621770539293523902431066267903207766111190397702892581973297730672466713962038170987571058656000927367451312061646485615731276934746347719165182674441638304035062078138517453769272421826555296690252560391322938250461380680237168986472756372833073075925258699650033724463712081954630120600503985333055410185140855993944409560852825458240567825311138855941485186364984334563671863744607878033184126115618083963134986387942209374200033270958048401844362495626209850926563103520719070283614498837315019568839262958775583972765159261422306019154416078956993325008403846599139042594909232604684883345164454415391925922951464058183753131070942216488395473210818647408675903069816083083110109683506380673965884218324692524435075053861635141769756802239165504800454135363892854752509949735595472817378943338286100021476601305983687523247133732201367015553488646973868297882894708790559575541279920248023391953899498442056163056374789378505267623021916170879580299934673228316713839764248829932623134586222923391134261014632580007888547504656657084128615705054208527430620815581836342990476150217394966230564741971308256791490074552544072464589052850695988355209280179732938759312838914529042443620216767068753484740695451678607506077735921580641908428083107661474349688529731839975712158480911585660957766707463698293973214427576214973910877280455457606306622724005408900900901251988658480903262581350692775565773634121794145123638384984819278701489562054689996591105970348040960097736666920059034441516638131991865466502230844683604809842243385523161915904129648349818963871997581370940606865986495910172262259269020575426190737413940526725097367423242773190307387502008140538897840098836462352635662132326910895776858397698816810956091533867572016343663736551456391301432003816951148829023759549733222709920647924800982024640103091815159464622953153487950953751911779790039097281448458470804133535245828323199326428936738751999033694899536777717282979081137658861515882742218713639768662115702876787245120413635983083851189604155296281084476982475155924838118199148248283117389219554789782621882497973098783774202405041895494846111700263939126478935150950353059201136595458634765099864527969692904115054839818559955929143373378508940276566461009394038853099066314504757037758879177233087570206511926755238663218382712173731590280264433746380913739509245761794818157949994769159746457622682034692936011616785710489232755112555320631662669034812144073593634393052442385114353406645597243539032772252554999848809249583670129424695083422388183638940448655506003443019220969684791662804882877061982664976995553507011363377702047178944933350569097487510217229579225726182171793971271045005015513835724335022990911752138806202271287373205121494814351166266282495643637540802421003292635197932289798213357881502398908329904121)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [114094020096,113020540417,110873253378,302259497341767517918795267,2476107384224474260752938898948,24015403004543193405155310282774028,3723878399419406482655862363661,372366714822651027402135055,116241765904,85080896313544063617944993504364598802,232516635329539237646994266412025649378754051802425523096367195036538184701461,34831632655246777521687,3050424501049698372594478257689,3773395996563080669823899801114,111949288987,2466271563903663596975080740380,2416744296976998214634350712349,2416744296976998197031158060574,23204334447303388507430738125690402,70456386216624325530816945786311743014,9317956058027188911068416241286539404453251273538647954986,32470161148251430589996,454574999821002989960435247,275660471844029208750069298,275668146031837441188992564,3783299521304906568672933287477,696981374102783361978372380764608531011127,2179007819572186580172700784200,116241962595,696978714916565619247766071640161929795179,277154422952952319776017004200585205361,250569863037254002317940862994978313842,114096772723,696981374021574484519590694426090201552538,51629064409286815994057890855640008004130492945347445572015801,2436495720376259463439580763834,19959772940113096557003625862895292,23909826915584906827454,297423793991242611088889535,33649779844097590302403,36601258895891119216325,163513542920994511764422228051204249286,23909718829193849738952,2476109802223759500190170060489,15879981794533840368576798089640575428566062795,34684040540910610683597,232516856266300529642625570765394044314859096346253884676164950718704541538000,33059484033738884519634,2476113429001218344082526770904,128623608018520217049522870617087259285180235355871,16772098722737419833344466591986353492928370400,23909772878986988361441,32321614270791040505571,3783299521305050712447506159337,102822352619,3793203037191682791817545258732,3773395996563116707419159271149,32026394321216353146607,459410703171527897864083185,295012731564574974148908787,30506011840789780536690616122513140,304684728561435151883966197,33060384698677232178935,276872497779647279658538746,1911606726310358863196350617340,15659872394787220599591808007345920,15603942084883814400723147389931148459642766957375910896611370264007375285167819364100,304684728561435138729613061,3464767863898889039234887489894037921213157147926490871124826673944326,256320758431814621812233991,3464771155510850692434175026620356682111725456910004862778653434746633,3464767862091304448737712913463808826792191964243299069458479821657866,422945295420198246412365423053702081100374795817549247706792498955,422945295665397531124209037807269654852525745161040024734960752396,422945295273075682796012897158586061008986869678577389075629905677,3464767862292024569730194107836805479137843017882377991176739869726478,3464767863898962613989184383378767571479005620404580984959532705027855,422945697694147744833908811849564630807111469381123169526431913744,3464767860082264043594313485738320412302060090601281709127859195647761,232516635369959408780522887479904356090956400757755100949268542948646673749778,3464767863898889039234888381978301011247866987020339123623797758138132,3763492480381408751883483223830,32174472690159508330263,34535655966782998517528,33945143970446965806873,34535439789602838222618,27451890065298370402075,29517817271173190391580,31583672463447323907869,29517817253581004347166,28485177916388061615903,31436639013189729228576,308303831273912288226481955,302259202175839138057459492,340930363327552033328273189,336094070185633119124133670,324003336069812544786798375,355439244482743809409619752,423138205676134613663029033,308303831273901293110204202,308303831273901288814712619,282918750245189330402219820,257528946796054668970465069,301051014243997462827767598,297422908529495076428683055,297423793973223807016081201,1257898213499503969488221247282,1267801729533547841065361479475,3723878398533908715125376587572,3723878398533908730530352502581,30911660032861337989466484223645494,35049271596843900279592537636476727,696981374102595161235098419262847787505464,454574852247050402700891962,493256788495342665231177531,493257378863210619048630076,4278468278593876283036271449917,4090301392622498481251604567871,4090301394983969988251246466881,115167762242,115168220995,4248735956100614165207198209861,113023031110,105503954759,475112864947218479671547721,475123491568991181428037451,107651503949,489630601404366731524511567,109799380816,109799249745,109799905106,109800494931,422945295518277962489462353281127454026837089473824665287192254292,422945295518277962489462353281127454026827418067267748253794604885,422945295518277962489462353281127454026810493105793143445348718422,422945295518277962489462353281127454086260629211162147740699629399,422945295518277962489462353281127454026803239255511225975422949208,422945295518277962489462353281127454026820164512350060478746367833,422945295518277962489462353281127454026822582363989289737095780186,422945295518277962489462353281127697524693474602622446103680030555,422945295518277962489462353281127454026803239255511225975422818140,422945295518277962489462353281127454026803239255511302942043182941,3464767860885733068713675598095339627102468699686162482511220449777505,3464767860885733068713675598079004079648269976066111145630711015577442,422945295518277962489462353281127778654331889209304141892685174627,30255578934535570724708,34682797512225863112549,4863988760683452264,51629064364378158611510225108941117136473531530972158382872427,51629064364378158611477551355495469735222990688379028718786414,51629064364378158611510225108859858752294839169727779868809073,454574852247070182097590131,1257898213499720155471990953845,276876482852898319552911222,295012731564541987458783095,19797969280834683930549271726266232,3464767858876300290830268531467092685646050164038393569541078010599292,422945295420198246412365423053702081199437804254230806169740679041,3464767858876766199409533672900919919519727522933301545665509037741955,2416735833167861145145346496388,3464767860885733026805481255415745267421539199329776111288677305718665,20447046011897116604632826269276043,308312981777792936201656204,1904776275294220920718928970105996909244001346972546111223977051356007525243164557,37192960029468036306831,232516635167751580852421044710614728892301484256967721472850266478066363832209,295011698492852656843921299,460619628919076135833966484,696981374102832883205835612903788915726231,302267467019816075650635673,2179007819572222628763344967578,2416739461273719753907621894045,229723062631075843718977438,1881891329073773311748234581919,232516635194727982966879407630450773353659741117528864949831960905014352058273,422945295272985875345402561114309965110711465041752371585308989349,2476109802223759500195002423206,308312391481982578569746343,232516635167751580048608710653429556931262517607145231281452306625422159026089,2476167837747515523384649095082,2436525944407211570107343935403,3733781919438559667073521162156,2416744296976998106865030305709,264782796933714012697237423,455783778066684812883105712,1904776277061378090712806244967412944464134588065729060859074360490484651663857586,2179001772729533281170834888627,85080896313483610685307660605617280950,282914765478284221047969719,85080734133502651064185549435918653396,67134046473138351511050577483606923222,85080409565402373451361176314947868645,2179022327420179975438831589351,279811905220486822755186768686405523433,696978715322273223973710376501422668945387,102285613036,1904776274189887567237951853193503946994817057938404021174474416642437845500598253,3723878398533656513547049146350,277153449228916991009379161167478527984,16770857370669050256152377948602193532389824499,85080896402689043596913945956034844662,2416720116099134432634810800119,31583672470044662274040,29856974723800044570495395517995001,4159633292952730481638818846714,244588337076039802588686110220977739771,422945295273075683892139125156763249661750494215789653817579313148,392916535835196397548017661,232516635032941968663315238714437964736653142955945576812003139462682979375103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8903794361953305312390428588853443016588853312427144920365551843147238290974003218511245958292980808511503661616410350196284553700985377699899947540695805110718343913895345110267166109595993629177664247063752195875134967909522477790404392188956122992230129171336462825684885209140527010017621788679086843161191942196984264694853287376003921652316141079744049413698229315292946798070582202985919033340690522206949628990742586742640930420103954245242225940133969007278454569921097384864493597996690552381565795777982514238751600621582384060846860967792990534236574888539982799060555452862352485147478623788854473790300382315798159512796332330914483995401884963994223482007838740733025722120043932186844586645252056660853579149932207667020651133348317196943586687128941112798417311185895016122780633427192541944447213530447838424597894921811561693644078061643111674527168185176204589433684778619156698678844375666239989701996454855559097915060152295996480179809503883298104127053140233508672264852385574022582957525529664791168985061156330958860098724103239376869835757866207756916657046153744273714579707479985748672455645449635902693530352652249389488028703039256787821525966209347301482874428230317803892287832201259369817707739277070826769964871218255149441345096465770779531909987758022978144994957022107536965437040867954272552979263567150510635997620445853465786931202082391654966849966572978352373958057400519459785145296575265384167132867134848030710654538033975999846633883477568330772352804022730923586017860041848453046818114441680573801071346511920342243445570762127183823247789689499927226571894786378273702445718494165749956586221732151917141551388806537433286191869851523126782588383320021064751521717693900304591490997956693174161936771186726840824811084935942884109488376744201223748623951518975857569201716708361666597863336005392981854356117011035246233945237616088518862782870062368563912490443841004511685937297606664402888580508129716262477423432268386638672664988027816313353636015704133063976452512139209054856561071294306470774335964446266668312513942634457375660888227337085519240855165968019445180900922409695108752477706203492181512376891335493461592400366270325249204161894244402943736272679143493368043622037292575804648995902872866277545912236278722156055811256059446989760152556247590408448400536449090271807009608969405606886879603141070026102754860637102576307187593650924386772212390003001653366426283592116681500452863096300760837753965360288341740025129897225543700769840382062377395479398403922260200061657817658938710224304908598387610784616338160801570176891706677055614924156522912584711797979343166202271274205790873362090161999693617340242054320141064810325888443874577523009776139616370291667998464669988144692042024081602390247258370283958353978923954080792454298466258917336442930080997087216033950043656710346898698409011592651969908734512640142102954961742345316830037201980961150831993129950424905261920982663842683070410781941855262303376021533621010235438167883567905020556852065167716400024225447301883254378955656030129708145231452659583459311858614725196808472852907588108018210541764394817597878857686933070982949640028617016438239370228221767570039272035498045824016057775303339311898179458681604353815893381676345334447317116419063618803987721234773481294396288838439639039991934276407729610319582014753535292060391967943430375720949252164403717618909166298899810633658798775551640319739804378171402202861312415924458430774035244719030367717471899499804905381390332641246260413412907229041695698293565289168829481603356063454599986803804099785030086510932609801221635371210840346040193957365390)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422945295272985875345759432931170717014845024382332198504990283779,277153449228916991009307096971806906376,34535493832798366832649,36306615475246240864267,82955769868,275660470546840765208893453,422945295518277963585588581279304642679600714011036930029141661710,10304672454428764718536550725425167,10304672454427731070294098092791824,4209129124560900398920000542737,1257893376615039338133994117138,3060328028448395935792596391956,2337458098201018016701543389205,3109858921414632362678089488406,232516635194711526715759350448096572012837630410047360288578885387617477892121,19148892559436573398894741836929050,357857391305911442713319452,4040787420632753455921579235358,2287986436843855914930518726687,232516635032945259672601541584668071853942776364558578895198078907825373091872,3733781917667456045622029195297,696982703330828670540887690939094567000099,287759176754980183470413861,422945295273075682795076211405099046212206426388392727993069639720,22068380863841420033864592078936106,696982703249649489134464017534816590239787,37045314008291889780781,29856974723800044570495395249559598,2337507670653596706381431478322,295010370201160965587343411,20365995605281247586097345128962104,276876482852898336196401209,28383378337769895220923575832352615702426222396369970579119958978509183035,20122596786517113258000764537804870,27452052210267646138441,36455018197933184129099,1904776275515184686393246330868381599236560458582617671100401218762850707552114765,422945295518277957373715951773450919119539634517984828402234071118,51629064433232059132363183225229982919436946451930266685708368,34831632655242214119506,2179001774795568621825156585556,29518339723916216670293,286547741313379242513242204,85080409585228759254296400410623383649,516713542176878468666013457419403722997683510306693115406431950958,696981374102832883206426034821534257518703,13955308070362652726132898336479344,3109856503562993133419739551857,308303683537808117436684402,10225193418219527299371861103900852836386578946086748231814,28042438110221288937608,227305653569578170133059721,227305653569584767202826378,28383378321313443454305186593055025553399201699950029332409222732761569420,295009779833293012843763853,285334978570979689565919375,31731534681601819613328,14118221077468883868728607644391569,85080734113695610434880810926968805524,85080734133492979066594167933251491994,28383378321314447913200459798065313834356231474871312835424357287359453339,696978714916545798906591495885681783773342,264782796933714014039349408,85080896402689043596751803175309973665,2357271185524969736273956116642,736385646435851453441022134830014390995975022057887913,3060342538067312797528396535978,85080734113695610434880810926969329836,259947093583189105867266222,461828554846816746537982128,2357324384901914691888170342579,123626479682905264308842688850356738229,94766930102,3050424501049752422387882268855,51629064364378158611477553349418721796775492405333997653366968,2693894148418124077380078540987,2129514395926921905593511450812,30506001937269466199600823354562749,301058541308287839143499967,422945697694147744834042616320755814545960683690759059695467796672,232516856266274196547266916391639145451992851427822989501287441571904438442179,34093618750726335109317,3464767858876300290832460783923089040023355691287467994083756048947399,102820190408,3793161928547610526922280999113,461828407020607583086942410,3050424501049698372587767830733,18243686561005654557808087485114705637470836946,24989077562165678022353925388409043,37634727000958949562581,3423140386208717015,24989127097901136785827552086333656,10142403264407387126731452154419417,85080571794990405781694210867874371806,1911609144161998110052523809010,261155133526676654541412596,222466703393909317098969334,233349840089919731243096311,3464771155510850692434174758842627598394528876284772758197822658222328,23204334450932379557535878146889978,493260478438632557954406652,27599482034482358163709,2416716488878863553430177356031,696982703330798934589699265315005591984384,3525804365175551058874964515077,1904776275515076785715074401660566406582196320947857817962319496926232823012301064,10142413177601617588666006243121420,36602447773617727248654,275661652219459536560625935,24352620850743750105360,28485195987994196285713,51629064364378158611493891555247762635100647745118212719941950,2337507670653596803153755773247,3050435381382074904257051629888,36749337333015270103361,36749391391605303515458,422945697694147744833730291546453743354213520167576719974313793859,3464767858876300290828076011374930030319615889453310029212494587009349,10304702164991035805212681543063884,1904776276950936669190020204546358675921238136684403326112987744334430215458822477,1904776276950909686204682068133215392816404750792618033337419480728272883284220238,1904776276950936651088867325034134255616197414733248411004911819260915964760594768,3050387024349290319090063022417,297423794045288006176938322,2466271568626570575564973414739,302264220284781517201021268,127827372120326743605339979249502278481875161281782637321663084984964407988835769086417239,28383378341060301733799398104066335895126196896881418972358976414384691544,35049241881443712377145271124760921,30830500685096632955841576960923994,36159095574643086367070,295005647204103770776639839,28383378299919673909096094091110992452275593975900336121965125359149291873,696981373615926269470767868599715203160420,33797732162838648166761,3723878398533872664338930375019,459410703171492704633395565,2327604145616478826740408555887,264782501767774641478080881,2268154009510857614275298367859,24015373314535170207209913720805749,3723878398533818623342425708918,2416692306525116194132773706103,34387757689040325974392,3723878398533602450560311925113,2525695103493445145635467237754,1904776276950909696078713895490611608181191886690527708486942894268900858557405563,1260165177169609706096111527340017896493736958324054397,2436499348039234091454317664638,10385851600772502340019491095222658,3464767862091304448735519278307157008954139064122360007482204732299652,4090301392622498481252409874823,37634835091749663349133,10883814573794600609773286360042929405946894740,45677323562220431382320058271890768614548440291756,4732906017116295453596072909361359197401409606426215356878,422945295272985875345803996309943089011826865474801730738541861328,3050424500459348492647939054034,8386082106241005575766353622873513864410601949,5575845161403293275908102450942037030537992686,33797822254624552360432,276871759909884328860097009,276871759909884331276016114,3464767859881396716217076436560311839620974048550139873185442865388021,295005647150023189973277175,1047161830891613794132008887020857379884203189863943994840949632348259286737936694476509846015]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 161237019872381407397091714525620892150742223387699113053558320204628235530695304168779602669806827757772578397106677103277092517691259177091935300642831016518250717067559994896093192899239843520459342211408346487357112860468780053032478516838137896630683755015790390004827839536483973992343871482715436399507648862220896850282132818187270962958583916310371818126044368992866812215557815552649808009333264231513835820442176090228354255482729629585326101094587447661847876960602910186529835847630283554863610081625185789619275834386773067810634634267408823193607186068968915489500032191616601047466599719900003643262663487238419757531543845305140405523204110154586605272657542397909268444151352446443947370325041908477125837600682212520572511684621662808675899432199248641253227352521962102654083852040128502662942839317278676581623645048832477872221717629505352603715601867154626476353942655437766497723019534008697409364219850621661025427952297168247397609560940316581776636622414118252678771854830321388467256525184578496007644250464422936881474909103923613532776503734270618634340952074565822366689621489629291034709289178863477759548299595791920733524641960254774462404047501706216589396200559603895746231650619879944465265879385009681174819901218821223418221416582947570362350590624578233502966743716239525749104515566106559499474679713957886035564106399441619046738239079821365349948867510369369786430558171374843543830041755237835514801834326459476238758588775338246784154867506366770722449960436815403515708992200888122896149041092111739632290476434194259720954026514672282328068674286630629036333421586130173975703650231438664347095265256603300887606586801562550864980932478405158052313887284908371747070635237320074671249051151219866961431883623999536497039865491537197383822864272167847015757603899680925193051854162278999736471765716222478700223364950420977671207118441163076965994196071666718645652069678077095199605403836014076535051607143246275818634751530467370134367695601652082716088309367422758970772005163215150550903926667815814383477277052009595726524864670436090346454052034844808428173688804691065141472622530229906830740946029272795236508443957122108522931860106251066506587910621466456351257458070333031179285235486108541993266834901064074642645455013157906390599485345306069813144298631249859298008755384632103468717338154095914519244838771116613716748198220180168161351158137285989266348022391844921506378695305981539341927179458122242391286317569150132426624629421420820082099436835929328917352671040523584428889659241782167277457605049929121320565121998417278830058913287153202250356235890011912334874426092033682167834763832865248329832212081093242893348096669861984943619172939758610434377233221099759724313255054035474351360838117305280064845458521889181311956930684567169873035429134690302767364612647007135991031891495407295667816190123497784147184829001679821830658455767689010686359570495626209419125224915201468193724010564903548223255807307317618771631945128906659910037135863299402747795897718374734657444421209035835192951414117460272604050187536575775192572651371316147767006046672820343135506916600584484627710022769223698964707386321969208292475704603311751775622860217365496623349707027738795315224319799943800319032924189477843798672744406148809319993086009245669417170715322346635944792148489078737316688762778534519457694766079088705931234321208580537474741894575018855647683895732015354351213452)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422945295861556961450678330710185675766890493509632463417308912151,37634727000954654071324,20284826335851861729320266833140253,85080734083975374691255843334925359646,22717170333583424771511195684870688,308303831273912283930991139,3882326258719940343936451811877,5709682301696517132684382637595283649372756525,37192960029470452226607,422945295665442433934648274170008614201915250205123336600988981818,33945143977044304173627,3060255481682175350000681491004,3297028587833334334,3549205980934085183,51629064364378158611537447698213414967785029263769762329303616,35126834603619243170369,3464767858876300290828076011374924048387986665258848553601778299738690,27156868263103848159811,28383378336125395220580354786624110436157295585520824315539692947189832261,276876482798848542256011846,3464767863497301662710397440472724762523009145433063042235325020936775,233350725605710460357810760,287752830210208947914611273,276872497851709278186281547,459410703171527889005484622,297424236767143568129858127,243019918301084286475344470,2951402603913293970901254085207,3525789856442185959491767671384,2446459694656197445091262077529,3050430545678850488933465332314,1257893376615922043660958734943,3723877189607999037300553325152,3783298311641415384663353432673,232516635369970928317005705669750609022468063185036275712249897624933114354274,3763488853161210071018967538275,422945295395678310084913927039867617437676451299289208664985213540,10385792154261403704605976006793830,10385831803404904617226887637539431,29856964834787577992600490628913768,10385792185696870026159227760056937,33832128924828120053757393903426154,10385831800987052239343518724266603,10385831800987052239343518724790892,15091123008167146522075523541244525,10385792185695836269885367168309871,83086567492511346599498405828904491641,85080896402689045958097187395152943738,85080734143412215417198796830121138811,80427462463825733600299865420486711932,232516635369987384166121499637955841750024098478179737670464971088791975795325,15603927260782073086164858646174015428500426465838385768114874859339642254536404671102,1328590646215161207247715620122427906005631,1023691663359497750948041213714282748484224,1248192555934793988723529972610682611881254232887859841,28485141944798668987020,696982703573979861394791368157268372232851,1904776276950909686204681896484730234521360888968093839993667565566156353412831892,15603927260781852230281761348132817517409361242435657504500476089360677738694527195799,226095842306254599969643160,15603927260781852189836903829202457116182617716762363309827945096072848555564042853017,1677068371670753600593998911891938563758752,2337514925536680037839022496419,1904778086533533930604865889125033176460822333799269880124346628013586916415150757,28485195987986680093350,1911609143571648241102979340967,229719520423813146037164712,279289906552890390252821161,461828554846755163417287340,3773395998924552176819246733997,146890079366030557442249367263327885998,1677063050133350916569641457095297316723375,29517817299764519410352,3464771155510850692435271152848354859300378220534542075043395384154801,430393531643407235837729460,2179039255333403841418693581494,19797890041790804217986280237177529,265991427046897935565855419,1267796893830737750308275657404,3464767858876937838910110786290197676757560571131169173007602596223678,232516635194727982966879407630450773353661735365210348477931857263346570271424,296213834703536110908840642,28383378316375925298869503963700298836377326741514316573090161010001877700,1065605694123323202886403400936096342299163153603369672,31288920899224704031435,5709682307679584606559359943966736360336399053,1822466577016127052733388954318,3464767858876790719338188106996481305628012408238582821327956478302928,308304569071606643158719185,15659882301934459951446084327217874,268410017024282097609382613,265992165457110434103040727,299849025319003227543575256,83085918465290621703733542857626163930,422945295665397535508936957251963715694995600492615567317818186459,232516635248631417237649303433066516996453327847546873611514646460789517753054,3109892780634776616443053677279,308308849382854663074552544,2436525943521749829174854392545,85080409585238430070431362307766983398,3733781917667456036819493722855,232516635369970928718813776520459740573159786927630141183614345548496136084200,631635859755516942799583328910709858900713,37634727007558166059754,270826097595949486737201900,28383378316375924955590502809919682200110931164298279597521168593061190382,3464767858876300290829172405239094509187732512035583766554265286646511,32322569069099636366065,3464767858876300302806178457002985545507386818093098032000675129629426,1904776276950720956698756901998671336874479600205413873237348804083611476761549555,275668145167014355499391733,33832128924828120053757395245603574,2003702221067931203592958769146750083537655,20203696714369596246749858442812154,308312981777786339131890427,227305653569578170133158652,232516635369987383965278764041543553525586117203430733539192383696036095630078,3793203037191682791815397776127,3050356800613450073411470662401,3050424501049698372592063322883,257529684737870812538510085,3464772801015015557079800077455466401100459665954859071099413716048687,276871759909884336914471728,301050276284162521898818353,422945295272985875345224122482290533161346507131425806284302424882,422945295272985876807394842066157594497766557729248027647708338995,232516966694242078291646169724046093136921437689809284277016226679158539066166,77050190647,85080734143383198392956350007671036728,15603927260781852189836903829300545816475476323421164365370837631711523458971050744756,2476107384224474260752938998718,127827554267771089624703543425874242812086662217841910857325994080341446578076446870510529,422945295886076883162132166180412613253956290921513473774390189015,232516966694242075278490217165785405723395557379918604465496887924593010187230,3464767862090936527072822645365232773892602007391560009154167799389176,10304702164988673757277914946903033,15603927253542637514407262172056594010341578084663599799457364433363763421740437707775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 841452999998849899626023866097152089802696274446286670416913536613773038603019219440177014469563970434763118153116579593209211302609901259738979991733575003471036964302390866072219808072638834084361130841386270531856049691174444345769453640846238438105640235149268575256296114280716210763937498028765164199091548745411803518531857428799386323166291316295834611430378722694088164642342195444590370945957262998773677058807765894903142736932977642126049566414621031391855695733512701145351793580902560203138907504762592310033691031640344617552000854039312561530138384778564433595634551004664988409598224802280224252296069199566738101347496563837496955695027490951617469499798321207161366086042693246652819800645471477884413764060657696780532034528944637340135621941141419461686269348813643876581859534804064566330460360816096576101173316582564501964665704966925170029505221992533851465532000776571036146452880416297378968206332311825067580506709144674719964074351421384212414647964505304888287194189626016572570342108637467435920900039393472243523883355307104115318818806164412280245281941340655524549853178614468585216440632968990300998396099536321531910829186149686923828773795294321532721463023108485792920612813412331095438562477548948789826787965250695699121154416870929953654739933158903294520418610585627178424204135668598442068724117718164161639116435523625198243044921356351556210176028172293776411587420004148028557314269511054748738306090212997975749284895725452869560953879580352189662510242326837408662634083534428346994301599554167402221249641699612564423590920537076313216436392483580529007267906834522712995549181403338523680524563081534340339457903834032639549214080385606049378623568434336201721983483619717553969359563705816344853330277127289241653162668132703552572536643412797980602228063193681562393814781055248967025949529573317835690776099729365060957694636038422118433188651781033539897982350756946861446211888489780897044337763916802112931178049491497567580052754855498470741300589806456580786242541231142660702259727683601825140742263959940652282362099090696168603885506614970116055208310715233491694787319390401574331256801703139774653994243551728199557346725567624104638223179860768951715163867711863618284373097236115259658324830915131515665326095176063846084435127446900736366946001229609605874861193863756291099146367957917400409098946442222442648592909945990722185083700987247030383007266171970813504638550757805924561608717802888711612402304246821374810987923948675039754169335774929645228482087076394181742529277126592175521693869118400478157243782818881868457002175182658417641490887058988173293777128944817710297254389590547774126685897886691135775006193864284868109863475809797579342957224763005538718397963030952853160214996140092598274262721892750307409389748803448079644049028771606183473210082630571520952655119508080496828367666032311066208868136733825028195261206068198070672114278913961561207739990086383902879170903045173955999503153194922788254349931864507319460810014025511782289723535110195766828235032648850909975786844930573970046460851717091117422642910017655325367477886289572361795205801366017135083782618182460534052057952923876013662332494700319000308932848367718950646051957695916921449614820537657934823663087726965122735888074149462611811343292133882909643030497194725298093103687423033878218888522078924877813071559123272637)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1904778086533318183559012224528526565226600901940957039140628598875546602326760457,2525699947904559663630645042219,233350725623727056544111704,3763492480380958365525756189880,4278471909355921905637561998522,1257898213499792219662293146812,232516966694242075277877209969972990418984689125618868583206519509670025272510,24015492190628864643013307981307072,3050406366572054293003138374850,3464767861488457452918113597768697098840984884723482653626935664745667,1862055270388235384555915582660,302259202175839142352952517,2693850619857224027070871641287,224886916450593578097122505,28383378299914651982502513724395898274514412228670475207488505583064358091,301050571432061099081243853,17850679645947489401656219202362576,29856974723800339592247008747101394,3050406367162458202950262365396,3723878398533872686337485446358,3109815400085126236027799543000,285341177433676756256201945,24015403058946036005546125238115547,3783299521305122741461758975197,2466271568626570575566047321310,2198811232685460106325825199328,19148912316906225125729595191336163,3486301506421700763510507576548,295010370147117773816503526,1904776274189779727449876689357210461374196073991554688389402880147276011208318185,3723878398533530359980925164778,2198811232685460106325556403435,1257893375287558382342231792877,84415795567535306647334745246839348464,232516635248631417237649303433066740047463450935237463619893347111585319263473,297424236767143569740569845,233349692191672781339008248,1339503611224640976504080513083081382501626,3783299521305104727055732284668,2436499347153718307328715693309,1911606725719900918852208073983,2436495720228649482054496197888,284124281611710407660215554,5298052465390373705527413688694597188425337700775238036002923710913795,5405892252058976264706081749042675711119886278465400325927338151910661,5500252065394003503987416301847244418477616358904925062156191731588358,5338492385391099665219414211325126634435793492369681627269570070093063,5459812145393277544295415779216714972467160642271114203434536316214536,5298052465390373705527413688694597188425337775735870768547914654719241,5513732038727578823884749809390754233814434856155562615851752592907530,207399393510119190356055953024617749303972969363112402398347350185798072668303509336300812,671417488451416443357838904034087453427443403629358217886927461646,1715312119445572296086957932684943627586558315096508867755122073794193010510927334775936195856,1904776274189523591498479906425104512134411966822692937807789746554765664606887185,24832019504939780697434390968186377733846131727318804959021860629236669389970178514195,1904776274189523591498479906425104512134411974799034567254572050628221844255350036,11882475049140953947111915464226605184889201401176380881823739719980658454662525188976823444315413,232516635032900829040341785452283265684968506219979733429200275920341723979031,56375556011562765327645,3723877189607782855722345995550,127827372023967817962083102595525012708804920121250006956076657448082689011594005522455841,295006385145924310243319074,232516635167751575026412329003969255419237157163784849412844326537439509749027,299840317266700586930937125,24015492194255641885658020816919846,295005647258153567938288935,5709655077114132859360162775944337373491862828,2109703727635435256167126375726,32765309057824266591536,3723877189608089100496201882929,10304583293723303614053386203897140,85080896283817785163665322033730821430,2466273990020326920764349259063,31732093114755835895096,25475914821029053948445597155958073,117299898466207678544639894305392644633459406161913417939528196104157787680109874794058876130439667005,134469257745065513670484296838644696275390972828992,29856974723800339790458168908750145,85858169297451882131785174790576837506507595666368306426853274059499992879858604126780678847439445314,3464767860885733074695966729014365324167548502874571243695895689338179,10385831793732464285973217432345947,1904776274189523591498479906425104512491262006276575870082138230127780325386034543,2179031998088632935745348803955,233350430349677102063459703,5709671416650001301324408101162603046240820602,631603954388920033909855359428586725711227,28558900509164714169720502517013885,28558900509164714169729298610036095,232516635369970928316956635873216038349547193250517863561415101745622412467585,2416735832577601370165428264322,29856974723800044570495393638948227,9024387426292149115675112204876121785485342576423749033349,275660765694750342608231816,671417488451416443357838904034087453427455493478192448109060332942,19797474050411551790983690829241745,222469064811362123680357778,29856945013239101721368796059966867,2337464144601003520923533876628,2337507670653596706383847398805,1241498958448943219023882210512110884265366,37635645818847963880855,680645825918229661659851106907545137880474,1911601890016640443947690139035,270820635972322272112582044,33797912324418076843421,20689919878800681120893375209020830,15603927238160577261555547393434456166328686051490989534207736968774640179455585361312,127827371935011448926663044247015064914562403479917558396811432564302075521352897749196231,127827372120326742721822073875706572914755448390172278627527667638058696141023085459709389,3763492480381408787072150281678,5351972358724674985116747718868636449772612007755682394905027945831888,696981374102783361978372254567058719940050,85080734054256347578266549795394035162,270825949157147413696126427,36601583168238294179296,1904776274189523603020025086330520833937428529852319420350193717601428039701667301,1604554069186609504696944336358,28383418785918222079818994626867282067602834391011429484504708476516474348,275662537879365464220311021,10304662541230549940045854631140847,1911609144309572045047866596848,15603927260781852230276823829879317083383415821473706708442935103156822305365738954226,3060342538067312790929447722483,285334978318753916881772020,28383405305941673868274830649528155560646121472511938008421532208544914938,233349839945800144047218172,244596450564770259536545607847633001982,24096740685802027320967776694738431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24391127072033666106405573842689923083226028596822299470582444843828459419043050949410563202211573415109511152170985027847668035989177080896439751568526743414564917493658764083576213544369337645454805440534762185885075931367878438638927416790035499197275019157375226075076519591429920220744816288246480840719202732837234199170759562390414153656321401028925901070311070927538780293450287820150848212467881895005750013586715838442968162660311178193745096457494770407818868606268047054860820445424358244160282477384285475040357865759410024431911612652199533555462773800976272970150609946111106272187592477931439764162477109359762681945376341891699796703566371812454812576123000940700800324528629553786600227756020166408686189494814958235431357199762777464062527282333061064249277298771891861365295139731724710871758621068087600940229051984305353956716010482368630207345680609644207604828054132705620150974272352424394789388927382321737226806059982382434954243839633156324652059313182095677288573959721634563847994843386235103180635495044721150188060746067849078315857830086877493485786981614976008410592231219919825416345837878438838616588157787955947602596824093754587134987168109422828538277241787050507005109746406076661855698297515248021005691276312133205640157839595288832035664597486236597916779769670712902370354481812032238933602894613965277657582249656194311668640243029154677308730108246074909879644387399921580899928995295126796177104066473787625872996616510929601293126862613030268381513592068747517127707283249901377365728294372968096079954175027390979444362587165808949487030241062664176603326021656741683993549173379511324521032432563813199067411459808954548507111979568006988531300244287923171130106373094486562378217356575628691362690204337733802137488028413847505874063380309110946480934092692706229120186395765015238073360967334881442880569034713109251219881696391262994568186269866606738757875952522342649038892531033337692365241281525668442013645400498082913460128385613287959480519687959668084267407948809214212143206313948176279940850877897144592934792795535314392560071666190553950279823160599068793864992886897249581087414368595215443401837631221429373334456201802789954316691787534602834833321410708953235337571876667941268033555924184995256705563232390315636889595380707062392590075039733058445854786481466587568816854082237508860187306029821918463197421549083405089466336573675954378167069182360778078581762341886553693182825358623781731503247463508177702629973934653293961263258664319952787400279401446464055749833348758566394739939152928741973958566340720016184560824346503458919188941648852849929666218716834135451242456594757594210382250820733783739403276688931523888744587223062596704886511649929744816825303313853631283668006438234969547230127557674446931395348368992067788953146195437418963300890473084911909485081555990761946269406485655626299213920918826215718962477287366539803871983592349031499360098068153177678340473521971709990104532785357591418452196426737007619047477011575672131747448312142431301080553554600078779652806394369839338829804103744963793136294899233356605000487951421520421366882084947142039403690737027739076612804487357263938510441365569765529186151565093380513560451761464633287374754763171460590803077810319074301307214802730971656932323809830675261981537069361166791918857622483593176791690402778529105541376667617)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [83085918386070918423489461105858223618,3644649027684030510063299108355,85080734143402544896157597950016790033,10385831793732464303987615941828114,3525793483219698919139366247956,85080409585223917500359771730263809581,797433347248189647882638538084692806126521971487790534570217422109846896306705433668418853678771311255132,422945295886076883161953716659357602232524093087661965917684014695,3793201832398276143051194015406,36749301304219057397424,301051014153925468938706610,422945295272985875345491764097098091965195921836887438603555479300,422945295886076883161953678545738665093738811380350222969223814927,1911601890016640474734555733776,10170359506162896309998876272433813210056662803,8578357880735181219842680380685193193903505441694362676886637066380177234920278684648737195826992,301050276284162521898295167,5709682307680071542865517786882694772717395845,279288873571240062810693510,3464767858876300290828076145206625140085094927720614158028918060523399,4107678717906165641,275662536672268804435386250,116986263029307291246060154489382936463,301050128710209930880229264,31436548886215157981075,2337507670653596726175056699284,308303683627880109984096149,1862084288445315304944275398554,252573441568105699873661650736127025052,1904776274189523591498479906425104512491262011594137078481495665671375469271981989,22554891247297502072222639352094630,297423793973223808626892719,8578349718664100164462376210212399662448895125453456126093388941232371892150242041356138586513336,34387865834813333413817,301053965632928879660015548,2337507665930563710560560652222,127827371979503657903579925911656717683649331147876448751324747754014366378603545099542465,1911609144309554032844890480578,233350430385732287898361796,51629064400307349934307717679661337782616884729040842362494917,37635303532075701673928,1862055270683437321935680577481,3090491794200527524293302789697315533518388410853034293625745040672934313876201418,153191160741452446361119287976614253207103899682279677335501642776266936269662000414662603,422945295273063701039010354391191396680988911434415301120213950412,28485141944798668758989,28485033816619727232974,28485069849815329578959,264786191134557596234948560,372358007833314454061359057,259946208121448173377920978,422945898561403266245048159617397898493153122485797923027267395539,301054999191141112865398740,461828407164722774384025557,233349692371847553833803734,454574852247034997724979159,28383378341060904335565995589992192181341210113587396580474919041254072280,1257883702847082958498436784089,1911605516941799369802299383770,28383418785918222447710714077553136926322188687280843368458961821625524187,3723877190198438989235613900764,1881891329073755308344841183197,10304672454430092253535537210892254,10142413177599551355144972179087327,3031252380974094323417284053733688688213639124875155353086830100039124169819103200,10385831787685474004658636735684577,28383378341060301733799390795621463493771542386731157323713161087260336098,1904776276950801849710027014573819081621723628716161873363968280384672531765043171,1904776276950801849710027014573820178149365040466333746074650671185357465049145316,10385792185695245847936828789333989,1904776276950801844772508761073386152203944078515537688533664467329924136260902886,84415795567515961472821514555293179879,83086648671658893655237433166733811688,16414704314583192586710905811185851363873005545,11062389331387492655402693179588931706115891178,117299898466207678544639894305392644633459406161913417939438993123363502611350624839998971122932719595,3464767863899036179763283975612914724358888699254044572121762618449901,19797543378680824523145540501348335,10304702135972683325216325318254577,85079760439177883240811205956677902323,295005499630151183516180468,3464767860885733074695966729014365324167548477486833667558988143304693,1911606724244071301171686973433,310731128745075742011334650,2179001772729479231376625672187,10884026937243897532069148304969246812118622206,28383378321312438357804971266827836582504693072750116088560902775097303039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 346813945342650602588335386434955186135626699420967223625165092615403854581076415418552807285161304937971020660731165340658584269680510534972761380654339878923238797397279543350765027242435815719545653626953193521605951135836203521107984338654507097828773204235048382119968998412071739777850912718302345691380685595473270292709002965147300218513246135968991971996461009264596758855296865709021688976412523207656601637973305067032638099791888341808542542981619643662331989157220006733948404219418287896684659039131447679126373335330632279754681409356176606284571264855584405926575019373640245324778214949302072463398771522475602630132489995878240588462404937084388521747405282288941461614869111842441134227799750287481809723615484453791353712256938482398648061660593722152638970940868673498616179560323930391212999138903528180057605318351273109269436430798037325694042873006824074629892120489577399917354381411130126883111160487317327284703104612381851220321681403083659995089907335605373686102381491132954792042523965944712502692488812440155973550137444501955432431450288921772589030649055674596620806825955430319630607749647736758252050335039697310343083034939222729362363760178897118883291103906174030349939305506309512899808003916220230734818810403786643919566168048934786750886886616213331605517388500078748066302357825232280423270840412217186559211036393798050432204143616301512345616122941953570077070578873176817608745070831576276495606164550823751659867664098068457421226813907717688421767963429243890725335872057828718036195374784986042654243299748658369324588594544920611879660816538732321618170981039621836442230783315589506542135767746687400370059990897425850442934776274538812080000587185902182932711975244552866281830028169608446397138734846869398889482612864880360188341593845428146140068150732072330386904660891832766418726494799595523145130024417567310089269475993780984589267843218242523674939465201701751009873032497883290766761724689091326471697959247965267037891615848520798833549072588785155927271190251397605444911097082155374888995833431369928199049279456997322239532802983991100839820131953598335466865778099392499323035302444026996763648970966371905424412242418320825026604836072687788073600864482302873438840112581683256752036547236661133321747229549893347454644886558010024522867946377222085473010895195397429520177916680550685692064378354480496065970780703748958529011430228449666416015844860738573466719049840625259460648864971884945970182228020847272901097869502577302429873125397833565805902110713366470022251838473601488551269279763837715445513234605920919828732229488490956942825068737864263383485565863433728454291877725821914886880315190960803118979308389665207244098696830737821994430544805452400876997161061627223789763700520681590781698209850349749940993426759775599885663547844009360350750498976262086899829894793363571489298867390531107239298017419297384095667518254616782043408236801834289988881038439753667086028211721486804685306752309116779044864451567436501076276927263854309966746787090655392247769744351278217001280839470770428568489426240530460041837772577076113947077864934733121649623586209657930459894816877988244926298960505689497607734116775065)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [270821816563978181413216269,29856974740725743986920746115440756,15603927238160577261555547393434456163405102897558343797532489310757593992048974962805,1904776274189523599729016167880465612573363956580124796645035153824126980196704396,10884005153190320713434165346983912170620526737,1904776275956963842577464840615226615858574952740617390863305412517928575866019986,4468072241212072084,301058835699517911549026453,286550102550648480237822102,1862080658273259230326254084249,20447046011898444968406301624443089,1267801731894731082500184088788,51629064364378158611504780591151511740129615740918263578927364,301051014171944261736046854,232516635167751580048608710654160530817276297090473254934934184422875916968236,232516635208199728777668088571768494054462369249164640820124034731335501521199,2179007819572727036320462283056,3464767860885733026805481255415748591221754830890655843550882560254275,1904778086533533935541379561088651302925729881471321395072554224914326506460979552,422945697694147733871085294576994498677486538996317806688994632075,3464767863697874571330351285465392772294378460725002708364912856703486,422945295886076883161953743885270756083621067631869883125972902399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 126245399208519893135111267730656240065268242883418720162044729264317574258438498877514907356018904321343929286027483237818615447687424799599951068061680502215538009489691737249763197678995496600318966992983784885030624578729463972618670272561533367863127375313600202468309683545153779209374670877833662268557440463537629377180883018057847193165570901853124208023999009493961013987609039367902739216293491322510029860914171293523812662026768500128296046136920084037940159041551116278828826734172111233437453923435926934271740530173954142217008565871815305229112897003055568666137635644134789499434437640366785937752004148206786365362061022559435828961448175469740467890696443472054715177056098620515042121340561136960400438222888728606302824829889150390267341563163410457311816119258288332956627764634319303139324202292553938638685811567334638860089124277690658689961436271712944405303825828939755891618331510737693428009146569850982932517230445605883882816662578491417279668425280332045159018407202199491880027335599056406701931624119820820331939918951115606237988780785361834419074931607501147190040198909014208216789876497085948491794311506176303682257117919778378965561589346543059877012220928871158914824553994558940516493163859536506410691504133225591284109765776439465011336477955795869434664191978774862831995905980597959564416719026078550344814954096177664974250750424244704737575035844001223868530986690177128326039204449175158526786689944485631100458065523493410488008009180871276006896840529427780038527054614765827578716657407349430257695394243134598417241061498219337826013341072606723428659152238238118167058898817636089276183598793814564172598158330293498553910303067917863392205803482059195378319727452891322925725864059888732938228147602074784062778473240101641003941107715978471890872969467817128862053905026117533907796058978897581764118864971537860602642718891979498903755343711249651298634015203797727553840604933728224596915167465095753636752020977565388141445569794273285499738989873205436722664210577061386262043681697025551089589324535402082166705552696863341421292251001252208486647454944206163509534190720789801809563281060408525487214575439949724166958098445812145797497704299952684621725855762725379704508034077784332931767325031030519052517884651009433711841456525091712792298470505056515422193682887859046580568502873158286350540020644980889009975776180341243650477454079359199664823171448366980291142627753805321916133667231910831449302282121220883791424259914212878119130644540605622066788859110120766587888408917401193899000918462438417064891341525861157425131837194552848638482421872576947649101117744991854204060979900930228740896152121771688435856145530238584102260452309234009914890267787424742539622814083229688035086560233285013152963351483522972103903570152630988917940342043755067539835321734766108990936544437992641185274087386744405363305888015347749)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904776274189523591498479906425104512134411974799602514347227699067027536899940865,696982703330828668123036808334367241249338,6302376021042255689880954662005799772965040983994784850601,85080409535711157093089782210996249260,696973397598845121971405136895141707555505,249913362983719222503246424401524433588,217632033277260507711709877,3723878398533872721526152503991,210375524880676382836040376,207957673241447123949757113,232516635248652812814239589759090220450731804257018155483275367455995137925818,28383378326251564064238231171719341435717823331182662965193018892130493147,276871759909884330202276572,2456268906358843221425735901948,270821817014423907130974975,422945295272985875711268657624123534281542547136139920422854763269,85080734143396498348309954738367800071,210378477620868030871773961,270824768637654675441984269,15416493386689754300513593473180460,85080734054267234994841383487504130862,308304569143664237196780335,2129514395926921918788456293168,268409131580566560356213554,28383405305941674383211290946809484129239286751773699165192926511081235254,1677063050133350916569198681181137813513015,1904776276840481761113489125832550944923552864679105800160406461664003023596462964,275661652922010084656325524,28383378341060904384620823060354516744856615798008699489591630272574825368,232516635369970928317005705669750609022468062616901024633848796169199464784797,232516635369961055289612705650019583335993407198186722059639045209605237154720,275657520292891219922822063,217629081365625622959236017,299841054757925847232193458,6302376021042255689877630861829748443124127479862641599438,85080896402679372190807408674972672979,13203641914912256533103324403858396257085301717,3783299521305122776650426033111,422945295886076883161998361714538341518090048802011564814980391902,3464767858876300290828076011374924048631355767417115570301906178286559,222469359995293901565764576,270830672514492581113635810,3819448341754455012,210376264480032704561619941,301058836564314606005330918,2416744297419774144186211935207,3723878398533872699523302990824,302259497341767516307956713,1366734176108698603591385921946755317801966,303468865865216715614102511,2139382853850535149608378737648,297423793991242609478181873,3723878398533656513543022617586,2436495720228595432262971630579,232516966694248657296106494792314465580219211258839847713660694206248314512383]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9592464650213948374922078137367582792161699038682126686273154190249629964451289166851488366499121031397101080641626593533244611012534796120039520593632959566076256486696629040670550942102813421767301923783993902891908816900312977180047244222469911722834649944652724969275627801077210841780693221451052788560992850371514399396913824555150705397590484350197237892918335768717341359216121277132263077902997943077170764498176800939405326618843135584143376910330828406945286014684293629618085736621376398393065633653057616282480580956002409112474908340510022229831579125120147296645280483601910019271971212922634678728713737141137356521822009604218732338174272270124734895825322969055809813953331016501347230363426668621703482541225944366732908937022232025112735263698346734446723206481562069627005463875311031766438169647849240259891339825496457047225979505795540896767194820565915476162695922647118091710860363725531255306158750779770246862015708122031492139534247996654569939024711480869405914668362734672425129363538409207830726943670481761688164793164347228992582261302579818108222365484376802466368818438330513821852700664166930372720934013968503512047352574300235207310012263570933568435148939449733904348722709145904874887311146256352682287382989769903830575349953958726792626187252692410381472962079370768475313324740111550541399231733621753933759135204106594977331999047968754162234471049203606490170424480712451079282253324089450756629239910202994936320646509397254419421500956678841922057727073081273090810700538546858363534193727026814432518210189937274922274920203908585230364299626692259036424456404996338625573099723565145790969136376092678778159442431055805640204532455318471840504642021029647505033476707149827896952815055067223222661995579191708678605925306558148264473749768820042427067650904616945118518710472326043822681177936378446516630221326451079869063615541461619862705061179840550794136018818170053693556952464314230987632730234970368007906234841595173637497580591839067116492602860571459999613408743929837048932227665547548605005564676803101156320578301767745739204845901259922289578997666350997752185792741710661010172893174607945189480330389385975374382141001219018318936677765233578264956265691554999134924630296049793240676631910193759965469698698013994348013443030158924873328778546909335284002947222625051964041915095834419580381517511671055606598116949478215412388412932260403838018470427775120514882931612998271186100026882470774983569768940756255190943042509620607331006165420807350634860518785937630764760867981638736300853293278282265900655352622292450940232138813629254831989988471223920695176915614224257151360074708435380196535549270433236566698313780825599065939568332980205458533317609611133015791329074947490763141576030519985238614805003270348238219596419797120313002575740656040599551531609111350744836164017517932749286254435247855538706879031590059197981748996603819763113941413831400494639798336528543665391013371755280219248602391817037188375885410234908110292932226046413725393892171496986075514556478306278498438282310982471507928799666039472366894531250169)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51629138007983797149031951021496965336153427351082861637969107,1904776276398729536896333514451307572975488831923596579026037415565349015413630165,85080734143383199721626390246577939671,3723878398533656460770491016408,85080734143412216007620714575462933721,3464772801015407968727904706740490146309365271480909515713424194315484,308304569089632041884656875,249914985616164462988561894645888853228,1904776276840266055203440706207067213188985479169412237212409579872048344607270131,232516635032900829040439898102568919867230337830113894344132568811711692252409,38633452645712300954637414790517159370484625655189004504204263773382737791443844237387881141529553078447887262986,1047161832409553623019030386046758265760763495710558005837409814547349271136712281642387875096,1904776274189523601374520627106987241765218477238359757846523509227811733171250514,2139393737577238715814478751059,207399393510119190356055959608846303133162837825490497996930438426414874713948169715361135,1904776274189523591499283645256254091402218337238867076156797205986215242492781979,1904776274189523601374520627106987242924868124574359759425771806181567527012771228,42076510497894153148511064225648859009114096435203665413907976588453258732,8578349718664100208940109519757693168109568743365410961253347878421794668855210650761461658592757,4206559450721613827223688394721245148967317867203265261447692823578109023015731354884763305292317708226721516365784753663]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 21510995044663429376085484268881481621363246102749986539823578837199639380297116928623749087873158122719178084748698157899222012612984393552584788418949086221075454373574063613073291303580902773661058887243012738674482727468348425460270561869151961696571110458455991079457003599568746529581926637350261681989461968143361102382626798443831472175599257289215693795917362083997407881112565205771774506171610621456261076629712345856405443745243375639616044985486971237150907291527350437967097189872467546036225576972873244431262838712786566646633772714785739543157435359061808694381810419771278013292701813248437415831912242808806308735940084851050103724637212570737152582484446464131867147997675776795579250888074887974422150710094469250425080470795942202458502894521325795780089551955422229767056215005265041024836970204720369244545606429132014556436226744070162006785264992407907920536200079009494157577274652971776556535927914673641655123534568622889287136246595236905460887636193905561472801813396843039537778610963301013185386053061882520786268144172473072312882635824398228946236366614576040412147833056089420324849652861502690942509530813838850957557829826888243363086108058994940737573238842534000105513122324009885752722485193098640052885600064793484151163032516506216756535864627404163050545776152541547130332591811224870898918410765427061264701724878756207056323394256985431348408870708749406480717688036160465251240530904846043877241623363592629151480431627178289635771810119648266164822573871719193355984801258027956831562847359134623414175551593656111219731027578094794504356318442035380077628037959549542032380831027997877913778128184645520738466733319627208995500319729638314467025183062861984046059349479548634405044804497016632813675291751489346636125385101179851592204417311263840654738970578814480409355019442028995541081030537912293711203433904202679372150061599139244941673857663791610756450832369488904229285513038078448008781816581537308124809455708226249308538896666561126115654517550353293187305002527599180349181056631126256388718633714372280671710804450635866595453731684842177056869384075780522766153735956158683232516673808950982686526591246409894272028412825684494218761035436552702387624863392389414860932335762934699352724145675589313933239497723854494908962073517889171869117761605314856578559362323361028846236258876060852199508490814348885245334297921867829106146777363981243215933688206806423458101031189080095707843463476859918603840961612570059452214532908120827392617227638631391441547152661134414693918605629085934412098744447409777658865879088630579466099456926087130945447671225390207246540459458754817613215315319674418311707817499955654617634082375329369133255863736523189092204924449009905990270542114495628056236248406944491496918850384404608716328124293088760799136225833399869821922413398522120900178)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [422945295272985877538145655287091183122087506468380570938984670838,2436545287220325404174139369079,28383378299916058298517469297407039384749467684215604834719643001874065019,377257299096744082555334825172114923553777949607629860659878293678455146915454,3464767863898741826864186705360831822866594697913704606001886523598478,3464767863898741826862724846895241530497758464357210866824863827666609,279289906697023172663289523,295009337021345648611600052,227305653713693358209017526,227305653569562776970372791,422945295518277963585989994692878518523643156675424077141742233273,422945295273045742106712366401524129944353149091084980321357440699,10304702155317857622291826936686268,51629064364378158611537450357562080154230230108377789530154686,279290349400862145136535232,6302376021042255689886271898596624777711930375184663750445,257529684737875211390461742,232516966694242075277877203983296774697802419250036023354822564353887310227253,127827372120306836207516698860508690653722303778813802105750499499484970116072445691176772,1904776274189887600148645601384221911179892775910636936492805208427523660374648653,6106132772134625514456599280308656461678032352665104852825,745377535660965029285696914316883224547429497912731488,232516635086871735025058534235568170620050868948793463276267785005539879626652,422945295371158381431193509771343398133559947289165297759133411252,28383378299914652080588214285143839678992034675546754789122149559435569096,127827371964682268272563730563515091557333680535583240421104490760004133180955899380475895,344690773998748902592553598279207744559177930765996279689973350091979912161279]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 834488292850928477080333181040597838202440964997672002490212545249038418566621751464255704866438561612704517688117067107271256790178877044473218802706145964187785179120055461701778079595551035249724016861084883628998271306451014100840251345376891840722009162462520072474032451412805453993811969059771259690253918151419464527792620660896685276064257560488536051526109826241003030157796234680782274291928198389925653248893124292400776982124391636552546654761121970339646632474762062088070754681130425869416161328715303672953447489793868057143948968465409128196027259762972946067540279014185462711447732336114486511640595413435757914868558764966057535058314905370413527251842010395987345231685270597353352634195903099244368959755595157663628853631016790398628778041153925550664303315057583406565085550018971571997641632699275859215583336018154187824226217543573536080973291069827570787838866205599986387745515864045690267505677071751803401993329542346276346843738071435913943629818323370349116293450080065438803919609562880539639598397583181637630650030261747212594601290328040064915171575388190751462234663523096499251791431839984860635757384718771915952564636627190193088041721582228272277449995073845441048926457941728963945495936274284760334728236102098636659265742089502115876997487569765287599277637641984221871367764557082967960845085639835708528552040241669654036465753716614552528038330993239310723165691617861995177299410286328709682864636129328816136541438009499993472133711022729009507093485668320948929516721639034730192507694016411782978355229099810464834789424119908623353825250068616819155713063117266730316939790793490952172591849263556507084600887226640740265629564059763756961629092376547138232765600315922023467325096704518526649931505560653500070186679440437334490674432926380438189441206563715563136355426752212052626192450605243492698107926952461291523958418839383899196605915119313207940768719880763032514044926739048912005709115552887436760026100397880232737908857498729427611128260112150982561083482643823257672550837797639411776237612261990625073998817531657319004638345764321340935222655460838530107818732289796738727606884745790885687114692729465769857977851854943595469742429785949350253975438544619308608867046283382260204617731448611096781169711408571755063687904345886529669482230243414927062786755755492828541197155253472499573930137280913782158605463965605606648058877856262773566900393003438482446400553474780122069848191431296756253135851156023183899148869165815272307632739650811201919893480587432793697698390332347046759635646162561032733799653709822296572497964514504878995038999149833775570381665363762921316935662712271726367496677107573450152297281782826028157445581208207831868472061065873324655709513439853468889416569175943799973785371127860929015292819836217130203699185551257640567489532730631690577186952537836989)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4209129124560900398918926805214,369129250526501718416760408858911138806617394730507439005773350571173198735584,6302376021042255711665672609532471355240809057878109628816,2337507670653596796545680419219,3723869934872201469844639754644,3763488853013203726672420579733,51629064364378158611499336073280776724714201891433290619202040,422945295272985875345536387367560478145218028738763321550153492986,628643407467178801101575717602375668392758090200086034811599399423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16610169591400150224604951172733193690209915387533036797955270409996807867742491660227156545558438536188666173089885455904319552880115134422262310604500042617979812352642242380824033678492406607583881331652671650680507849288868753996773289114259347659425338198420197126740389798827932659747034545568143913881778835804586105620721403200938398251760654265348112220434336359434851294855615478304431573170217895724623034776069497648152358593987602108086516689182532816598451955366807456628537177505472077755070373832394045923188391530863733794814760369622302643801253288792598063735110015213298364560519366331151883658729384174940293232035504525930869637160040071517584223662374995667262793207060261874603160970677901479285961450176443444241957908691358127081817787288644421562725012211276087737177204103060897312151309198379291980922164472470777879751306392703567796934970675893106020275377420119804914467456538813266166989804961913289486616960764038852583570322193232555651664067098096848792584171295445249192152770810072210692954314479924161136764267955976799162703621493277432817432066904240799382485476299482527624620366527981432075799766748330294738285414040698272779151209768451888078379993969020174405082256545318581036228922506891689642842296745987868044984745780478412133128012081546920343880864481532062244898794455298749589602378132682041449108055241174735332096711739701944087253361105658147387958203049933702166218074655666143309176949438519485789618513997565067120466988221556645408597919344079026118225647244328410284043837075474950155677533583831890931867335452117259730557921420845639325929754129630457885032392510831550098723754803520881531292528897845090945897289884785311337580363714051980490024011510801773664321016013739080461457991920329565603663345101230089044390660505782497677607660586987985948331577936091288079227555260251416169526482914881758090611892504367103485481092920074028211118279093321294995842230740107452513772047921717967266553197891550746434842241230194597756762812753683610844892808970677938467390309824932010094068788632802312736220991173440435760808426621995741112983020287160937656907570953690037201055701804403968999573966112086715378569304459203226282265200348273629889459560123380078723635665661580897165634872808654802688202028902881452898834387041511821763754194801321279563006352840887192169122500354969302024078985554578300053431462161960241697203697317926753017639210473699270521534999333539850453671131829858398869673311869427412640006926660711682457601113214025411798363617654330461480903228982846922089862931702636459679712078375794594983253249642585225769811322028065817101395445831691680046079665860597131355198214823004657472713176245360444440077682464038005796386596539387150075562072279753792721028578402233841181801551231897384236080474395570)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [19960000754931576289883107172821672,433460701612935700775765770672190130745124090046199106801777448371122107300097089289278335338262118463177533599984299,680629209026759825809280760204071692905136,769333010381134727768590093748542969522713663024442160,2416735833167969238120587766578,28383418785918222079818994626867276613114942371413122625070935810986257203,31436729082983253715764,379621450331966111025310520,30845982844480278113081,769333010381134727768265486063201714248550714266921789,6302376021042255689877630699273363586040337754103677692821,10304424826520156300107787429718939,17364508000541643094942419808329505937971135326373345795612064511946930827750893923248,51629138007983797149053730421639884744882106854065111557254114,422945295272985875711268586838079649156001501968453311153645530106,253323578584929092141043993303361766601103457878098647006241834764798072695807]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8620227877117436290691685242307570065268178404315916351841236091058552907889005582800585204155486177814315996752684092533413032954345967950854562533018639579452825253389387907022174687871202901722236891071207351979455220085982986225923431731933937443826015616120648474075354707990520101425993351271107322322542718691694112337897179170379290412526371638663644652707644038488915641284894675516740040981631698415511393102441281914276922041262551978148114305431750050298254441594135730379127072834766986129387774057689716696551767022037765621852718651442066471680561054794417619747010368068319572314265186684281297356924901611103099179224444962444086442713673620461496014839546387361643291825379884642777885178251540881386337832934190852658302840198370645119719656280074166142093558826166277765513583681605123511555951142090510373667040200219593815810104304747990887306506998892885985157811111023478748287778376096215851030834145559955481793032156307056130780558401174852852927655314997259939941369941257107874872494279363960342701423654969996488260487518440230310674277278362013608135542918629297434766915598383905172959631465029818429405187172128995511812623106065724551064906847396923587704295557618568235259569094636020078971519972741398810557261889469601721258377023168683617435415375673589094860386162467420418749690089818031325368327431790755801635161198238338296441491043157292422249902797711931025792123794201526803089460185493994191681657379091463892558003543230981710143233612087574492308397751018862476751353830690816746396387236941186215564910856319658578223434664027499522527021904617658426976144668148166383820450940554603357436243249628156031309251447320775218162564198887371599210970131194976590008627305293433720175715482877386062253125009677126053072684661676029860094160085352173111310203373712187809240731235102420596213048427715239096267092875635092130342810876929886374432679519380597460546577951131688873832419082889226046078920912639750377274879488043584657816371387895875357247235366293271371582904676586167658595600234681550799869683300575487355789650123187405234452220733008647942584398412495958859699651177172344123137398629482676883057382817292078191491135508864617317706600799170288496147286923679931613439425896463809534574104924301519096368073414269672043777840683675374823394274982239653723783369778749851809132795296892548019810175151261230793397266475681566360150832663940892735136995061457899063693968428979154722164731087347605037824179045354699271572637303044952132388210832424558943731737252329062216290700466627555344063723507727519950303422149622456708565096039124238077069831573517719369247448100024352700252818527462584761826621823073705256495658894998514256434980593317348667701964432826804556059547539141404574336450106546006533912149603602069948077108086192569582512)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696981374102783361977044017006524458642632,3464767858876300311787471973711768274330256119841285532158614327045321,769333010381134727768265486063201714248550714266922186,6302376021042255722557367699420094578488102763494309670094,769333010381134727768265466219893015729797745762086095,51629064403302333547374065480342035597475026283972388524961030,6302376021042255722554709081169247917528931757795738692871,51629064364378158611548336734604169701194418062728747711507720,3464767861287467504943692883019919337184564950000748161525521210191113,3464767861287467504943692883019919337184495604806809246781430889229578,3464767861086600249412050072463189849778646652209065410076684982725899,3464767861287467504943692883019918007631981266232509616191214588308748,51629064364378158611548336734604229151330523431733043062418701,51629064379355262461531890120979913807207900817812877131164942,6302376027255020349191426540591191674335286882223967743247,6302376021042255689883613117977548056972447138166863080720,6302376021042255689883613685993970189786167848431118494993,51629064403300505287561405526914468708720517769570666748882194,51629064403304526022940959659569537832974149315644745019862291,6302376021042255722554709081169247917528931757795738692884,769333010381134731757166507125851261732788522922061077,6302376021042255722557367699420094578488102763494309670166,6302376021042790962217544244270448980266360850590062652695,6302376021042255689877630699412022542732517301979360570648,51629064364378158789965192011375496909741864269068192670067993,51629064364378158789965189352676066907064727001155709128977690,51629064364378158611515671621465201651455668870217550750067995,51629064397314194581054029832651665077056458601059712547204380,6302376021042255689877630699451646295396206387809530195229,51629064379355262461531890120979973257344006186817172482075934,422945295273066698579136129012135280869891713653504695752231005471,28383378299920075643628117869222176736659530011648228740264932431759715616,646734920091598352725514366295727195852702356051664799316763094307,659898956550168001062754119756185999892564242976733438223551966500,673062993008737649399993873216644803932426129901802077130340838693,28383378319666934413544842583996163575785437868099363211694331680034958630,422945295616357667969735727110672764471304924660177644462854679847,422945295616390605833786563267586879407250220504760760874434866473,28383378318022434339587943798081299782316922934389072603439199379715829034,3464767859881396752136767731057199863208937250935168069320318670646572,51629064379355262461531894773521347419793381395229250478714157,28383378319668943233261646439264010419148161005792624684249436358842821934,51629064364378158656160724807632247532293676515296546143907119,232516635194727982966266361521060914840397552714019718370885836529612180729137,6302376021042255689882283889981772812506100248139980385586,422945295591852716420668163790123751816229194211704103507311504691,422945295542812859112736712870671340715977346785146446140532895029,28383378326248952299517737235481752563043619122014997301658157622182063414,6302376022870515437198718110498690834613164606412190690616,653316938320883176894134243025956597872633301727988573596805115193,3464767862894405549202317827792158036706544839331407556821312655895866,3464767861287590197386471456228877054829696115390432751550917237845307,3464767861287590197376605205085183702595328764623989108236370499120444,28383378321313443454305186593233458746882613384205013886177192397415689533,422945295518277957373715973561492342254157436418211001542055865662,3464767862291803782605561983677718858237852489710717549334364119412032,769333010381134727768265466219893015729874712382451115,28383378299914651982463596856968172075367152196504628086308863458565828013,671417488451416443357838904034087453427443402596268478971015114158,645089415534277146683359397113169845347719628746131201157437369775,651671433763561970851979273843399247367650572799033397359668407728,646734920091598352725514366295727195852702365202132657769622580657,46051916393645517890055519188900523387169665259893777812971519985405177267,81960142633229546308329944340098566092217212357099382705008052,28383378299914651982463596856968172075367152196504628086308876654047538613,28383378299914651982463596856968172075367152315363803017916584136914808246,645089415534277146683359397113169845347729301776343901035281296823,3464767858876300290828075788204122568442948255240614759992458908315065,28383378299914651982463596856968172075367152315372266089129860676147523002,45059722964660854298920948347035051123854662442688896363009402621681511867,6459067785932655644055690924408884804623187930080281299379131918715269972384124631792863615294518897371229629,152215023827184312238058231641702215115,10304583307029900516083010196450765,301050276248127121098681807,85080896432399606900838214405924564435,301057655846588688633408981,3464767862894405549202683203201490762436085857019272344534027446037974,422945295420198246412365423053702081100390511853204237886063685079,422945295420198246412365423053702081100373586891729633077617798616,422945295420198246412365423053702081159823722997098637372968709593,422945295420198246412365423053702081100395347556482696402762509787,34683500108955326229980,34683752310534458977757,34093276356190658506206,30256281531265033842143,34093528557769791253984,32322316867520503623137,36749337333016076430818,3464767863899036179763283975612914724358819345597624920075268074548707,34093060229597429738980,276876482906941517497282021,301058836402119036642307558,2416692306967874087298039131623,3644649025913052998198540938728,34156647478486546852598143961935337,10304672444756324963756817030622698,3464771155510850647521862417950502844730932805745899428879897793441259,232516635194711521693734668171455860178490761591046564457168572649047594413548,85079760449077773678095971536792497645,696981374102783355931824569079836967972334,28383378309793906971525919094325655219430105655821665573777470077663489519,3763492480380958365525487562224,28383378311439411626905884009689289600019480035419795698596608726342610418,28383378299919674448564461510335183649348113325373912173216734723462966772,28383378311439411626905884009823126741641120433100621387817721573837942262,232516635113831686915076606880026348167780113227013251437579829276360341499386,3464767858876913318981456798231322320834442897383310520300308801039871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1350943607366545350078797345573168445910797769759386571706890459352262660632513313309703875917875319999190620455712009132947299576736557848662588033759931187078831204755577608810018884624405552681951178484309923083890520198373628977016134296443178855369339011748494533657134681554045570210997286419409444368968400420737911727695330393704606115993860124273436720534187537143389795012544317719152987576149590633367919885493063095936529732799579534567757977303379134581296836101388665338087991682496168615904669916796091139166778563605363576395207695172844927393228121014949949734682879420652000086487968336372291382719085421630888897988532934235245861134173102159344002080030347770549409372269007534211186415430460100746255726790320388890066816077637300237933392408019947802533332763809182235443138198050318170496500820584065092915744869678748326348749741240927191416102730776244267244537218105188313619447555040832329298616713879136734347022207632051638405430084015839868484033337633113817126702424793643325051203752671511968794394378754740747639572317035662779365995908510188026889753891092903716395797348322453261857363438428769366843763936556956605673564616171426485507469983801490693791918198660851344229369179754227784669749538599272302814050503586182669236711314606021044543685319327906897878519958893231311476203856563590444806496238838241540812166914753647260356985277792010961208184719253175624695847488093180090820782051031494247526974633802293718681721420973179747180140940717654948175916936335027198049946136747454380671151469558701835182924082184382431140552651942914698812856750864526394034181667202225030992439737930613586418224672720156989265804435374737063694476324280044707330947527428903567704560327322270990047233705705509373997298495299387646668396026466243040825760140666578368916613827665437394833712543058394246928299985528460813028095121846911153884780220848574883401801185523584068457184342142095090710206179142523231395831898351849990147125571259244523956395242654448848439311811713126705110121951734449824785436666703867653503969006778515992990095277264852764831873160753276345226753926227167957537234014995702378711562609163759395073136010445645888512890521787836058701760117150657123866743227592997973050000724302003833693637211773169282231742879062495285631840692288976594887601446245042743688995372120762805741856051897425043570698338497868372684195525971732531997428732218859351205049219682547323640722871027412921030677756222952847689855243144974439586017391333476398087977982307631598634737046209653005200159679727387919301141503583475977352489184916848022065108677873312929846722323360147021677056632344735609220915923828696443722465336433634610157723835710969350893033552544205058981852602331120783403928909410783795443103950455756440520539551864044039416169076508954550056855576409247792472250274727157100732890268830924459731688793841429417956832877061286441910977834166941010607840872192074423656033192152117902176471361790450481536774181956881402571431893953612205334318058704330359561853675620174060314337981558488944382788815763865278464919232026241580697976009950731581829781859843388640884055378832546834052694871105303521834470705793915976982755822801054177110227485392775990083767622303049603432202061362595043414782221295996242550128188583501795597020592116734940628309950874568)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28383378299918870734343045476655222556879004323839377658313087547837034099,28383378299919875291300065230265431886788689460110476476282635387797810805,34387865828215995051721,232516635194711524104215294345537460736412009898708710021997390496845710798592,3464767862090936527072457269928670812669654600235701696820041372446472,422945295272985875345224122482290533161346507131425834872411041566,422945295886076883161953678543744660731820497458305749397001252807,15254214270175963456093280316829642,1904776274189523591498479906425104512134390188751859034887297523548056939710951385,422945295272985875345224122482290533161346507131425823877294763998,28383378299919874948021064076306300388605639258168730977109179549877579743,28383418785915007443582752437950327398985391608426661725966897997931655148,4715997631400078210001168591156708470335091138590612889985694253199182907701500792870677673182654012284514303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 943687211102802060377259458030236370650083408543081028956471075706501189749744037495696653151057500137581477217123443939662782271320670170569093941315056142198099668470457941293336844211185148696202313793272754203516628382297022957083600744877841905479210179894769665012313810082833603801530205295473426044900736477146724143233612977691670313116566961027917178759894508809528361200524784168498570772099213354388030593193012515752085122399909796363796543464418749875604081115946922527143329362630526873375058996835365902438583171023083942655923110159948191985020569857804548698739904456808774127566100676664361238826928428325146159676434149265540561310467777070258911061120942108811101391139832951058766234738989581306970793753935102689205497600592181267181695444751316444781491206819685703168453548003382875587089206022649692888008373589695397305257833893362827464562784541329568750936546212121794995583550743539490919731974169721802526139061987721908531347813714321626427054621752343015725331768300475138334663972426983152162344871940643807804464820144889539394195323392270149188861165640075874582535720442932637056567103307293563952252680302038149711887506046232147115570853047522782975283840703220912272111425219435937469113880634161700732455920655301422548792103262643535405212774478193954080481444790420514604738089995161649066584052850729957862104710215490933082575400644422091127267060152709831134038339087760966238904507359050857794181944659788459207464737626649022169763133971722684094082687023522482617765154136997089572084262184721936981010267040963122498351973501463638445710391952463962236847818871326055437094149231136058828294353368093766273246252338140120844255518734452904808343743888637013702942842611703955190141245134947144229814586867607385404857188468611256202081510942958785610747354271770976307182531518327259963008548824999563905293066491208675309869884558035407657813075350181010882956008321400927243699010007573004211963180089077484640885960693399690034918989884214107212050725503560222963565687447226682660061483969273641894711021829341157130476239957362867819609170719143496895746108129407137616508954069831353063149980710750446132778977431910598666971072109461446281744418162176000696916342853318527819476224658174683136628716058337506300501281227701664677109806243452273014663893596192561417023496678781323117600418041977396807432836143965913079712427828188563125856678222882052829541069565923576497116394176407352929278680437756766969629357877318710858217763625052074816589428954370347344235340289490315809784418290204093242487780852683995491889366740711722479560169137925934888535803964304925980440174828662166919128455072133717774089661785364185541146406891188330612612043388236699387990009300218167451506879048842194215671674582059423336005094451999504722286488475720133120280041591809173119516345668122478)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1911609144161980080254408765508,51629064364378158611477554013951481098797181046316626743701640,2476144861367694263810945626249,13203641920893782702312004390577990345501225109,3783299521305122719464814522519,17850550900183403722107629693612185,422945295273045742106712344619464557289512877491267023081257087130,51629064364378158611548336734360780805293411131475447491375260,51629064382348418751509451056360117321822062138848598096654495,23192514677218830307692574992612185046442505430518705228634773438051833905648120410275,6302376029447272843306052639798581898312276654101338828965,232516635032900829040341785452283265641397073237489631582270204918834829340839,51629064394321040342951947422012628665381254791932522702090413,3109815400085126236027799711927,422945295886094853422227585690710572662093137030952517345178071225,422945295273066694194408209567440976549371304895877842122097078458,253228319048638126180440218127293558977,36749301304219056877764,51629064379355262461537344609358800391863745281432652923318470,302259497341767511475597512,10214961017167940884230437153917990902329749710,422945295763477239892861062962909916590145932424455276227703648464,297423793991242603572080850,28383378299918870611743404765725690186564977269730845975964685548832207059,1904776274742081212975684038810589259851457088936624867721994002325551360773501148,51629064364378158789965195998816016121083148671064412951720168,3464767859881396716217807365806718279711428798569774932570704339841259,22068024277871707647563658317738221,6302376021042255689884942345973317256809695955047872245999,2693815559385141724338364526833,233350282343354756218892531,28383378309793906628225964756499932734524506693454456334531681508111200500,2905332102431301627025257594130022109964940818648085849695427960929635912066576630,6302376021043147774140721789034971007915812567889143443708,30830530399284500495442688662483197,422945295910596811815986387919463077671506946275490830811200270594,22068380863841272622072378266530054,3464767858876790719340015207110486615997824303034188355268487853420808,3763492480381408793662777602320,51629064394321040476805419274032982653334290371292866360422673,84416120086082918526285916394553651482,3464767862894405549202683203201490762436026426225980089363798890426651,6302376030178023623853232701517114998194579704691853406495,51629064364378158611477550690475655269083945768554973956419872,2109704938332592719011907383585,70273840997163526205766175467591990430882501961709911187516970671681723349771526861084623261425512748,28383378299914652031548359900706339726015342008645765809903893077040247133,28383378319667938896909149474682372001463577958139377531332137065922212196,36454117370226307576165,3464767860082263992703364526142374171174055304435916406202940049895783,1904776274742081227785224883023026195998703509783110708219828831697231737804239309,422945295861556954508277944443355179533736340601211382332120150480,51629064364378158745363696960880301859841445100321624517030355,83086567542036201725038589697613509081,2118560655749030066434517940124032667800375517336502120194180847795239706810265883069883645377449637345298033764101873442084577292799]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10746101130391582438293934508410512224516015583318164846283778997277348047191243974763981550473153556848764769117651931755465238719621064656172234862930338973779038903160284625098538003519702768535706707762862742527789193745264212164063048637566362651249131446586804927937095107838276323518598798334222074260453330798785211988782504082898769956118274460684355274785665838686645223203933289707283318735802770679795637649789323560672088924653757760175618847906019737825183430751055141029816608513684932115933655146642430128440931429638063988386624725919136012710030649109770938498360542237953847322449557647445668701251256659350703138274903381387943070369719423923757390427880298643810913348814131443469298599502290141439369716152125296906645983558938968895699128382577031251339776906516145167829166381598401492486565349635433483267266724986006977332242109902585359614263937076807648520450072654335316878060029498425210745593642935573119407529524378943958468973681788116063926408473365804316078546503972747853195072384163908321623287325667876174146288173652202736720299347786065979834259021923431214511165720907186608009873300669220451934292140415512274771393962976049422010543564193002346422483458689134273428529794216750559579881742011921517913261804127701002557844360384837567784363906749382900594842256411985050633589230691411291909228982085004575145158438606953448084791713903608451189335389922626567354669567360010695284203459758617569068897565092332616386842848567916518567552405763787590140713862196895017822672857092959396423814559538687019282208940299682463500549734085961530054894152446401326936270714390289469111220919118483542909702192299282887624724986416989676957569851491956112913361207975090207704606352964108635769504773747139767980172027860061128788308704975734826715770313826568308309809563316129087423662356865772705068428172589050162690286882381322931829781028031754671905400833845314517974335314783966243421413316885162209651682337275919208857282696187575845220127720202517721011577120214874465562559280741564193561316945574878620498997254030581400940001242593452826386968869491204485395520139199834162342609738701692368441103926172575534975799683974233508735470449262975696838979617037058944812252380029633974968485798982818736806557992483629276756461494636921739861123893269172578727069540978083720748643836885805366097074363494676917653673304573412193204306411131697554446908780639608520648088441702655360907134242450034647143821602076590560397081787435151900175166823451300408337903881129850183120814765632296981448886355294834404238057340548833372776896330783111784610959517073489020880653344198446948546792658117882480148890159486681420594580925718285361527994464842615423816679152798848524705796983193743651856024084900241781599499911006925867231356637327230094849845835081780992055979178818045885741817807127195380722855848935974361780719028223034212260965011564403582321714259142966462060321322239133485894882119926523701050019796360255439589640650943982484776477722100281185627243510970351771890339649385442139927229341284869734888)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51629064364378158611477551355495301353614916655764764185539253,85080896432389933723465926091082085047,232516635369961055289612645779604608662148436465653754479959157285966897787586,28383378341059498142084828022697004043145100150976371611179996615548384117,28383378299916058298517469297407039380761459108980138737660914012312089464,51629064439218369526605673650034937079110756249131881130308526,3464767862894528241642903970101038875880263420241072614159143155315634,51629064364378158611477551355495558847562710757695059783529405,232516635356479435446383591264600081914546617058147014535745970267776707507188,354654797660070999392731639908449964595329689776377670827549152875948041614326,3464767859881396716215249381026003567327906893220070486163161166590975]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 26187246322630601202143714869130320460595653350239321057340000905941109746665399050408204836653712520315846025473453392583521698005889940922648719806255146333520615732791908367991349533133289256449177116998957767888466681257520566427157337250831491577938684646169905177305734813269425688556387721027525821047881443800876559840199582619953984435970969392149921344239160394839221169824240136271413432297576809033522212398393132476040337781654641811059605320583854221348812049852495421522388563251834253096533032876342292511365913065356528749713736581870785085379579586420621010723748316440897754519092390873510818384756049520726372467594503141226341486775087625298462300555901286400695656584228893468034439802427499150519033899751191382640351150197186312332066290040954486745179473802373885869488528201688360468414900557689606447629226404913166178045272814218557794984753154427789716034579191565662354373682333815667623949399387262299839548424464753377698772235997816780082413917009916213804927392792072900944730506438614257728236062282664157900856372581532756217582465374025574995277042627353579765142307858374895142637283985971860719708835060415666992419304321083938853422294192142918818033062017429932246031292954153834039039655753079095272723574011169441372893074366703989225509501770071749208802622883397690516816256759649818728024557350065896673946585318558122988278604271226760338439972054943388064883565523192609883089189218359161562908069297865240160565733762078149713791441144230900823038160135501868508401977052794946794205634868967062534462512571375223376700247321627931180759906638779597762172309305784354966203101759560589926841513921394827272790152541342095129392936944255169061288777436358598747872110100651512382266700412261396763299786828032411611220372959286546668205011507680325816023684686147836720026469403379932129990570127322989763940299107166037088780136290936890427389621584394393752018475777345151941223811859507213536827477677026674128505599032314963391441613487547140267521649576534622256248388890468426973685637061694676333342989268106893237920955471310873266735758375866487558890007580558393760468909735165584247697023529845116224721061387852763858441947769894871126623558499906077124089466851868593194411223354825921957671805986663278085817255762487252404348274533683830796840152881756547230359846685610539718076578167530993088878328023673462655861098064970063377516213310197600777184238945544868262219051060006128499418433785898555055094661613704379765501898516608029178036181158262332372919732785103081463785885959750662207872699561766434473646188826055408335639380813265025173885668509187451747325642465478391082774043495957773015310159907898085472662047885370476319695633184115126126059010820234294769952613088630987108341356985254714983407207399935404778482017)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [233350282811779697685083203,6302376030178023623853232701517114998194579704691853407309,422945295272985877172948711810303467092384642367709766228620129370,422945295272985877903744137415986770158654328735628988266438767708,28383378341059699132032793674268135257986914430943335165745949624862291037,28383378341060904384620822328220997421947853965035273807394995441461671022,6302376021042255689877630699441745192933562574868686615664,51629064364378158745363696960880301874348554935697174613505137,301051014280030657893315701,1911606726310358863195545318518,6302376022870515437198718110498690834613164606412190692471,422945295395678310085181557761650371283150197449297677544517317752,310731128745075742011339904,51629064424252592760359015810188203499154201626419625517692033,1257898212319074416781253981316,10142413167927702076385557813441670,6302376021042255689877630699273363584858845420058668479623,6302376021042255689877630699273363584858845446446947546249,6302376021042255689877630699273363584859458015161107133578,51629064364378158611477550688447394487161300443829378212148364,51629064364378158611477550688447394487168679141458866327827597,51629064364378158611477550688447394487168383993553686975329423,232516635032900829040341785452283265690413025551236430164424728280693584999568,76737593989387827912818567539989787634020052411037965876507794,30923288401480602067998534338789278149548761858839720291104082293447767187,516740060063223075395271800873696505959066225028119512716623328406,28383378299914651982463596856968172077361562275939664326139547596467516570,386678485264741136770086115048948673289376828712639123693039877479051165488652683913801564814124799290817941667886238,1904776276619356201200359281490345952821433948008694447685934878929745545689347231,28383378319667938896909149840057824891661339125699249236810746503554708640,51629064403302333547444844212661590797875408202318196312945829,3464767860885732993878579938725099411439643497675613326327727747544234,3464767860885732993878579938725099411439643500093464965556986096956587,3763491271455481086051918689453,422945295272985875345224095239761055638894290420292470083337630894,10170087257672483630884541488767325159065695418,232516635329511255029340732603801996194022698731530083946036954504607318979782,6302376021042255689877630699273363584858773373459746829630,51629064364378158745369151448853470913274946338791510836032843,3464767859881396776082010378680755009883044549475856062325335883298131,422945295272985875345224095239761055638885819969606951516345251157,150207221323013632249483285530241537395074764659481890946149140069784488657479139992057190,45941488452096869335365144553256423940923530635189036845445988742985987439,3464767858876300305799699720883890883224766581612243146379426394322311,6302376021042255689877630699273363584858773382255839852012,931804086586963715116887564598599363261166002499859951032068790497983569506255950814305636532716705461759]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 89371458060885009177767262484847875787187750892379375602485900333313853856027634394566018221380179886271157364186688521396046878495185810039610375811104501296167290545874853248493438218303600426058626632299672974207858315939494484017569796250786616687084961925571412560815618200975060646318350817926322227992910074180940407216672694497126450989790188406263302835425687830336159392929643437021023727393415364538856109191262546745234472072078869512979529513987414925646257711879920088093705110883131063531433444368106771672778313898882971882801182460414505490676179976843652078408553369532737857037450874929862064991989275094812791281873597052147325188014060082547125236427785484893080574079902712707503709458610498570222656707306214898250499091700187424687653368197087943860733323356904291041127353735200696117743761859721742920804931670362189991589821213733137684224245917248926597010903150750574716057302683331619805874203855041921309648104488620544037454888262910668994501416067784409258010518799676933696216481233597685213948430082225012721817610274552661630691584374627197763921317234424861508255963762631273460731455290083795249419507636736747337408368315636425529676131211095039406762627132478390965299790287457300819515334717208242014330897794830879909971397472788218161540684102356139630235406337797525007262550526487511996754536413853343004819837990748520775047109068396105884977965633360901301885078454747685562725814733219124513099159259941788567195423992434774059858582531454106675504107640790973614373005186493410473488735182477303106661308642999320653842249683795801914057094104848148152677378669946047060553852216931720544186008272184775039011746196109440087489113525173824966546557923882237198600550110032507740249404659933529796791930693137102555758238179969813139356402274896647566977856767521232026215844761125646034965556171955336503069900033687548188846302191565889185543380668154778931582056147573513678491517380406033251570596425247610530990481722436515957710021638694963327759397734939947171591562691071825689595197932227471923879900270043376942470525578710897050494873935055757294889774878443080324911014972924418357288704989887847287256311486625914731267867049143149298062452353462003556176037126665694666420923862250047545711489051591138526828043614935275067800641795058710169875717120110230005199565805621808215771122540665068000016618134661724422503372756628348477415717556030136662944094614795005840957794153993095047872122661557108650254998634589182162247106580515461796761459370579462798717463770168463831077836170398198379111111161608317395553698947490771945237427333675805781427586606317976171862354829676700351074529703802526577221814210640884189910699738303571031702388824973340059458613637888274424795254303314919085116998778884553674523242572527095971914583503164172335732732037795065218479244097795747710807962465366081343886207745216987440866529159652754096460023358558121527318756826458637480729921132745771468713486306018042309206574808363440309117841715611700108123921391420462082414275204940594792794384458035243451375136184096235754548371184332712190220640629984)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912720993790860323274593044420534146703826401079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 312 s19 13824 (Replay.Compact.unpack 312 13824 6584066165821772495497470703726019938407747053479460822116797732779498412850089097320297401853123857528904852139976285833819509867573282096386056874116385619828619431596978482284047229095503344462893850903988764427773205272254645515303434415740126664511173706957210290307788614882491405371834441168679796899840369821883292208455237347361566033475352980851360806606825151565385862936982056507582847514367226382820600236551712101156220087487898387661345914569176737921626656304252988441598599989722681271899033919749143302638526591468478516992607416206356887696029587529204074292268102324870248908132736255607269543937265629670996449925263960559119064180755304869760975998405459101221673267354003252342172529074674113445860575485809682836322347464437211187405545164998987571820807740807434669019177178677559549677992795650335098853018381313557668454474321380058720476123391039497736037270893071922589332714883641223817888338346970745560942189849415799876573849605359750988552219015139312466111249999506721601552867168106985963020359849405878091521610558277010227179454376886342521719080513633334143864195469143652852054507562156617697198253927875909941625726645406370855531925003127610169324118940277380491481038403964181891012744711083506473292794170937767415024113547015226966149249366519191034063389590539749980275759829424545624429301175734859490859677355016310375034120199872458962575305155175986925168026812140019065136663327028518085130468720038881429940986271434764378108771268062346194953956339125758840475756435906816251188856304875213485738114108815932623535087245127218852240988975609901946324479090293145055474646188511014340096095855494204997173944557200451671916469750332751582267827382118071430795786530045994201656119225596433777873448)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184078924599740832260184513220534517616457991424448373354919134423416832 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14135
  rw [show get s20 14135 = 238821184078924599740832260184513220534517616457991424448373354919134423416832 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have bit10 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (238821184078924599740832260184513220534517616457991424448373354919134423416832 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=125 ∨ i=127 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184078924599740832260184513220534517616457991424448373354919134423416832 : Nat) < 2^k := lt_of_lt_of_le (show (238821184078924599740832260184513220534517616457991424448373354919134423416832 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184078924599740832260184513220534517616457991424448373354919134423416832 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=125 ∨ i.val=127 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
