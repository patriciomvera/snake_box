import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 13745036271621) (leaf 40133852274697)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110511187435657) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 18143082831885) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 97316510998665) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 116008477155459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 99516071190675) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 47832447000599))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118208171532435) (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551489900678) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 101715631349911) (leaf 101715094462601))) (.fork (.fork (leaf 119307280507017) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 102815008776339)))) (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 8043618172539944263818))) (.fork (.fork (leaf 8043618171440365453450) (leaf 18143888236557)) (.fork (leaf 51129505521691) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 105014166282383) (leaf 122606218076311)) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 7084274890716363292816) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517413499043) (leaf 125906229436579))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239724199971) (leaf 56628540203047)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707362447494) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 6862972516324592599178) (leaf 8633913990596238000266))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 103915728511141) (leaf 130304007577765)) (.fork (leaf 130304812916909) (leaf 130304812884133))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415))) (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 131403519221927) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 132503030849681) (leaf 132503030833297))) (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 103916265447603) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558553) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 1531963) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (.fork (leaf 103916399583387) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 35738222026781)))) (.fork (.fork (leaf 68723839311931) (.fork (leaf 33539064504365) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100905971885) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 34638576148527))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216705583) (leaf 69823216672815))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 7084410014100092207262)))) (.fork (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729796874311)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 128106595147913) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 59928820162635) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 1728595)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))))) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332689952801)) (.fork (leaf 53332555735073) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (.fork (leaf 123710025212065) (leaf 123710025179345)) (.fork (leaf 123709890961617) (leaf 123709890896033))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622460577) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808365639))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150666052578913616040))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68727060930661)))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 130307497500845) (leaf 139104127393965))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057660081) (leaf 132506789224625))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896947) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 16577896691) (leaf 16846332147))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3211535)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3424537))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391773) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3309861) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863)))) (.fork (.fork (leaf 3326247) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (.fork (leaf 3522881) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3424613)) (.fork (leaf 3457387) (leaf 3539307))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3408241) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3449251))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 11274616839) (leaf 11275395112))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 14228185172)) (.fork (leaf 15033491552) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 17046757502) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 123154966773776) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 100065759117336))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 95668115193886)))) (.fork (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 100066832859176) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 100067101294636)))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 100067235512366) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 136351119769646))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 12214460470) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 16643981391) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 23] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 6, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,46182978195468,81369497767949,310099059052558,362875617185807,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,59379265671192,59379802542105,340888606314522,393665164447771,464033908625436,393665701318685,464034445496350,85771840229407,94567933251616,94568470122529,367281180872738,376077273894947,376077810765860,57720213542,62015180839,62015639592,57718050857,62013018154,230919187501100,459649822396461,477242008440878,512426380529711,477244156055600,512428528144433,459649820430386,512430675628083,512426378563636,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,239715280654398,239718501879871,459650896138304,486040249208897,521224621297730,486039175204931,521223547293764,521227842523205,486039173369926,21745864776,25503961162,29798928460,21206896718,32174977212080062009423,208931102888016,208930563919953,490440443531346,543217001664595,490439906529364,472846644777045,490439904563286,543216462696535,208932176760920,204533591281753,208931637792858,490441517404251,552014168559708,486042931925085,490440978436190,481642737930335,552013629591648,34536448719079703908449,244119770468450,230925091967075,244119233466468,244119231500389,525629111111782,512434432610407,525628574109800,508035312357481,543222907768938,543220758188140,244120844341357,239722258862190,244120305373295,525630184984688,521231601340529,521231599505522,525629647851635,552019000922228,525629646016629,516831405510774,552017925083255,31947657336,33021399161,31410196602,31409672315,31408623740,33021464701,31945494654,33019236480,26576785537,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,56645750927,302267762492004626020765840,274909317206161,274909316681874,257312835670163,257312834621588,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279307900653727,279307900129440,279307899080865,261711418069154,261707123101859,560817778692260,547623101763749,547623101239462,560817241297063,560817240772776,279309511921833,274910926442666,279308974526635,279308974002348,279308972953773,270508584964270,270504289996975,560818852565168,556420268658865,556420268134578,556420267086003,560818315169972,560818314645685,560818313597110,552017925607607,552013630640312,379611858025047785011482810,25962752060549764298613802255945916,25962752060549764190503218990452926,309522645737434884140306623,295005647204103767823323330,311907879299243541086212292,23909610725211147210949,4026765511,6174249160,10469216457,36780085451,38390698189,40538181839,44833149137,3490025683,4026896597,11543089367,37853958361,38390829275,41612054749,45907022047,129756600832224,129757137703137,120959970414818,120959969890531,129756063437028,129756062912741,411265941475558,398071264547047,398071264022760,411265403556073,33650680691584670011626,31289353326164871090411,33650536567599693697260,394124871286943072905269485,33945864629959086248174,191337842970863,186939257491696,472847183614193,481643276636402,468448598135027,481643813507316,472846644646133,481642737668342,508035851194615,503637265715448,508035312226554,516831405248763,229719520423821942130184444,110874169597,86178107646,37635807919851809476864,379619974628471217820340482,257527913381994995692802308,2079965361398734984301899256070,3179184782133857213496648732937,111947911436,110876397838,20203726429766389912307142815322388,114094936341,4209126706414113260082641113366,29856974723800339790458176694391063,494455678061052546466844953,23041778044314926414897535674814747,2367220645020199975997378335004,2060145022143449308805405741341,2476152119350389026202514690334,116241895711,116243075363,301056917940763964056211749,36750364204313750999336,20771653705709708026163038458679593,461828554846805749273661739,126291426936989628764777006963582243118,84567363888,110874038579,308311653576219430940381493,1709784646780773366659653855012440492937527,102284431672,3773395991840173693419877044537,696981374102783336584288512231770890441018,113021522235,696979375635865440794415236090395668844862,83086161844304760700203810415336296769,478750269027835068952154434,309522350427382525748711747,2198811231504886504404969623876,113022505285,27747218134252147839303,2535609513438380717716632736072,37783417958417406103882,2466236504464184582819367489870,170161387127468202615645079795671437650,20771653705709708188292620749050198,67797605706495997883648211980384342362,3070244840157428127491185906012,1992894264339822927009259099388007521128804,309522645683402684265075045,20771653687573164220604610439745895,83086648552810605844948581005076337001,85080896402656397139494066357909393773,302266581756288517379789169,309521760077484981921517939,309521760077451992008266100,170161387157184808187556202357419348345,102823268730,111948763515,301056475002715806500065661,309522645665370692764242304,309522645665357482517565825,2535609513290716715134036709765,37783526058004213338504,111950074257,3783299521305122734857978089876,20771653668229170118764887961440661,193449531919818659144962454,114095002007,2674044785940832235261180187033,2228539926482603772240298643866,3367459260879326734260856033691,1881880445346907620353327534492,309522645665377284733538718,2466266734841771506305476989344,34536232493505190302114,2535592586705838537843216519587,2535609513438380695726400180644,2535609513881156618677163889064,1393964742453139244577114759052521990459821,696981374102783336584288512231770889916847,696981373615767788967665741560503438676402,37192960000856571285941,37488324078818037895610,3050406367162458202950262493628,309522645611314291016176061,304685908918637764114682303,36602664210315653419457,30830530399284500837764638853992900,25151356598886822673028006196384197,308312391481982579375968710,86177976775,301058836456188620449812937,70456386216624323759461067773664432589,111946928590,115170382287,3179184777706134175467579642321,461828554846790351815905747,116242420180,479948568225676996370371030,4288379048182891887777912721879,479958604479581744309408217,70457359891139638563532955323616924124,110873776605,3060266366442401038075685769694,29856974723800339231959038557589984,696982703006230821012279327862065770959329,24339961175909507221069350174233058,25475914766627096899847914417197539,696982703574227489305465605738508566008292,301058836672297609680687589,114097164774,3119720129029576518541408604649,2535602259293131190784249074154,195868859424670205243167211,276870283918123871910334956,116242878958,25475914766626949163759140548284911,30830530399284500837764638585557488,3763492480676610742045980365297,3783299521305122776637540635124,3367345621852282965716307153397,253892933046530587658666959617190629878,102821302775,696979375635865440794415236090395400507897,3783299521305122770042350047738,2080014525801965732134944946546010033033723,3763492480381408725488492253692,3763492480381300654490599133693,25962752096817538850997489246409215]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4887601073112600526095855778042716761144751435140498192945453180601548968086317548347243232180128107731499538965544628329384380887997196896575989068514775071731024870664935022501029230088502571879158124166913701571081995646403410539017280710064986032940113876690077124236639575398270212728805842819374632744525877184627160154965644423117000305839682534702984746361450358821977621419853579209781288338698166496864913071278543232101375040102335188227960897499448714760725088657751611344313739271347137616424132651398248890015164135029783341164705335801069540854515762361095474465256442450286203914345035293302817625104343642462382391511690636579033013505644741667212105710566357032750547762826212845534393129786459197343841857782515034175325829954132402484827278950802737275584614256194754217058180109252993649504935933186878948280078852879765206575250148438715276312481372195247696285923187573205297502791181807415403664639493621846030772211555671984135836193520045313028842181896421290447295523792430094167861650758462209520109030224972944460811875059817805454093866442910821343597490853343038901086955502187670800192337098811694084679772825056972570784480900817121861078116728512061221414820544582720093178398640568068617282053008073404634569593601065519666533572143584134082067660009261566999016640155897308207968015101068743433993143048321403776740051793393586310302013648983875206744636108527563424417329766560269653411744682244602166335062643077419068129400636786807938586626318469685047990182987529563070566463989356556924688292171331345514074692843193328300154674962977657215153563959962923750593476017639817306082766851874000257306241320290192132675378519602660564222084190501246440812334607599483470662176996086929542749564143518583684609393543323030051605822394552286569556939368531549282484421658578697699100536082166791720749739023274274859939019400744951337631261387712688050494342255448552327481258720265999454763368741441023458100423371425390562718772353590835876813467799091728795968515443671732738215008693473592354773026454458847162304129548708226571353482642551163431000365114818121347071707712090367767754881035068378167671390079939911462468464658590228030722359533231135553709892688344570835050445683879730121604736539883194039074467063723278916754076057299488202637767104947474597635443666367412744970310013362934010799878255190351830958116911467631171537311916993829951386414105471262085746403174031318791379669564030701751820569375092906065183621464857847860366908309364642322169134913145540532050238625824229703956118847261855813346401286033119574866830977936411233541135078306306127992166806589702916038370087437779844694870293034505429167975134296837337145679933566331261563659413574311472130196894390270913413674327114214017985423319112763104611567190650697939068690452012888349571894056037484533667258838771980681082001384516957359745124699209065401219802675282525985742266643458305530137601273486515040506459356403408163309297067492383544306663935129297118634524233926677656184314242202320407704358815690176813594775994800554541970426779455941141014096278077784069689203801643741755292293350939586606911166224298988607263343025997381182899151000114598321057000074651776858761032098284210427939479251370967186385241250473423670725267051621310742141512066154837048806460868337839151728922673476397890912048352849230859590505845074661547683961585220929415384012606360163340323224219238626828493100238313740897769280884720984978793468936604793038167990426729205436793296006336444708951922538302552622193914673376379242212857192481994859346581108212278569177484553846790476500781857787032744906472720835777819162831850475565698770069595349198862101433758348389796403955667741274480434820052061576462862327993605992719028044407528786830213007964064319178378822944435199456463887712806001347035318161965421822185416361381051254606968954058548637643799534099398797365933683380419069605295602525269009297544214531718429798455208198314315121505997912179879798549395375866274501715611437520591586125679793057600853171135641347846734646009512756680080168547514927606381254153108469425960335568440448020344436176446172031280584267698911267192595612994304580368248688810237997286042479162854692829910596162664126450061408533965680326439730209524454755563164194631581382215730178)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111947452928,3763492480381408776077034000904,374776154674522877107835402,67798417171261757632956485501488140815,127895220370994013727906730510039206600894300754449,257527470516024240295744018,114094019091,4080405121582948001594859852308,113020539413,109799772696,2080014525801965717620751525415156205392410,461828554846790343225610779,2416716485041508486718147039772,29856974723799011120428926998319646,37339633152170875228704,3070233959825105641224507953697,3080149569840360739476367479330,3070273863969513885511768936995,309522350535497500080345636,34831632655246777520678,156867484428278604078075700368811659819,3624823851101936661010415194668,696981374102783355927101626065837685215790,374784271350003903954096688,78749331161611606741001270005967066530932979933457356650418743,3783299521305122770042350178872,70456386216624325530816945786311742012,29856974723800339718409370964759101,379620269776376397172642366,26043881735241000870702729293337162,302267467254038449236808269,127895220419994674564521869248765150071068923204174,33649779844097590301264,35420667275173707649618,26861378024972473799252,20284846164662158320711406885868119,33059484033738884518489,3773371812585659403318149386847,32321614270791040504418,3763492480381300700669818606179,696970071039894946381681397786508253991524,696982703574187872805471228394173193687653,25962752079892577412450068075024998,3763492480676610709047746138727,37486702611429177889385,459410703171527897864082027,85080896402675740690495679971961868911,374785156793719442012574324,2466254643221563339705142219381,2515784337298990773601278628472,2515783127635229215284381618810,2377133843235266624495679705723,301058983453581488350827132,308312538371269263399064189,278084522940468074709783166,2377115705658155273129506902655,2466258271770738309985568297600,170161387157173928150219454293667484289,2218641246004390487587191788162,170161387008599358048277781373330395779,1393962083348219515827363953236592911716996,11419359170176116443972000213427214986715075205,20203657091823791495107324100743815,170161387157173929478096797224603488904,2466254643222374020623417741962,3763492480381408751883483222668,31073919300019439943846206041920141,32174472690159777059470,30108185147923100734095,32174472685761461818000,33945288098829449794193,34535655962384952005267,31584104822205959606932,29517817271173190390421,31584104809011551474326,29517817271175069602455,29517817253581004346008,30108185147923906335385,26861305980577678693018,309522645737445879256584859,33945288085635041661596,31436639013189729227421,360275537912893099765469854,442483380261475680100225695,336094069753274360757031584,336094070185633119124132513,355439244338615427194229410,423142632894712303955415715,423138205676134613663027876,253902021312832249476518567,372364058473490014717514408,3109856503562975099229216084649,680645825512462633388560897749691210175146,493256788495342665231176363,4278468280955347790035913347756,4209143638755366494641562391214,113023029935,105504936624,475112864947218479671546546,475123491568991181428036276,106578023093,107654648503,484794307758040261008233145,484794898125908214825685691,108727866044,489619974782594029768020670,109799248575,109798986432,282920816586794549789332161,282920816586794547641848514,282920816586794543883752131,282920816586794551936815812,282920816586794546031235781,282920816586801150348759751,282920816586794544420623048,2317687329479273182044364214985,2515777080644479513137025127115,2377127796244516922344565117644,2456355958758781259940256551629,2317687329479093038056585040590,30255578934535570723535,34682797512225863111376,4863988760683451091,25680894517037350785750,24795270626727871910617,25680894486251025208028,39845561740338169025246,32470161148247404024544,423138205676125802537521889,1267804147680352996499180032739,37487062721259959587557,494465713594297782285439718,424348016056649290152481511,24795342688717003559660,443690829170483356947780334,278084522940468083568153327,302264663006639271734514419,2436534410725430145565474788084,3819512132756706038,25962752096817538851023880478266103,2525695107773648276458404778744,2416739461273719756116578145017,37488252071820866032379,20447046011897116604632826269274877,5709671416650001251793502589716905819424723710,220051213280179667255104255,1225164080639265308563295647133319346524929,3763492480381300689674971222786,270825064199759061132022532,183777976401605026627982085,3070293205454462146271476519686,155537688445777277236064237862169875208,25962752021863400147115333083206409,295011698492852656843920139,302267467019816075650634509,3070244848421623515705372250895,37044413121220783444752,1049896470536797712518548263700,155536227646776834082517557187716584216,1703608617503989227955391042329,308313128739137215874208539,308312391481982578569745180,26714110365535969743646,696981373615767788967370575634328238166817,696981374102476294813105850433238800831268,2466254644403037698934866973478,411048357058066173695497000,208709403989753979929430320979849417513,696981374102783355927101626065837685740330,218840368692951995351569196,257527913490109977001726766,229723652998950395410486064,2416745504574418062178744144689,2416730997464582686614689026866,3763492480381300674281539539765,3921925832277013384419533460280,37783490024808610927418,3109858921414632362678089487164,309522645611320897482625856,4107742508908417857,295011108088942715088802626,2535609509748491449034037269316,2535592584787124932802786136901,15172906370813698856760166757700425,36455018197933184127819,2159214076980386613862436442956,35126023839124121129807,25962752021863400093072131648688976,914746799889189085788320324952080806712151,11240887867063642683024572968393436269821301593,23041728512206245164304390127391581,309522645467170511610942302,309522645467163914541175647,309522645683378491520422752,3109856503562993133419739550561,3783299521305176813237878625122,290166990302589735440487267,290167582453918325531743076,287750321236831137860653925,1285060426603059688532028642188305506767718,3763492480381156550297638572903,309518217906306064357266281,304684728399169200084915052,19311171596153290128352630305919855,291386101481408735602807665,301058541308287839143498611,2466275195846841256856436085623,34093618750726335107964,207960034568794951560467325,3892234614885201898028365321087,170161387157184803759653009348942369666,388084079850297963568534403,165508926764074111992477982047583081353,1393956101173092447338212323479291717489549,2466267943767591037377671598991,222466703393909317098967953,74445774203715787254945616538280203154,3783433726238289540885537297300,2535609513438380730910772794261,170161386850106764802438809541972071318,374785156793719442013098904,3763492480381408725489834431385,303470489178662211870266267,309520579431856254428025757,1361292982525125447550667509570521130439586,295009779797257610433041316,85080895838114635599865756829499790246,33059303711606328693672,25962752096817538851015077942563754,549939509884731427354822205739844720661421,577178715886279451109385750502753301631919,19797493857452180447155474391045043,3763491271455481086042254513078,369472147035065,305893801954896804196717499,229723357652873638582653889,32617194543530491057090,3070233959825051595825124316099,1663987281658921707677504771013,3763492480381156539303864472518,2060145022143431281212756726727,2535609513438380704522493203400,2416735833167915194939288622025,4288379048182855850182652728266,2535609513438380717724418380747,1393962083753946954197980196440429873599436,1355848464654430051047490749235955831673805,1393954107331098769964994128287784670335955,11419337388782131897354842800958490064970847189,2535609512847994848568916415446,270830670784978366701147095,2436557382677474330519436202968,25962128096456822802563099775243225,2535592584787124941598610723803,2535592584787088910602568504284,155537363828188413600471696454991483870,2476149696628070683185024570336,302264220284781517201019873,2228552017806835285576793920483,25962742176372263129407868882031590,2535607095438789189509510108135,34979170576848733148136,1393946130908349612467946705881550094341097,272040631477986096472167405,2466271569364566459110237279215,11419364598742845947864640156965109543256462322,37487819466748268155892,37488107906035924112375,210376411585426209400361976,285334093019179959473771513,2515783127635283258479910065146,218841106670827709916255227,85080490189924980418096507144166085628,13827159004460654736820486876101890863656539134,11419370059877689381433047729333204954861802495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 130040612479730139682651427938823457341496228341249966193795743140411675906083313460128276444626069464971711956778592994610189833194530775197680830809573037170977732882063609765401541491581857206582581696221108653259271035411218756512847615840023651473117076997909634806409824210418828063563305042072155842913933396481956847804989649277688065039112159035874768363589326092239314338721787016089970354204213793710550412506401603402723252296095614503291746164057512923591489503392538893796116031757493649233098462243191920164292800808588503567516479868743314606184293449179151131352100343623729494588734309120841523484150671458918881114945261969925494605989181933070979890665489638785606252361785637783305757160044340917514440531972459522071254850002226888336015831669244078418648509259570361676426460416859076994806885572025567752728142826629520018384520269350702355941901468459508214700463937285593094445647515574372745700931449985010836145626094124870930118358455225466991920213293297103634380683709702273481635275939282852374049101758725539295571224260868067834142941222319604049537479095857710528415400097857449226924742232686191420937382423317439240991976389059243016587275246585056424390984775894399866111334805047200283960190489564696715346621755521059611409169293970519570042855477730428105417315946008720279889733785493847893586775844989068175333507929000825044452688513248867540004763808696488229317523414503827754119972254006329202766656269483996279181543881864275114915674863745300794612460206059213195694207095533734080838001127317322665845602896591287711380464542400363329267732207883395170698674523824485109466704996241213669010736310841373976620908720761732766217891493069369225541410839026720154528876342488942452429808127110534862182515739231999212485698930570210523642256989170511166653371325522832692140974063068191199628388312392702117362491495108426981671706048641467675929759609815204521203565567947330876663760563668472858721211836281898452697147934332873829691226867779914018875092571151782320904947758473062953869098474247270531185567056819036875688192002367389645257247138944605285545889601587115355991532662526400241910995101334741708457978958571933865803588167478098992440559581896338767203264235934822153687808230357892817030721586591083453081159464026981736225112766271919147439884990907968400681555917674059465398494053835183939755342902999597378807431412031639850852608616999824715785737237761820846026181720571843411438188713746099566185176085613659121767784341256700630883889543443049940298239769304535189632471943640624803126063844842431198132528920444158171224197779601997866660143273578432584841854507049924600759355158938257664674134161463621031162192132194903385085339352138479146632852829621308212968381635625789465929999907842032652821619057598273758747520498410291130606452019042314545200460633134680984766757393546244039947082800626769033073844077659889573363516449213993323134020352711583903861418795387726082307310490053920467469608070832130722490989111992298003417715822880774487948797025978196253805498182653837572957776330257330851691213043556838270021093349752330596534753836642079674766545707057774180924738400987038460112493276230278894374613880356357182135663461136404698398245788805913487164376073459183901469168432017250855115060954968182370176467487184625230848645608787562171015810273811198862109055956548258135956896816754174130524386903409933032645687239555394696292609853053363814929754887373006761793796533950613082183032478928774376740109897516667208691068017162553077757245215670009507713281168614319731819914413387098648345802233363710232940727035524870058047390538658441978810856787359507784189519407002031840266998708478397275020509195218299364059169109031394072871336150043364840287303764760653240463989509677288726711081291480426566805613916981298440793299899625402097447915026974377230975804108234180642760404279080503690651040332470050291979110685063580277784054482749330612161249355617876539211416312811717363575782934188460366590438054620394031025966)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1393966071762413254568725784150024700302336,374785747035484401603122177,295005647204103770776638466,74445774203715786664649797383481398278,36749301299813494133768,257528356446190115056555017,272040779520321841877619723,37783490022612004639758,67797524626382444011397843746247808016,2505882025615091074130676814866,20609275568500769162006658383352852,3070196483124643542324197757974,478752777568851908727477280,34388009943404070900769,206050948077412309664923419522236617765,3169263123504034417097611056167,2535602259293131190783443768360,256319134469677043489346601,33060384707474399073323,3367459272833249254982841603117,90989450219101622767189114682154341345686369604656,20203419380735453452098379656565812,13630789516704225927292148277974070,3763492480380742148762907874359,3109856503120181183866148918329,253908023169185270478725872963636597819,33797822254624552358973,276871759909884328860095550,227305210955813386277000255,37192960029470452225089,30698553024673011176516,304682366134969280585012294,2307798318193863359834839323719,26861720371111921390664,423138205676002656429773898,35421856282648058958923,2188930684470669074485440943181,1663987280330666062377869644878,442483380261466868974720079,459410703171512495842432080,20771653668225480481719766138229841,272040041236183747312161874,309522645521233511772427347,301055737187024657055355988,162181069680248262223097674804340462677,165508034338067274143306388834926990422,2812711000024906160493820417111,1267792054142494204109090362458,8600633083084024112648552952435803,1312287004208619690570958978662070807172188,9087618921352024811390322480583773,1393962082617983458752625578078982649418846,85080896363065285472934564519535350879,85080896432395979681468193672747455584,85080734143368688331677951454622815329,70456386216586847059251190246918001762,67131287827721168169719828957738570851,15612209517943605191394862202922440310777648228,15612209523925131172426983630989572082039198821,180796912904545092915170873944362456166,1034579369467819038841053241083052052124775,2228535088418015971499210839145,309522350283243140362933354,2535607095586705494857716995179,15172975706337559452264304295023725,2535609513881102575485661975662,374791651651070986844607600,2228539926335264039821157897331,691534862065506381993547226121776928298110,281713808976379604833342601,15416364608281867225941056737023114,568767850125938106952591614470014138351862868144821389,279289906552890390252819608,93546141257103133598481973929881635370149155706037,38169241705025311054130782945390270889496940698967106252969144,1743228743095197694121862141114,82218566838479671345881258260471207827063969158340,1842262738935684133750389150918,307103760846097398615807177,37488324114002409985230,766340586492535914509566196537908158398466094603179217,309521759915375181981062355,10304078168249422613473980783989974,1263277700387769802632088715074080305583323,308313128414886849001100508,142243623358550576223581226246453073118,50222282473774241574167292959463649000370903687732502686078192,149553565999368174913347941166700074231,82219369763317445609812387722598224954527704192267,3109858921414632362678088963340,1897341152934200819875929191088235759719420394278269398338718083236324340577244627,3451291179766500402438743444672784119704294731715423125729371632178656,1043081791970971101710241782790877069929086083063267662143912997803615333458073834893146494455,149556162444942948226234209606048028153,3451291176753074721689843475185058728539167286866613256663961542333951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6641746789060860685006947729956174817633892543031790583449652944016228637762094495176132975715341066371682860133228528102983384730402080921973782360009100164374654675834621094901245635629129722768699443119906451813831502678727471801232062532855239390198111326376570485152315167082302904646611121522552663059741474089657523105403863753138060156877618611879499108955949803725574657258486169798004141778670689821265749864153614213067063349248311178863286347630250879617008820945698942873754608880500184756605038903821116279049555861565737271554898604800126230361539726660084061136335069708762953659792027140645618023139207355044935358826539783676486356753311531015675077577669287493159834030188044331194610219525313092052279468380484121456845781825499636681224787424017910101857398908336663338549115335982194748480179894113325293338577561206600834989658648095026571210765712845697482635124580131821013855225001553722619367122844832277584695590358730107654456173883459031070492281681587704513104890532916381857353265159035956851011007147679097982559495546614873374332704053490748178292706900439049895710470216182105970161794783407174423697196748092418800358805377967336596069358413518240698995963062625175631349739127633413520774025206662873257401067790603872561493997586296013559702095882947635474157417628623760313689619501868780071949368293352476943603081158487837371503260554071983396498001976568139706496927530403304828277415320804554943524522649314030165749752556568522785662047225284958529308946448878540111418089900572067354779428583047859587246904576258480278314637857212814409780690671515414319129551092915584546632560041371783554131467215014586006906454206326006202292353118043523375553983522376726711369550308517162615861811245308563294289247563923914278358736940710084917568810470891732331012346139456261039897372992939947489564105596103226746870239310944158335797216407305042150352627696816977131063883501704599824205269828985222764791765947806933351601464808335376140887331753510673626890763615742335297237264956000922308347528780659368944661393185707845614732057291141707929938700733271964180540947630613984124819952780677489266939405268566177109032410309468955149591060210228116658922063598009605794278248516518795598001784509143379723584803978419550949592961788786378048776757997017306699304555226814707724561949854383753440838672693493767255683180018232587016853672314536590224244052474005275860698080571228653002755878815314317042899282926238929403559480184496114162709078266194208359762905647781357932916000636553838786303310141882325935990365411702188353704405995240244242618012887950791910439971859180756477228773031288748549298824519606293555611791434471152373949529027866005099603788908241352758085836694451449821379514374769457722932470367181541313908297788338744271087572326535100448125103193889676246991756971684460179759601947610605815025598075477617613625230301162858102988111272056113945658764602588677676908704022606680200077421501997204001392652761633129809258526045707506343624671368261134710231765537115670503130904867026708976359844494800329644649550189709259280436659028364018473707004059457988214445984714911632775230927738638886036439946074803062718624)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [165504139639996363151977482058835695203,696982703574088819461061451322748981089911,2476167837747515523381427541860,696982698705854903083654755735878830331821,3070244840157428127491186431938,2535592584787124932802786138051,150907894869622587603185731867889738111368883312582,927965128758554053046877837863546392833130854178592712,3451282949229895739927931076091787846566192455389398760442426546722761,3109858921414632362679431141322,272038565226472660842092491,212796772756690750714386380,421294366515094652848229737553021794172848455264917920207875086285,10385851542738602978499239236573160,170161711725256063757795003500927916009,374784418923954293264586731,19797890041790804217986280237176814,299839283726515924628969456,35420883443539787683829,374785747035486605189781495,295010370147117765495494648,461828554846755158048348154,2535607095586795531661597349883,2525695107773648283055474546684,3783299521305050719057461843966,285340734711847580704872447]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1070960346551185468820379102024645019923202942773527718085626546145606917926878378098621905519611945380109840711235800083870209953938828879628795370292283950671541108208520066064603532943436256533291780743780476880578692212921255910091388857935385305937258515385834810582450209759825348506439116774323251757484321569976156556724572741065933958664185900581312525622640059237059489294638160131584330623536474712750853451383233130874301121628067143079854845495124154511873387385866587268148061976610038029944243117831810407257075011805731910699032026796973873617868323528406283821986763199496846573416003444033895996128027497344967683028709132956389402489362316555098879052380506486284838125283985299232690352259184499902297091710055982829672743468316902196757576920792158482588577442221164676704256258230379948921183029871012623616855879527207613869709791270947491468690882405413925108275203824121848040808298881270504403121648260357111424228559370088761063555996077828711637414772337049524852207850903378460182506020447353757404247790048081189709954808385984078791942087237911173230171510343480110259091875114666367317448666158550168886419687673912513721449102043885938056217876861403147508878731992405358274151186667246215010172397161854471420592025167511893038298049220366477519465202441253955270837179307693513582569081915991455927379347682426986496515073911988040160475255219796070014278327802054463494233868917685494852814120249672053139581473233391462479835462729374103176191858528966850092476226861642895355653137013260937062617611384062293573585495221791090045926215981617093144363650921530016245011415693951931187193500861491352279722126903117092959958718391365310148684742836589740642387615286683807513350336490040862745017528127157300118319738965607984316641155223444628120670692285420949189816880756724505012631442486097067587592757356940940980943985414854341920320635717593664787193465647984136907395829473420047465745722228170779073345127052255340345155873859642631732055933390938619261044165936161027491364630290781385975751603160528637126025244336070187391352093611324421297989291203541141618797782075842515997606141685110797182553944826315307793180413903180274060948336200446456478456993566415770345519282707905348391821687940929681396207354605903069222385686607290878844204147453668096838665556861237275458346768405704177625105588643282941772529958980704353950684003720678491807739844819382725651170993901588578339781542375476713240224356987521270513145714592979787159507271677940957861588652343050029436531705123784300057536499053950407841781046517834932933429736200614503235025731238860324987832309522651769549278721752890982010052639729127778950658718242782020645594049218213079454428512753114131269248258737413530890974489297775079214066930021351475967274315780838517334358243207750003644823632099008823483317607375913262120769578344459349774730778017677232541726230308542833884414303827620827393437970973593539102741376692247035520480291746843733282108410473480408)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1306833179064121069555352740368888683042818,3763488851832612035582506211333,309522645611292308568741894,309522350535486500937537544,3763492480381246611295070230537,379621450331966117467985930,24502408684908899866776931010025484,309522645737445878182713358,165508034357877941549331317120837097487,160191284663678515975019082395018631185,270826097595949486737201171,309522645737434879845341204,210377887631196877067917334,22433835080338885351448,290166990302589733560686619,307092838896284331993405468,290167877601823504884570141,20203696714369596246749858442811424,291385954105731089848113187,309522645665377289028507690,2971186667866800910915966474285,2535609513438380717723344640046,2535609513881156653874959259698,2535592584787088904016773519411,170161387157173929478655243578397431861,84416120086088964778120943507185506359,25962128096456822802563097896196152,85080734143406172115689785660422920251,10385851605610567035968202602879038,304684285785520993186748493,5709682299035464655925693369731698959655409742,2535609513438434796092506740816,10304424798714567805537474441615441,696982703574168036743981425095202143475795,275666523384999464892766293,1393966071762502398335646880875913449576540,170161873994436420517592073447528208478,94229993567,1393966071762472687780312526587237726492768,309521760167611957567559778,309522645521213707139389539,309522350535468914121021541,20771653702075403430929383030003815,2535602259293131190792571590760,2535609513881156653861535979625,11419337390112333448800734101616574993733523563,220051213172135061398165617,253902021709162212166834290,307093872184388361979369588,203120790380200595991828600,29856974723799454220641849069541498,2535609513881102575481635444859,139579116047406914187329197901857014482057622165630,3109815400085126236027799640192,1393966072005891313579466925963280465008769,268405146651481248755062915,3783299521305122741461758974087,295010370147117773816502410,2535592586705838537842411214987,2535602256193555731454431828110,11419337386788614432134642272376348019573135507,169496773129572119229179226379345205396,1109328481019049873395005069464,305892768721132859352684698,28042221911050895464604,20528254874855282574207460954085534,1393965406418209002295562605060030373042335,168166327991122438032562724325834365089,1383067061293505664172038543854436812232866,914746799889189085788320324952079732971690,3892286588954501474704605452459,4011128832725897981094921377964,3921997159638240410497545672877,3971514761209655621493510641838,3892286598695391283899966691503,4050742913983030149891693353136,3931900670211633643501377427633,32129000735384866431295449568909490,31885611839484597423848291916748979,914749458669699214114196137807873013061812,111664239264854285348731183386030512309,914749459643373729428114477731924622383286,3921997162146781427337320994999,2466267943766762339862671661262,19797493857452180357076884233918686,302266581756288501004998886,218841106670827722264287464,11419359161532645896924264760343781223819024621,33059159596418252839155,7493741915586260765646334495643692962712590581,664292329748109851069134687919590429300982,5709682289066254677631677231211268719076350200,411052931922660649335396601,162184315222353895374032518914072779002,25962128096456822802567497016449276,11419364609377968146825804879265884638016706813,22067737062483081221959263700818175,2357250631572120734163748755713,61387797081280656352832286550095536206627798718722,3070215825937757376390993778953,26861594019615182002443,117293357210999854917371566770408546053755241863437,274490611761449387114373338842778409233,31879288760580645820691,1017734208349350511941552503373588402169571861363628310,22433835009961551108378,309522350427382523064326428,111663427324661520451253970002671442206,309522645611279106643564831,421287737650459802626882940501089504074561734435159804219105220896,3451268133060015214223330334572092896093229098040510799317341649508644,51426725787409643875351921447886971677489399303678908292831525,31436566948994058131754,696981374102753636903678039636835883292972,170161873984518391912143339067075205426,309522645341069726071626035,9024387426292149115675112204876121785485342576423749032245,90989450219105611668418170603328744805164268132663,309521760167576760308504894,93547211899800236180552425447189015313605111060801,2535609513438434760912161184067,696981374102753636903678039636835883817284,85080733578840224238141605506566134087,308312833789489383155112264,46773672863008129773232949350451117808849588754867,3451292825271327377010560269101368919306654244776469054426481578383843,1393966071680699228647432566097797044247015,290413121700411678683651804464060028429456255488743389032978164540363322431984,2466254644403037698921445202418,11419266568839606306596845910749748681111411187,719028062773856115516054404474896630936200149693038911289732322940941381581420110464144369062021302589951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2207569010104284271615504706663274578790741881470884148760581782992978892192900573484968029161599644839079167261861305961367164721825555315735702929190516236143818283569694424963802605543152989917935493938958247143769745943811044191038507426444351147543923034743633750523679978759952305390629562803702109046171794426405005675514561988168760981828753535220064421246203309985612320856859752584203301473132906987376184051596209815567161273174386706425426944200047629360408456480304727630332948844483910746901473521603606699773620251312805386898693011573042383376942054069214869344661353919105917625793530058000187353131307532103470365005617055867356560380513650085294499826805685319585480754366750855473866052506361767573122844254364411537219635928226243136592571986973609112535691098699769088207133462477982902206396144340503726578210195401482583642592683212208841708425003570740249294714649473227490450091462029770440566781948265213140124260066740967534451225887628381627629434032815222971730038233423160474837774234749591866547245724251483390906751694084302171692383998733127537468881969366582740523978869054660611664137347167003364510045049067182710463338116869473326059858255934377869753186316812110106037913316572043238976969543235108022095744676412658012750784846067464410548135889338007825264268047080811356264206475030668158042059549408260677301852734181947521313543914920842510282898625972125437971354191122537218494528015154439358314338087763761706530830280732739596462796476361556548863218106233577051660715999496337939391509226721262604433063602436342435093241767572031822435370102984390795915399197769707518931080124195706883351603558562175138669141968309041155985429124849067831233353886109312899301715467282382840380885259173887150196009816718824491333417748493599491751182196857066296480390104046264648325495015984906046036248004463150160742530999931459860441123397953910373872418924869767463084725640343465000180667893530763268765108727728922751116292508179721036692989409781261247879893519569282723083539685936202770113777323067470798807114773749974043422936165673321760215928096065081304228256222569892006124463496688781875374142639925097231071001214301312258744584006975364309406943167663157963494218832876607088565880675226266330829803105397043014557312299423844252556507474522645701481424391229962492149588917835614507532079949989737903689783848853475347039137850548987720333537074866889782932274489138525968345437152521166070745998085713915145882351486032735729643313602354550809656278784508454909283469478341603680195747849284614585962074288032269264265723581795273620220242605634657612808102081032541561768438724443990030298721497832411299519964198478858932201772045093369035352047290918715085467558135749528495637799316385275141411041622351708151209995279146265989715812031243000469627884635544457135451710881534216884369157383426623732155560514458272429784109943091479265089583223680687940182952584648845900337921864497545208336394409600258807346459308990326447972633214523539540100045943259113148114050846074782907739416423995558336098274775067657320040673737574552927744459346197530669119928915919741094305190641132267726758787948633722693903751463749438191452634261759951547671573340482790878816850757742767224238518301620882412254336226234100199763101001243954687703937170097131519577800954045514339266607026477933766378664980955569130614049278)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33059303885337755949705,180778901966340172726340392367732038282,3763492480381408787072150280843,16949807849846022768095921605087410016044849810,1742405240112920153143686911639165210729108,2248670961509874850176664857702510758206118,18499667235662476670417514005666476,210377887325057672165989037,299840464462251830116391658,5136157838143883123023565026177178435923108029715430305585938224290573,421297379523927638454996378731944933605130505131898290932292688752,421297380602834431143757717411665272614502681712902971583357688692,30992789678531565876379096182627189,37486918606071883733879,4107749086650342265,1663990909469398235086463441786,1742394606288795417491675152507500175563645,1393958760278249887178221021078019966638986,22716853391916786698027702912457611,696981373615767788967370575634326090685325,2466271567593498765285663087502,170161387176980970845055062128146520976,2535592584787088897419703753619,16530282385046878002070,2535609512109836822241314642841,309522645521220304209157030,31436512846421143690151,1393962083348219533963759860526070862453672,28272990839432255133563646721084141957719063976434715262730630306697485225,11419359140929611962258068730334771789473684394,11419359164855715886386554442603298874519886763,11419359160868031899031806823891877693678853036,36749967916137334840238,309522350517430324744297391,20771653705709708188312407660305328,459410260233429169751366577,160191284693422927431077191344746404786,51426725787409643875351921447886654698347536633736398902303667,1257898205234768078945442569140,3109856503267827205044978916277,15416433952269241792575318232865718,10385802025136883935279261779663799,10142413171556249846133802480868280,1355841817297328231270419952432262981884857,10385831735697826784416854743260090,85080896432375420562882314982115384251,85080895838114635157125884663571356604,84416120086063570990229074940846414781,83086648671663730686843616574586756030,83086648671663730686843616574586231743,225978901448981763002405444864514497476,253228319048569212391153742021470985157,696982702518977619131554366400334152899526,124235132778921410630245824107710448027714759891911,18421373885451976025779508284618478049950407624,927939548242378005763448175676059061773350761506216905,2466261898843615275038140537803,1257898212762012445133373873101,4090226434055945436083524836303,10142353727457689917378763070282705,7850815194895731525790035860021832720237730771,1393962083348219529120825458379667855907798,302264220266747311642549207,297428516934256595875503064,170161387157184809810473328887175846877,28272909938198484896657728060306181118339271755118104710375326115305528287,15612046167785894008101201097518173192289131492,139587233524107021248928040063355519183711330737125,28272977338058523908622363775835485930826897097431684784855329122812861423,691536855420246821218119108112420023606264,41967201255889920465021178350756209015545041728984642558238385517845748733,111663427720802332284543765438376745983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 337631059684606846578573754034789540046576419296582388508842120117004524409957280878934402217557947369079967283226301605441960986110527404769873718328880720762067760282789790490456048735249818347045461380696742468396232519968837689641306723430807025353227630721425474877874255445585372346483423772775058798304370565418448874146187080032968078954523895010284355348322253009326853682792262467285606451403893092190724950200240786298918610351611793418958491683404680490961137756210731555073630579538875118989575954242116630103039209359522042143641029607019082612470029696305449889338485730879153656062972272444874173522920243994352860038240425600441090868161956450241572466492354739574078521424968687921871366165673920058503590993405738031854026794740950047910403961532012598597578814781966627137358875832104332144894690030612036563934415658056794451433214290920322826545034430796463157067162013811121905178534442209811977556985647828104120407508888114230728217394503937945577096391178222564247159705254319187364241107280758702415705283274438914211965518868788991658678915736713472036585138855354124971856716859126958318701955810856185360388599215604504135698711001835598825343151034743040315228358743082108640446689987639407874702201535538274820931809937210758447339423364132761379351260257992790109229122607344285406999625831451488636091874817645057960793032758539143852710179604959070955747761402828124655501225687183756513523151797554914671202343829031276715190863829037282954043801713516343365370859461822463432575649049766322800078032928154039692617572006650644751705778984192837876260551163273352775606280648451272931291699254323209851272510985705992212576162629840319011002877428951944372400831444322481679472421781857484062742164958719170210066066698689102115120970118960399996041356664635953777016401967731911744771990294605307926156698520456243950692941542157025841129109955283812662650805480750909005044798436174624508450382691939637959706522857163453260061911990185173508951728184253215290522622880950232041737762147861586820824423476654108093334223393298338667776475638099583768256963030758362327916840978549440351969959752794860268444100257967378328018965119787735041579090678370483693434328259899361641767451184666270058843150099670577833918960275834136654771816221135969245575615057210178166814376001511942129451699534638578579374053963872078802015841854549842779443941123443033651888347502166003235891318867060124935008730614858449738463057483004436008879039492735901303982916282247358252224522316054138390386448080607316834812075292282055363639603597223432079082465181098537478707143360361205255427025353315998654279170173466533191573202809834476206709512058242333548434338801056989981078182628727751563646221926898398837066668357906410618173979254954838856473515697071934631836308798661849693232605711047704480896306413161306490359634620175662013089769413754084154912420663415704740843133650088492058215396370980157972327731136761154312694512099671090036708300457794460927963766763907244502162610491410228887859716580880012376876142358454852354850107457202095550577126764815292586152404904933760285587622502023753684749673)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5620468419236390715034703530061179859747380280,1393962083591657961967397510298750395096193,421296576054905508959769404770104640580790374135282934118408428699,18421776813010140943421903652041258132202560671,309519988901836724865342625,3138931044100571780500984018766552178211934074235711265961,11419272047920975121443268146823441190522985670,9024387426292149115675112204876121785485342506050709396679,61388109313499483281547761814523914308360536792264,290167877601959860969413833,298637885547795384210627798,93547211899800236261612730756377973348578419285223,299834856075471715239369960,1897367391606991212767731740985850580687937683043874587861676953813785101212753156,1897367391496563271219082720386894486891505275140042846414492832479281183491792173,89159985959291323154117236657325817439639630519603,2228558065830566662230917291429,28272977265654314689390098459436710573323563528674369025409195791445040590,220049294332229100688907728,11329998253830467036807228080120776327254941146,28272977346286046695228393986610359068197169809653473419074316727453916639,28272977265654314689390098459436710573325754078495656782806756428744662496,231610684375673720106721347545688747291288804752155946484512946666976242998758,28272977359459726130662668306109718724001535942134470783939839348569972214,14571306304389968397706260698046060645661118718243239406881159172107803722935406108159]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 600443762669941751599463745796226310153895662712366409524229076141525288012745644231682798017203586329485890499480953767467335782371357440765421905205315804342514418335056172838562471628354651774709013310864519827627415907833036174847273389691721138481019748747433475874549244777739400174018762560007674869184856432086640939203682176688696640964973349646789799042382333964213587163616063891848208196148578884490545879158441950903227561931180652911835057112629143710751631553406283542657684380315559872439868526191858174886684460785793305738925098734074635154635839269287414183637611719884846249085973927779095584210038336278328863007753794339670319775035292346782638237621398569553153921424190523302369327106511985870234707085900481420578274284431772598526280344830282348456120483443996883676650425701259939970290495686144051739879859297024913878796755649762748981342499782062573264467346181120333698938113580385898916081414780788923087617345075803909682292021905022754864866350557922629806082261248505539039006004354865967127266590639787307927486577582864308122500870210528634325222161988433611688419699040425722028689488667612435702488372586842700956651936686351281740120118661252613108217211219783259522518964214312815257532104924345277631764098033202967057302157533216961570429916907663980859672065692844442986744612767202530362441966237586984621082704882843520653739975219995555500855154689902906531717982792704841881586966497685315226402203246913753573141164806638784703080113567895307139716768806318041779942579104764144988428178831517447133193445224380876275280944459909296317589347075870183305220338254333883709290137973119744126527910631967589937602821356915948966469024007074784956871373478017110716247776607583612038833948518722873419066230313697622069821660585010001853976208532652031399325094158697128317240467580674367141079509152501671587330523159169200303694088885723260493211255263111491703476919316916322038133229537391099951684702419830274388195124768690931710932219009554151789347883121614742708392486910195290221181231970063475179869465112403536490000447531255777896004127272082591904733684121805368347125231826232113473763267651564367135282331776460191983044193149816344791248275246081493508080742052541723590091086349866452602949065713832197293535702461829215673469698792057034873477464027032603613234611530711058955161023123020761719524706615622071488982546157641035392405499649299142013089174760922110605349313662454918893468529197639267201356699907892249565579480244233819562018298864622318160175387013464494729011708941108540205005953067058823765152905138745490821133337591893401728556241423767442926981455532333007965788795993572385532304655035700935778829568595835863217686899928889603238197972772621531368395375618461340553422425051705773688701747513592838478706885254973239574384861633122004351347135244299914544537225941484832482)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522645611318701143826132,11419370059213399931798763795453333090491178714,766340952269424004995508163308896080254862078988525309,10705348713201692449763867498728891230413660030,309522645665335493895430020,11419370059211776794283653964235606855527964549,2727453749302971867924244102154047145100192127763095920372560773905763211852914578,421287737650459801896132149060222133117042945420927215298499485611,37488107697127641096117,20203696651498516894377500766117836,165504139649903510538867075387042832343,421300191665505091687889374184812408196646049092018945402287857628,421297580391183170828691618496412353807416950512154048363930492906,4314011118619853611294231490374056149174657716890192165898604145549296,19797979183146072393871284064362482,70000534793192609450552173672731698365014085545671039610525434110074951626294745354349034406438281215]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2886285213399080355708153514635346053625012932426662926849063927430768769161988732291954166860125143507950593533429520166951130416402167623777142613965533803075657683220050401240461746555236800507472024513901989202985033066824000625513158593595541227867758179720286105848547263115646794422891925395682437136738783114660650812984737103291043619373919382174283766769361626660080743512476373930270214030613346319087869252454934292531016827860896600495885721562651093414343907694972198454257748718662077930473436434762613720870238130223465744547406085566884938381116326832688869845697640657797868260513700399184733893826540824405631931905010223571665554367313803754690000378392919364632808929692446413399528253593236236848876231902823485426709323347612369322251477943611638845561780280664195377136794392135856147518089513456206007730309139265705982509712852951614196058124840926352061462324798570931704428242051591888538445504350184419890706216045743081553001208621285963041111353250880207885630620301210928852325121374797805123787777453288457173821853204530048254873718925172083308004014119853760888146568331627891598306030024337280127492049210188012041545640312771398934495516822428595676035058923009870190670880907085919944381355681868056252961930481790447383419306039635672104602553765881697131162215629319890567312251786782903687738763954334722744950094070659322356623671231889643347542695280237149321688159397250210584489676321235143141260695810352124799788271181059083733857091947985823742955546994533064541814492285720400641596600247601161690548395400170154626954571778058069098543886124521555828899696415555770673702018579342741454261326361465045727576577475973235237210142974688564572252623731723394165150133115707417993727782331374574083568257948350326081185705305497111468326150578088505660754540068058149067208792466432727658302576770053249138888449176297335626083283403766206865736081291910092080430508457485596408383238642636002579361545807049922514242431104847255760641758009265352829322028804111855309070560314001088691018534189386250963096244362762326724122758707675976317818182558178690354413410383247808323629973398407254333956023949103362838746475627834897336650900086483331023987051549861645095742222643054667966486878401406307557673833816236297809816375212609403722799513213727856501268355329674026303935518327240726011458918242798169662925900088889206988258657410031855312062861801693249399005289530451850176422217157239460216762173696490507624390783859697673819786954905601314687401509062106124633232678747435700436412987400799921646461744025809456688921273222919255890412063733457964898635328743761697020022961123141844329607749339597850870395357043544413787429919807009088002031282615927283805959967834303968603106972397685342893321280226065424077868647210664609801483088708414479462442470963436163958639057226118176771815226845174202188918555311484523711254550962490663083723351734622849862973)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11419364609377805867747980109156339576523202629,7493665687683042392767060768374501249753751622,2466248598592465264361053757511,309522350427358332196888651,3109852884902137712962876285005,82962296266054513417852209656301926385972104088198353982201953,6277676487720903782488884357148945572778889561879807434904,991013915901493646626209377577836809953435,3109856504005696956998245327005,162184396035038551722666573627296850085,2727453749302971867924244102154047145100192127763095920372560773905763215611273383,20203142045896517683165678238179526,336095397918854265183117517,2971186666981141018193452114129,70455412472758985807693058785398694099,309521760131525973862293717,170161387157170296649817633798845898966,379621155166037741365797115,231612230528615081195913568703290605318340557977092767767880583982251368161739,93547434923585770879613779555518759814347195949543,1043088755103505662581990973228690903676471154310912657206341738575254632175113134401439834623]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1894783001467327024211980360698238363157513455210371981297533486766978799171148123528761579475794942513722966120319602135281007330910827932229015057698827217273393871999084578487827735968077114961494591022411264769952102283827943180047695502849731976124245851468376080181864292339960994410488616473811175457491501528837446148922469250841492026128665648024065674319195598782677744492086471792301333382171233987275005982953265385723541539868220953115340715257387023138294033450817405666436265284455859456064290539422257044060386240222572671607235886105402679117967326377399451354348985065179949074220357251732530163771865171428177922719844306102752766996478788002976852900570807846811718164236469027825008533402741773278885743938941954753504728665257580119256465494641998877369578571730366939388901714905957483728837801580021486510688836742946715883325347060732328564037434855840080385311330845793492492228979811374395692334122299714183849821979230176695202506843631064144858872924208015039931069044085547472760496875833717891264745981261046227956197747863392156118932799137517614745781665853295462895149842241492349679219813365849558434479651968822241259805934283006608937308957729911319849322658128980287283583110373941714019452443922524744097286663302258928736663258445309221956113911353826834562538884385697782959541387126464637892605147316984954035566261838758248273963580105690509093804899077122492248335593381641758069184639976079559248446715007458988307151967432017792040581304047826822295164043895304272849429418296044378390990059107806687277787336008161044992634577988972943842513743140578038478919041594394467206728479621472663644899203148223424041971895560614537239563802507763119222417829906776348145384653599621831444522876745626845165025809804583967292418473986094451408875952462911315342761890547300553880393978777287810461899317939642689565200089217322049021202002122765500617244421315345201693391380123933984021770399545778793633673784010725103810176966406196952337021998638937585008655064160436620619955445140165860010521320456757004540276619085891748896382868176650851170418970929860298379951241530171171414051022023806863817912260988909643022861180085646632880663121888902280310354448687785912599888313365112700901030482744558618458998591277141526960132336840583776944944156427176446456276096350491329968166881911585762018127405419271111972275400326130813213838423468311857890655796923114332490908703554510173131691577604559573121940579234430213400909366000141986181788328870071693168475882802992958628257503831545138992600380733836002680894352910692302995144057143676592799848994832077621124947959676818602613891201058996289168713683789989300934446881410161135241943633733177171310357501281652854489760712932789737830670469896507364699319904830818883044278320624866106229000259588469542973106614758141732701381816574006740428259223952813641190533749725539938562177503131158303663510915358211713898536330899108854090811892216998801446589455815805520)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24340010752750362258767647353643647,15416473547005324375427447540621954,20203617475326897377956381836190342,2080014525801965721247528984259043729515147,29856974723800339592255804840256160,3783299521305122776650426032866,3179160593581084904376504984356,302266581756288502347178792,6277676487720903755260313233747327907341060680089439478575,2535573241531181121590555878192,168826722296956065632335410431887057714,10385831735697826784405859358647091,383170292175554483747653374970550822780598038802735935,93547390327539895908497421593170778891100869632833,199392961962955412395102782254962549570,2535609513290716609567498675050,2535592586410618588272556221291,205410039411397543457488260002176175913466062037162339353747163393494683117481477372912497,25152703707364066454586232329151347,170161387127454899560968204114778661749,309522645467177119419147126,379619974628471217819820919,29856974723799454148540266781778809,19797890041791246993900453969011578,28558900509164714061609924083753853,2971186667128732985183248458623,309518217960358054099690369,691536856232048340511687632346929394361218,766335836433808616182557345210467535183934344572707719,309522645665315703492354952,85080734083956028926662957472991421321,212686865177167964631703080961911333770,6277676487720903755260313233747327907340826492908816212875,459410260233473144847770508,25962722369331634563323470496048013,3109852876785516261938224767887,304684285785520988619187088,290177175950145438522712977,218840368746951182229185426,304677644146914148392280979,19148456740462001723018684505793428,34535655960183509001109,290170534095326230542197654,232139881090491989481661335,30107896891158667109272,19148337890964675408824519141630873,291377246143471823606784922,218840368747017152926851995,284125167019403718386000796,291386101247210526577271709,291386101787642481861731230,305886127100516207978357663,11419359140929611962252008901011462530523898784,226094366440605892532773793,11419359164855715886380494613279989615570101154,247854588057431904418538403,203120938458705876172940196,247854587985356718194566053,11419359160868031899025746994568568434729067430,19148446842987497201778520170439592,475132640253235043298845611,494475453367069110094144428,479968343531693559997670317,160191284663678515975019053803954938802,170160738060650326441935155256257422259,10127233430914857594952662311560293748287610362328900576182,290166990302589734903620535,304684285785520993182589881,2525695109101831875172808467386,696969406425897053925368457537443566363580,13630789516704225927292148277978045,645114521881254324468841042360891717603832249669586619048932385726,493266528664461552213304255,479968344648700631291536320,484804047927159147990361026,475132641442308505797403589,3892286601499584646455655048134,13630829135621776633729820454429639,111663752278976117483106659851211023304,13630829150130953333196330930283465,478759419207366377093735370,111664239264854285348659116995899565003,421299992220590992114853650362322086243498466855914928732908725198,111664320344970261942849468713617597391,111662454066114617965908082420999136209,210377886208024209373012946,85080895838114635157125880259350733780,1355839822887437019949258499388484027491288,111663752338457693482141983840446391259,23041896886558697577210145881334748,4233205324112886936486071091040287324993330576582569062903557418558435,4233221793419716382593569207422359775691698691058082066488737542349799,13630789516704226035391739112530921,3921997160671600378576918291435,3109834742898240070094595466221,1312286338945485643501701921198131320726511,19797810808792143196604501081727984,25962752021863400093065534578926577,309522350427393520863945714,4576211408288326644,84416120086055108509473751534601675766,309522645665364093011076087,628659074573534194282264997612439581923220225276726374838954075134,2535602258554126395377118880767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2126774866090264760393064828101961969159134779232702332487853551317802978502394395990679675506173495050547201472370782728204603900567069062690029216262251435892293296545985062124035143992197343194439273256055964551810242204418070816176354129548739289942197277124655253955624993618715350781195806543828755055041306124034699630679482339279600525771441469678526775957752863431041021523506926375164525018940561848804523490123745582537155214457434901500796641050980716401452608067472829937763460008233472210049793736513187520838235758566534490782203799039147337180723361252013585654295050869630884299392024145990726041591776708847835899830021103294958317221025376612239048671638690849441991638867770683416367513594038903189074976304540133761437448625345114617291412552613080386092880117804728145539117634431400743654131435033663918849209251792445777501668977771945796821060262761381550008911593701872474062741241434163043313440543751797852035914777717904693451439949048975440695465520757741916995151951891006298942482527658246250670583529499676044639325872411503611020157952810661785816274744079467402561651118512199462503369139697719226433550673208214870392571255770724021634869971110995770338760886601889868617047553218495951886271084425039775816763598783567705300315715670877796510628839004278136590719514067225586694566998360126668690128104484568434655988070986298633864459972426337667485200696988234251850787277857980141464459520784590503718093255396171139837346621820944240508445649421980584222211151929441195064965885443442755164496473782553025441998941212612178445743810406230326855872013570465199240777324896494763114611067044011030327165550893017797254142636165027601046413573361844799980533795752281171658392695015522124488618989905534447604231034209912869066730720683639341198212225866465070066330854344757634105950550385752586087206361205885055298801272938883612683130859517659018461198794732335887560740703338969096153105892020057602846339451197829248192029452992058788717268526968470379164154587394863305170371079752415736747804990003252495879294566515896803647094764726912564705615070103640661371158061220638528562523928233566945706562860443027063272501644999679464349650762234950349804323145903062988572870274837661977844549898619446685708814967181166785383158232545801825197674059122789906731570796623769070781521842426504638898650652158861660541471874098125325415435507576356597721974167301157596319844756655945181858626751841193046884148720135850019942765711247794104801225150450728166166782279851359437752905675080229108020619065394959007915311664772406672180411597294312725115031512831109407782577130449865159150355405530540786459375690315865725634875506254435292023784823892427744205540295614007242142364002612701226702073049254312950240695913628835051785212034211111423890280008488587905187201974709442181331513674882470301898424979355487969327434732405992343924556376589411659131509434344895753482866100505045632690450390496474153683958040910517780380404688146066572830742036594590687619197040215376317458387178653290171806553749757834297449585740920037460397869336723574510584628655989173094028718313466074988727725689168126992392597095083885695090825373924609239883804833130045238927820794972641135459796071837554720873760060218542792)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25074467701586614191587922363546896473811775151020793378142964280842052516499174466560,2535602258554126395377118880769,3783299521305050683868794790914,2317687324165944296694850266115,2535609513290716679936242852868,297431321127621364546642950,309520579431856258723259400,2466261898843615275029819040780,309522645737445873887749133,276876482852898336198140942,1897355631142210398532550833509341861516458016173551450656866445529273487139447824,10304702121462621992774577547027473,253908023169185268706937721962045547538,85079273245348761317871070309357364243,421287737650459800068853645404277171551530707027675051211097023514,9023836641491417616955254836820492286915566454601953715233,84415065212564653396971846764115829795,109625290238385477457649492281969434623558860055593,271419072950181132695906048202813260008460659156549313593239682301435555521580,927939548242378005763448037006222480137406121262294061,104450300737798738763348242875718433630184047525004445833448770792297438516038741360255519575859831862,46773717306586240529583034647882011863333064156215,10304583255039596334212659381969981,10142323978210235342823097411904574,13381971624003563297959823989270695592199365699,1238076662218841188254977270853,309522645683327904588473414,34535655960184314307655,33945864616756353705034,270826244305052593585824843,231605383093062748244278394269480496516240732243618599348159655040046955668559,309520579377813059704202321,1393956766192847482679684316559761602946132,2535573241236033231804097733718,276870726603950640061490272,1043085272808489285250775353072718866414990713020120211952698667219253329322667564305325401213,3451279653399966973718707642306879092381964843790414066391639351272593,1306842482686674560739539740471879649371284,19489294636437643112694469381429255668681509647804556133052424178576411070114554487981,7356481484989956371254913154356663005640860063213246391474,37635807836267447854259,23041728536385499426359923345761479,28272141490852386260287889925429064708077430261061397540651087635069969686,231605383093062748244278394269115121106914654358056215142420006015820236760346,20771693325837808027838806268486974,3451279658221001806805650629704193206745338531636045363447661044082006,36750364191111018456408,127330170322956609357486481518724183470862176814848773826198649714204321244189587724477802,1897361962085961148792686808886048032873740826366314718485233389658028750951687538,1897361057460574038101829053848971479675703184640828432652604197280011819640726974,4697638444022754339398124318697340706468927089432783065811428341290160096807000464917958297673394801437353471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7081763231004078215094479016993533645418726580254426576394903312001930980337753745788268575594102452437767398085971216134847801019971244599506366254543996139972821542012693386052389046028537381977442495886062640718270501441266163783945082660748265340450792395152368023922772961266853309785146658455764699782358844944698043573687071267786877315174297276940925006057151925555037615298778146722269081706189860514355235465494798216854222175030739426252439905031271833036031816959630355193621981715354090119158415148955655277619939176862922519566586481320871354040346905574051709926122018765336001922039293491440341541114565992800208333376252969043970029519333809393825885689585577404660916138955466905591523400697583964951818171388291544176915755734640276045308312136372172377638494197065253999261926632050536675512011103552131117675826107684264252642075715480753893991575748582267449314828925144816039492050668258549543894505666914202033027522871533272368826732263352532866868361204106507060059313993933023679786197202648982964783208061227630469850366200798721044826490826739119989613283867348236020475515334430773925108386374126960661563343068017015973439376554690728465245355283601305277950677649961316982760924134261218651021191144476501193641207831788114712387604697174262269548094286537863928573263004928942242614465096933949111949219278678420003924637733924570726285055653014286271979592825907813804035209621579120860890369691163842366582541755016582094338556951427110676194762949396437987140911110470624499880597048949327825145335237179926086509944598458333694209346188184341799976859314019572512633589960518128307025050955865292778192809341832828383131622439671155569494960529500429290282596135081737786481119013040336277561588362349374314283109660112839914909534347544504835284740696738331940922412405588028151752478145867953073141092750996590509207854623355806744359248336925334750866735137793593909760465907796025951493964297996215429088791794772011226074572071732735830309223574638390588059478604926552514174168632827805067623408110783106424451247171130182651728564619750891146836435783343907236538316608117500819827135827492344015043920938168755456279926300752365363558715335135019957054500633664938065435988409084633843645564998398137695295160008977234585586685562366147512209983099392230085870937746644785881922317579698235392491494886018807153577168853210933078783603944553410831256436305301512526472185590570906094488067618763988299428860978492677889191715442739855607059462757442676807189699718452934929531373519143831265659314322050316050688650201042069970205632726917256511308118878713202605209221563449321832401735821408658860400022392777253500138972408449110784937863825037028936614757956555537588588185164899347415133009382650591496451330970349353564290389166063903285583286561552157574711792800371051909282757270473023134694116049904512245925108086515483320669647608065762446465072239202265112844229206818185938098049052144504976928569273899142247460867252068332768710)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28477513313932414715351006578976347,35130401162713955124696290303977198,305893801954967172131596019,35340392484714519158348114063921494895991766856825338756248846085273462519,6277841114919131473767388142844121211437426203250622638037,309521760077504773130823638,34536232493505190307799,2466254643222392035027027503064,218840368746979769531508698,20771693319792293485995137892100062,1043057916994918367294974457289703871292123011185833741858159706066671500499336318017164027871,231605383093062748244278394269480585719224849841748819853748539730878272546784,291386101481397707200538594,1393956765138023519500501265801823294072805,29856974723799011426673701659518951,301058098604442265301821417,305893211515041625350088682,28272990839433259469841308590006328455455654049098125864407466681362720751,84416120086082913803342902408424957937,309522645683363088961087474,170161387157184810844229622547298396148,309522645683385090199988214,2466254644403037800099063539705,170161387157173930216705258273140647930,93547390294860156636601942508436583430769351763964,28272141490852386260287889925429091931996011644717674444210411388971952127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12972780651728821685119642298421812016640095799148658686337462883306734138662438558597898996793340590710608916514358322180386450357366056641987139319288037082099016954651480276989736077094416120836482052573502768603552768822963811087113912573618517671007754914521591436614352380653520348606804335710453200838616568353521069765167171384818927185256131049013361902537648448587219030963362506648199062946144489634884203654166025857145267018593782344254821854292936307362289632585644007330301341008701428329211253436931664966539095252881237691377083839222444725845029998411589668526196946668906367845503632641092279965594605149777494401405813790261040281342177000891189451631075454240461262211626196919829159465107613673937577809287799145536117214530825094394784938156169809225817534683962425515747304415886218364766426156612156116728240902554624643053960025151977238612096876967834287280572905050450487194818480276957679791439364219661169366559771099958499897638063437147922012950230473785272628058863818055678339740923846624536606069639639360404213256527664435342753360451773016519289960579323003189164527665129687738991481914986862685959817658628318653381285013998303448620370540136635280776679869604094823432424644400559544112341837259997128239752349562640070866284456492385884100288839910682389673088215799320469381408185374092957008280569440462748289876428096117683061300782579688198204713076982363362954179423880353040659806093434031773439952862075451109429030433580589105967050060219350684307537887785037321054142406009085997235330865607490129658308336045126298623072489850019624634729733407500062287422973892456030143069251054717916357091785162731830226730533904674711582386670802424687036874045151399958696451505874640014160604071979635550381411070073476675750329039786144509268127550793849641398571679198093903235859973964088737492939442310974431901564433370059431705472715591731045040421413236974872305540310698575305864920945202712652060426491027549363855960221938630341112164088971933889744348835615001006664988808368201093562602054488781896552874850858643772132962771792497725853778542403966148079911874162478781127239520788972147320107578319410842716492929058603473311917835721319828441370015023349739631412119093655763416570497176493189014913491565140069492285131671514111100973101252047085754887921117862974339673395625140376290410145954748059897996756693102934806329464014034640404898447054202725679940331792424514484255336040045014935464885807221915124109047205402880104537890152702371117778849848537258145993600721228033839074765341671891265555003127012296797895317467199070154930053096598604267713274945226990378079788248514313402712128187430787631663555051186793677930478184191331320984505918786178132969380829296532819252852054862313003820501771456763087523181773057159163323824945864994156516535108091751216439372794186947496353675969679723944)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421287737650459800068853645405606805264890367458970023131312203777,20203726411631174452468219689314308,301056917940763953852590194,301056475002632243613280530,421299187329227429818744104003864466691346695124924566009459681555,421299187329227429818744104003862195061471086137837083917315647786,2535607094258197599580035000619,170161387176995478250344712985709390124,20771653702081897495618814194493757,1393965406418169383378602194432716902246718,86238008633250172044244359059904000328326377122120,149556162187410315986694385882241444171,291386101679666075253614926,1393956766030548583309242237212172351711571,309522645683349901532932436,11419337386788614214197956812252551509120067928,301056475146855187855190361,33748788775719487913563518039390378398542528762726721724033388,51428221706615111342145220326636998578546222797692701286246765,2337511298758914933786897197422,1393962083591657975272223380766715958012273,231612120033273665879016349305153285708033149224058478921201847967265997105532,2109668667310980931622802827646,8544974933663831258245132627165973109255883556844931045451394746209873338928324016493116924012937,766338759660101630311774046932284104573454895583340945,11419370059878419617507048166926607540005644690,127330231009123793542593346490110194908953140341363407285746979451262682564050176887925149,11419370059878419647227282434956164392222468515,20771693325836922584068283765631396,20771653705709708026149835726137765,1393966071681323238699628039599453948357033,6277847120231991059317112087257180946095992191219351693753,170161387127454897640651121867896039868,170161387127454905317163022838173804997,25475914766627096899858909533481414,16876945707096785960011804034148807,1393966071681293516047655079942825895537105,170161387127464577460779035091790997972,3451282952444581016023407992048090116652719343487947229102823432956388,20771653705711036353817545027103209,766340586537159188961665100098297570805963344749799914,11419359166854344964544528916396011971167922670,38483164277369519378173216958661904742928662000869921820637725493758952852770232722768541134229858079781124581887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 88341710477283887634338917772894115790761929411376014496823677111077168673780753092979765389314972422988987304448823394561287413222095513305515610648031002875145458875063637711531156578670341145132938763736744124225969563584140774877869798015203664925059970723869336309836471933749565747192778777065766810730714404270944769021546388859527351682697610602546280847300321007736231125587079504689486303510346038285932638248154039687701595782935130135420018040197376099304807494067912487521215695771133554430409449367721062565446700774476899887331171412545897678954092273540518880667061880634503353398644627568709972475480698618217369439905972313605859282297384250559290133649685248465168811464952440035925668160410211810069326902097686627246018572148657007339731076130487123380531216770492840536370243710561819470430163537304817937490568614659906402677086225010532635044285915432461170282327131479013258438100007592387597867695956588002174068718189468303020776582520197134357934868110582869083573222044651992760288475389459150019598736266637363161074124157517773282336974467938979870196307879827469318366687200035142430365824839489592211400687210395745112804553126351839836994500218822872430876801073797941139442064731692829295456250771939765263640696166911570236474767109187123829017393692206953770855442796872038220296660035172784294412591015380338195279851735594509414120556161902166670448084533036892591248954457342012009873079887323316833441523519911806349593052154522667076394026502318235113302501949840898597176494715924256135326446099477857142201504728928436392479938568045428828522033240302941075752060935089029875527329677448788580467601768060374198516845492003971677401723775803113170666799842854447288925449059830631889664287907816738416954219299421162688138020512056393165799244345886558500696747002643933673447827386949200954923846587763519942049881733141461388985553744885176110941528311042726798942143545982354726110673464147031656539980070092305363136856757014980375870093319240707524219309215157437227932222054223099651357274447777483492880726926239972171222361633628500659645913369345622233389085828484395421718395674475204494187291202696655888583058333385280270223968368747400060846631886917210225272592192688579578417787228593982843755823794346114543395674282196490252893440827332708145364189056565384483711346637558736822943609876998800723106254422535675350863300356986066280342567392616567331250390534982804483314804286552407658873645139937339086065838329577077797746321992934633707478783772908218859159798324868158674364631020571857328171185949876039067435835700926322411541796148575712892304778359462131527420609270900225754613919208027817436249534015136865600400161980512598571453938717326963461238209428250533790771624420726632018730153223708050230921011040715083527944374505727656665993949053454708270623225296847291012672846944334697283650585898687478131150370238644357858739149814238661464534547819598132652180023536865010081436057458226370063280228773695143323782249840744)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [19489294636437643112694469381429255651873928591731510223615973772602935616426564430802,286549955661304589926706148,308311357329288577345137637,308311358410152487914056678,301056917436259625484954599,281713514026615199984004072,51428123552052613197683256325364037292781979403329668771654633,170159439827960016481508086198404656106,37487819466748268162027,170161873994446083363832794192675089388,203116214722944002122066925,170161874024156644306681920790254070766,20771713103853590571646161568148463,170161873984506295274961313118240910320,20771653653718813368201979165420529,28272990839423416729117940388108447479338681625625703441775619173717552114,305893211316773275550624755,286549217611318491344022516,301056917670446806108220405,170161711487544977485625080258952965110,20771713137711778058537358756948983,766340952269434883394423385102482597603013518628760568,1897368297557823677884296612195061321436920771785760978220933933093671723949009919]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26823580961287618962059668369761437664211596563446714381522791868232867819844403483126129895311730259489226334280306161860430063303104661790338020955206266158051736212658483658567819670044368130561567096275402579189997030360042638476985167943508488689302059836127478104618036382642359346537077833067570988452478003372932192223147062343146682647113795083714699275938626223935308244849454378967693992864443999677949166753113558089487946998991315780495393729852369544271388063943647634767882120515882045995690961098930382939245072171818115832283834940495702694420854907723296248647744944892540005364094876731426302056822530836000482478730158220954597418259578299585845452456707696440212762299221493726659288349767408365547305709248549660563714762476861964761925120074696660440381613642417265991159351119964714064016512909203362903073291034547950215862767269332037809377223788835304144903538262460999404089572153268344622999633845071766001072446362874970319762580418855954157781090223584467863558046406815847102034113506905165934377379750983032249867759160314998393297909408854837643686412149001301071693997675091796619010824300929616930343375280157137435041354444204689010560293054301654805318608261967361103744447549083784566508077892324956358452221190465381236976369673139566259162293965998811141463092781314013665550098772532205426633678876522026831189374508729575084323028429484698886318802157463456723767709770940759345072505394217512050703049782394981083897700572690163939909687064987253324144973626000780177457014908550975284981187962406923430079788168146679867916099358150682051486806467948606771396730500453895845128920975609115918035870713456968525183313543612452650928394957237339671899646736561636154766696099594965417763143397168339500790166975178658532077797834601207277027931131341393283735999676906005751160871860871352975761561445604431826512919233560478917985354364279414283449107081296467313818267500284995706119852188378350789715132753761837388426185013920225687634598422297792108320744426362133157521313223690486893788775785540308861281992673717490727999061633229012100490750651467277009954858483446746963428944961381007491771498691174517008588532788741086825636579002685343215429178804261317154702137259332032456732786978168111646967689863484630291446004522684536333964609711930267282001802530447241671903182543970880173642764335136152801547621435684784630792249905854827646541176925034339343919867100744610098559650921850448865454765096954352562765245308927850676233977131032113197602782789339662433791765269762364206005734436309596540554966500494773245843429707749066517435843163112524457528604873230434860391211995356183105510083928503394875729215747630802989132176895924894065913011467819236810494549171040854011052517102826657323736552120344432513533578798244085251369818779198122747101262880027017861235990639547249543033036789653789390810477121126602989089171924291968429118409484272420855615244)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93544669266356583763037867405145864696000328674760]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 457 s14 11264 (Replay.Compact.unpack 457 11264 1713414737316824511806246561228910047542248318599696889943447177414124235354320823469665830744712474076142500953858138024406073642821846104814482850277493035157234691607518513342607803434511551042897049633228770518499541593422077529725842395321778754545925156111594728000531908627164310112665924294918191379304321646630779353500252410884984468663839170313877919565839564919297238269285209111298444648752669718940751184858855678927929888404763925835797313140118270522064193985558981720078531258480352885394199840253120780194191963173032901382811722775986858618865604172923927429978323455621978851047710012265317977137556199576962658886330416947251387709712439372437265842362253133846275874604593412228531786984076240973148042051459691615344045995185536613611617887632514682709246574396004146598508991752214903941938227981557089534461103446355912983668012712522722279701990871705871325245924706638825813056322514607848438642331978578565995430432064942718943200093070423696751327640321989966444421072980739068515335915118069435747188324475943112465766253346849831573231890561709288249819417405962274207561934544401853257012567704422254900519910357575785771474587440519523588325976558945088473286055473215737215486375853358918913010594130838446942586189208356271614950927244922643971974356195620166214625455015111556108760353306360922862600968230554282081754954516188064758767881713073532002768194046017057931087348844095938813623008899042392952994966379647080025442822741043508907756412483369197931459492483588864888869845566897877512312840400941369973184681273160955617429292060683608765291371376808439644436757921300790972520901757924628050440229475291552696392303640464158528189062263624133383980729428216312575885388288316204874775196153035741317572078600631186170403519408375697609387422845184795350377994433688716787686429141575089377174528816566157852191203693899238079328232100869242061583328050041695563551053169272846604191784249124031894473741380747962305136855990251164202814779099654511470987539531911976455381457093091776546866258706387239275158095876275482652444883701831383060381791385067481343182561508005972677165177716930033993730817716901491850358482356999251876305987074131187689458410434026288745556392031150747844874315135048090298429933787796216684608966922784533407071598836556596399080674967629414415199315197546930573686674956551420456262580078743721001891851710170275669020595942818159968410883106212282120834700917877578637762278201183028109119145339245606209826023691638192670143683008640621790561367461572276529277733923789785539329062069603005)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282091555546959301581891537964703985246364818617663488 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11720
  rw [show get s15 11720 = 115792089237316195429857282091555546959301581891537964703985246364818617663488 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429857282091555546959301581891537964703985246364818617663488 : Nat).testBit i → i=29 ∨ i=30 ∨ i=40 ∨ i=59 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282091555546959301581891537964703985246364818617663488 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282091555546959301581891537964703985246364818617663488 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282091555546959301581891537964703985246364818617663488 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=40 ∨ i.val=59 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
