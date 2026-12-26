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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403))))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 118207768879251) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929289)) (.fork (leaf 119307280490633) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50029859659795) (.fork (leaf 50031738740763) (leaf 6862900449933387776138)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))) (.fork (.fork (leaf 51131384569883) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52229017165847))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 122608365592731) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 53328528793629))))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125906229436579))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 8486322024707295297670)))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 101716705222821) (leaf 97318121808009))) (.fork (.fork (leaf 128104984289445) (leaf 128105521160357)) (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))) (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 97318390243469) (.fork (leaf 130304812916909) (leaf 130304812884133)))))) (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707655931444491223180)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (.fork (leaf 26941189316623) (leaf 61026184060967))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015240155307) (.fork (leaf 131404458762415) (leaf 105015105904807)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131404458746023) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622097)) (.fork (leaf 62126769446959) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133603213615283) (leaf 133602810945699)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 1482805)) (.fork (leaf 103915996995749) (leaf 103915996995733))) (.fork (.fork (leaf 99517816152213) (leaf 103915996881045)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 31339772698647) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 105016045559979) (.fork (leaf 105016045559963) (leaf 103916399583387)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))) (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)) (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481)))))) (.fork (.fork (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 70922862534705) (leaf 70922862534689))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (leaf 4899528711)))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132727140427)))))) (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323595)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 132506252353741)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 119311307415701)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 48934106603545) (.fork (leaf 53332287332377) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 52233044189259)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)))))) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298154428528259072156) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 140202833862815)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212065) (leaf 123710025179345))) (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))))) (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115))))) (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930162520101))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 62129454227529) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 59930565189677)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104396091565)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))))) (.fork (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946225)) (.fork (leaf 70926084202545) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 132507191877809) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896979)))))) (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315731)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 136905775456473)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 140204310388959)) (.fork (leaf 140204310257855) (leaf 140203773386943)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 116061638510497148659695712) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3227913) (leaf 3375377)) (.fork (leaf 3457297) (leaf 3490065)))) (.fork (.fork (.fork (leaf 3358995) (leaf 3277077)) (.fork (leaf 3375385) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925)))))) (.fork (.fork (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (.fork (leaf 3490079) (leaf 3522847))))) (.fork (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3375405)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3506479)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3506487))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3539277)) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (leaf 3277149)))) (.fork (.fork (.fork (leaf 3244383) (leaf 3342687)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3457387) (leaf 3539307))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3342703) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3424627) (leaf 3252619)) (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 3342721)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 11543830572))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (.fork (leaf 1105999) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107233392)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 11543085067)))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 94567664025616) (leaf 13892714512)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 136349106503696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 14228774996) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216))))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 3] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 44] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 6] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 26 0 [27, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 23] (by decide)),⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 63] (by decide)),(m.upC 31 0 [27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.bitC 63 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,151735020720144,46182978195473,81367350284306,81369497767955,151742536912916,310099059052565,327691245096982,327692318838807,362878838411288,433247582588953,59379802542109,332092513292318,340888606314527,393665164447776,464033908625441,393666775060514,464035519238179,85771840229412,94567933251621,94568470122534,376077273894951,393671070552104,499224186818601,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,178140481753144,195732667797561,230917039886394,160547220000827,230919187501116,195732665831485,230917037920318,477242008440895,477244156055617,459649820430402,512430675628099,477242006474820,512426378563653,398961164933269543421546567,55572861000,58794086473,63089053770,55033827403,58794152012,63089119309,63089512526,63086891087,34536232497912903700561,178141555494994,204530908565587,178141553659988,204529834561621,239718501879894,204529832726615,521224621297752,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,32174977212080062009455,477245766996080,490440443531377,543217001664626,477245765030003,490439906529396,490439904563317,543216462696566,208932176760951,490441517404280,486042933760121,486042931925114,490440980271227,490440978436220,552013629591677,34536448719079703908478,244119770468479,230925091967104,244119231500417,512434434576514,525629111111811,512434432610436,525628574109829,508035312357510,543222907768967,525628572143752,543220758188169,244120305373322,525630184984715,521231601340556,521231599505549,525629647851662,516831405510799,552017925083280,31947657361,33021399186,31409672339,31408623764,33021464725,31946543254,31945494679,33020809368,33020285081,33019236506,26577834139,26576785564,22281818269,66311590047,67385331872,65774129313,65773605026,65772556451,67385397412,66311000229,66310475942,66309427367,67384217768,67383169193,60941766826,60940718251,56645750956,302267762492004626020765869,274909317206190,274909316681903,274909315633328,257312835670193,556419732115634,547622564827315,547622564303028,547622563254453,556418657849526,556418657325239,556418656276664,538822176313529,538822175264954,538817880297659,279307900653756,279307900129469,279307899080894,261711418069183,261707123101888,560817778692289,547623101763778,547623101239491,560817241297092,560817240772805,279309511921862,274910927491271,274910926442696,279308974526665,279308974002378,279308972953803,270508584964300,270504289997005,560818852565198,556420268658895,556420268134608,556420267086033,560818315170002,560818314645715,560818313597140,552017925607637,552013630640342,379611858025047785011482840,25962752060549764298613802255945946,25962752060549764190503218990452956,33946116849130403926239,35421892403824187412706,25962752079892577304352679485509868,309522645737434884140306669,295005647204103767823323376,218841991844292096164040949,25962752021863695240977312612389110,311907879299243541086212344,23909610725211147211001,2416152827,4026765565,6174249214,10469216511,36780085505,38390698243,40538181893,44833149191,3490025737,4026896651,7248122125,11543089423,37853958417,38390829331,41612054805,45907022103,129757137703192,120959970414873,120959969890586,129756063437083,129756062912796,411265941475613,398071264547102,398071264022815,391706724319651455163306272,31289353326164871090465,33650536567599693697314,33650680691583862575395,394124871286943072905269540,33945864629959086248229,191337842970918,200133935993127,186939257491752,472847183614249,481643276636458,468448598135083,472846644646188,481642737668397,235322603573550,222127925072175,508035851194672,503637265715506,516832481087795,508035312226612,516831405248821,25962752060549764262585005237047607,110874169656,86178107705,26714110299565811962171,2476177510334501902959153615164,379619974628471217820340542,257527913381994995692802368,111947911490,102821105987,110876397892,114094936389,29856974723800339790458176694391110,461828554846805744978694472,2476177510334555939557612818761,494455678061052546466845003,23041778044314926414897535674814797,295012731600610359648588111,273243506387217992029409616,116241895761,102822875474,116243075414,301056917940763964056211800,3793203039553154290014651683161,2060145021258005580073207730522,5709682305685905030576451060872606052309700955,36750364204313750999389,20771653705709708026163038458679646,295010370147117758516138336,278084965896596592349352290,19797493857452180194914308276293988,19797493857452180284986300823703911,33650536567599694778728,31288614639056880046442,291386101679666085457367404,84567363950,30830500685095895032031022117589361,102284235122,110874038643,308311653576219430940381557,301057360662582140735721847,30550979072081988686202,102284431739,3773395991840173693419877044604,113021522301,110337495422,696979375635865440794415236090395668844928,478750269027835068952154497,484784271504135513069195651,37783490022612003590534,113022505352,27747218134252147839370,37783417958417406103948,20203548093857361500525246817014159,470287788290532664729211281,105505984914,20771653705709708188292620749050261,36750364151517326021014,470277161668759962972721559,67797605706495997883648211980384342427,3119739471842978618173023195550,3070244840157428127491185906079,2535602259293131225968621687200,309522645683402684265075105,85080896402656397139494066357909393829,309521760077484981921517991,170161387157184808187556202357419348397,102823268782,111948763567,301056475002715806500065713,309522645611327497235796403,309522645665370692764242356,37783526058004213338550,111950074301,3783299521305122734857978089918,2535592586410618522293267632575,2535602259293131203978389131712,3525801946881099906468214346177,20771653668229170118764887961440706,284130628156466261864092099,4169529558678970041954773569989,114095002054,102820975048,309522645665377284733538761,2535609513438380752900200042955,2535592586705838537843216519628,2535592586705838537842948084174,3169281252668854067275066937807,696981374102783336584288512231770889916883,37192671561568915329493,696981373615767788967665741560503438676438,301056916859763688808911319,302266581756288516842918360,37192960000856571285979,37488324078818037895648,37487819638276377055714,307100217846256132972483044,304685908918637764114682342,555392668548685884668290331002590109766120,24339961175909654795021939850645994,25475914766626949163754738743677420,25151356598886822673028004585443821,23041728504950476403144989771960815,29856974740725743986936139547644400,696982703330798953933988280747377105998325,2060145021258005580073207796214,30830530399284500837764638853992951,3109780340941191454815375233528,37783526084399740719609,20203696709534483516373652621890043,16877015031739133515244394089550332,138256507140006979099109538194432463359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1659649856413179824387949571679607169167715548176988607791008105205531067887058165813994317465744503033426426915583481581813513578978528823625885799020126523929328302965021887319177576176637015465375502074229383682271119281017280254153226737647036748936510630948005450606719633199583751836746732854761496398104967317693933433319532901803471115017763867617222675352003522785390435527347432155657435506747572423346078875359599814943882635667384150447675982425106484831380873567602561828514736190926635304530160434761842153881949514709780529141855438820286620880195665234338829267854918702581499223320031217667923403301216610844189364164663379994377865194870097041605438833069468512039131754667762058382291982983256833043485079502493677068592550911633283700980495496871789172006160626992961672898238800825825155317655668253027189980363125748716117391178325096217454357761300695214079864979314969870781678338157546815807957125507598675150336197932721776524858354046502301632783471527949461102232400778648183412900927259175961483193690972025042338686313766865460352085887474944192719363591053411716500587056765041187251473854543246618293323755245282331344043546499369055139703524543163848968999859868630128179377084518750547142211207438566508939808238946584853814161527301710563164492986155470634404870181535995246060785911133693322014719775943709230322731644110968393863651721665678081790911756748054564583231909760938224212395748067663474991398944841465294209557100592860323180989186578741266384649782135198828725473465937297896331215052555930168681628752574415581034949580086083352068276377044187988870069679203109595874743762455728354245665666763773966238483060129662555268681761654011743022874010748416161843943050032872177122937341747792772002501888997857469581374520788525218309336088649753789041878993395312984993862626145867016441065986214765483133894468212999974393094611011246694699668250968168191726280284686483573833877993262516463312078330963397447121071382627463608326409128636754707890269145208825404136847226868206327683631840530684037723133348992764368747337329767922495287601440657620173965999500413552151632799604701569611438989435869215518014707565752717607313878540468280855713893026468392943913373065313870423159327015590073549384733697180065055007854287705198053978264560961198813402642221067641984919302971853274330662541725565490308242501898377790078676538864879140845823774544215279440061210553028154496239650618760359857397082118326726968270253821656084282818823239074461289206458849216028328060530145782649315053479952967862201923885283705276876813520492566713125358322909517556280523113991633636372972935243118222713338439528820974559146515850473758794476144009070769982911790662148563196335653147209838270713433220109506994283991053211949173166139881317051828545991221142446305400671661966455882977256876242611802547131413975165199015446857290001441964246933938141288243355304784975275549994258576459383141689770249450313662143753567578623548007424069770766789940986854249756591508430449190031084096211785165825350717223726959166697934686954806735986525452037038408310529456854206499778020097144815725657612424804383221853381817019209926396061133793794751791118513784343125405711522714590144272079285442187721938950590260831697021487004735426516731558005993123502945367492030994564434335493299086485992014985667083119628335845654255112988927541476022252305731406753999935810617745846648188025809453817658594723719750113537280563898006757488603712918086623491075563122304546992308653240553489290347331369840791990136148108231630783778642509621195756340070099636764810654133284047747629196001400266639194839355179376675417137459241085741722279206191219548750278653109111127326405411077583909904296741832898806893388573787406951650086778271245391009755440203498813024812999401286821406200279264387230343297226419545922128377265473538714656919883924981441713569015597792155112216640637977088781159455599524107200401910574559464997493382893739984160659968357141693964397383004188734002207918642456864190175762382281313733368411629839485991404820843068378000083270397049131532184414719400266486212835257782300344065586084351449708733639024200986342288535162851959399620954091598339102790484026761707182350579993638713771953130845720682847673931152588789608119542145308465002627527259068488322494473210406371330)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1742383307444945351012292010467320556065285,3080073407070967122474071757319,3773395991840173693417729036810,70456386216624323759461067773664432654,23041728506159402222755218484400655,111946928656,86177124881,2535602259293131199580342620690,115170382355,94768239124,3179184777706134175467579642389,20771653682736427095553918586753561,2050233037134693367833318298142,37783526090996810486303,461828554846790351815905825,30830520495764186554687255288386085,250273620774712451441103405,479948568225676996370371119,4288379048182891887777912721968,479958604479581744309408307,70457359891139638563532955323616924214,110873776695,301055737186998254549373497,2535607091749115948459800695356,115168023101,309521760077465182117859903,308312981975986514648044096,16949922194029230934797035384572769425703178820,18466372867529313308421464227112858008109847109,696982703006230821012279327862065770959430,2535602258555153304059267813959,25475914766627096899847914417197640,30830530399284500837764636974944842,84567102028,3119741889989765757008772010573,4248764971648702732978275488334,3783299521304960605267365433936,114097164881,115168154194,3119720129029576518541408604756,696981374102783355927101626065835537732181,272038859977999495234589272,2535602259293131190784249074265,195868859424670205243167322,227305210955793596409877083,27585315141253940271372237661835869,27747218134252143678048,10884026937242761637922524110022767670521369188,116242879077,30830530399284500837764638585557606,309522350535497500080345703,309522055369566930322854504,3763492480676610742045980365417,84566512235,3783299521305122734856098255469,3783299521305122776637540635248,3783299521305122741453168022129,102283252338,25475914764209097614608468057952885,23041728506161468258095874416710268,84566577789,85080734083956028483959120700346536575,3367345621852282965716307153536,16795568475838766425506169052107396,250273620720460315686310538,253892933046530587658666959617190630030,102821302928,696979375635865440794415236090395400508050,2050237874164552062214156587672,36749283285420354081437,89162127092199143633015707725931961491289972871863,766339856142994527086959450979899798497093059896840954,3783299521305122770042350047995,250273177998602546657006449,11240904180010569703687007873696965828408906629,231612009672756668475100936564529138017395486903809580043622779707637774586817,3763492480381408725488492254147,2495988172279479849530762367962,421299791328704793113774875471516721059909131299595910323217798135,1393962083104830619927243042229961195262969,90989360972549397447494315622053570923945488946175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 336523433791244775089895382871694545377602446481416768005066957787211940574000741932372584790193057265502732996405242480631576292189258442399923559901503615799695967166359445045831188857599296110087770185992706565543214038372208868561442352168060966542917775858549474019818697066480175460548792794924541669189026840408686979428610456413509153360507948482198528259021677958220439562555565304628305786706709715846001676655503513683157176446496458200217527967912205271292314983655157933297115652635711134685386897309067134134729172057924865014858385936079426971093630867530342602031102486259206612842736250048864020588256435611508694838642147334354410725279384004477881762971915586020124265604513362704419057799562412348426154693229066800974894935623965366043765109094836604807884909419892811565516211211512058923882700150560705988740585077980369383595128039209368321328467562168124186070145949560714699749099429878371260556321731626304983846621797953326747153071756428727363597417441875532380694752791567812097238516266614429485697085567827653123218553737917125341353510151186495322421055513587976816417345733070512809981005793840379217997672123630430103784126238781435399889659614805469281230248319796756716718753383789227883496933526091157337509097370504500881210202953697407333529470755528336080443507757420713812058697159911439521450467262462099334696990293152274208658591543309459700820206588660457816290251888798611958461123251664830209649932104767361691057835628659940475901202818501200271722692720639639566765621566022109862137875417029022128868767639504380904819909803892877776577335535058754818929804676816880975259188502773104264761537904064025908311509349742121230369531467730132477532475499875873207989374199441671432409266070112720553182590565871648413391314399035835192006169812340007513286542946317459462328695888554045246005551597581149175616219753671395599283669081511585016561749400804396447392555202790707622865298356837635540749874949579210566539777756148972028512265737268908362561820536634682943242010311637375376619230956184562873606257900581861583229763119071491448847207877972853434704957739905988710516600877803201267772876473404641332721723378229227995867263795793823053320686670933315966563111239465953434802618402211242602214097540821358247333622857144273715807835838863587952284568279364813066365727031127410482392045378687064257856417959982290363930100459970961186349151926490393313217833323672057163415157591639627481192207856806573742622742987007139471641773639768915969970628323304724624522662846851545616896622295788477147455399654379143940576891271841776029408305096627613642565416503669333612848700949572999921348834662124226393765083881599769949872981307193391396993656139827619627141196755578206134906144392967256094441198240119820088063467345751329857031755958376859593213133748517314518096494397616118075068489421611622187275442732569779673479992751073397602785113344677960429660218557744457223299264695039425654974239980979079606848968676282391406315288208279353581393369831436653963377328164887706758273952335186037495360643882487191595680697701892232)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109780340941191465814249509913,25962752021863695313034906650448922,22717170333585490824875045145941019,3763492480381300654490599134236,3763492480381300654491941311517,25962752096817538850997489246409853,111947453685,3179160593728676871368181159159,309521760167611944681117026,766339854269650256660313204139094064682830465556452717,3763492480381408776077034001774,374776154674522877107836272,30551086949545167263089,3109852885197285618142229108082,6277721388705313542086267314357951060201546468008739640691,2476177510334501825987165656442,6277721388705001326200993267324207266246878518518850950532,114094019993,113020540314,110873253275,86177191324,51427093616273563161361366453979750701518137177497969942762925,6277721388705001326200993267235074367408853704605321565615,37783273852029718992305,3793203032468739777818263033271,6277721388705001326203652778268471529281532502181118121427,6277721388705001326203652859526899237420075356431227721192,109799773673,2416709232076886589510595155436,461828554846790343225611757,2416716485041508486718147040750,137589783731901662199349991453471184377,29856974723799011120428926998320635,309522350535497504375313916,37339633152170875229694,33264360054429190606550483237508607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 63324559879638781111914365179478292346065611434057451807921498716461421169736156768414160641610736869634467549453620897091483836475207544686705873340446587661102147972092485371623952873083930926267303329282895085342052361393494377310222827343370800343340148662207676290492930665622137739898106431270521473415391816110636688247022623967547204714773250129920114469727538581548447080181141606638914529091957193314992370039971410363672345808179331967490186320803176316135254681273722045231613357527828796251053518465252475790197177783932375437336082217478915858842489379717291075575025163950673907814155896680906035487179986938172067980397584934468944192141270085816222707878998247329438504166607150442796092775639279663287102684298372534397508139011782040784679719637382301939655220606259430287866640597255343356360876482896072920774895625469357717563513783412180790960730551036612230823059664608934488611797223206597821228494577511709204120513892104977108952401090892161764022063724314071449248769900652875283400788988343325485726053007545357235109659156648178443092564843374953232126674972358759561342752074572750661867250251923489901924711638382365558759919193989423563137098714525978895089293701104197357595452629760261432456449818121067289615825510089033228857213302533295548370057611213807313552331886166930497815433899142435088815258198352042727642204069959515113800571580679666666046018161953441518961726797116427825694365274937652447004558411896643473008408816517652830718271756794731704606165835781052102972386152177621018618519763431464190644343749952981955064022456126837348918066230951890249283697493140362090750900948529786594669140502363438693551054040740727363155603806787124576635076637091884764539662751622678510873628636048560859123989470926282289514287450692300990239957827538223134652333456559166767732942508051158795633804935030420578134528545580110514947425135203945207499391041489439867938946718717020439139750074881132114419577330620832195878462631353105646148668181150610961824289922833684137397659774279211987844757477833545433837951653197790050626449379044431635247266944542675702927980694981429371740156988548034583441938611553965027122628282807771554047261857417778937003594827753023004874173424587839495388645781534388010242100070529781664529984543770932598621225060703412808627220437844252610739652662864301747384176372600258635917877618298555729156616300707159237648415304394531438980679491380703786659998411704992936371651299006931314516208228863802298407246957247743730878938892023226082273634852804097834669414223872843163451331600225259071388654704704180190513608415643430274593753397565498733695069758095104574376123493095460666839069631936869017930718302231218499784209938328301308829497002028070094359867090997400390713661497688513316264795113840421891297070969879772317549796592727938331106137145350069785517614729323854695678444174969865905587961635222431769883583652868734550587262805959318567576843130098098163973819183944421011003241338732210872788093272292977909828324)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [23041728504950476403144989772125763,25151356598887265412911167240443460,388074338762350189234427525,116241766022,295005647150034184015812272,93545338343158384057894248772189156480560397194999,23041728506159402222755220095014648,25962752021863695313052503131985657,2535607095586795566837647447802,85080896313544063617944993504364599036,2981038203928136700482141820671,309522350535497500080346880,34831632655246777521924,111949289222,3624823851101936661010415195911,297428516934256594264889097,696981374102783355927101626065837685217035,374784271350003903954097933,3783299521305122770042350180113,70456386216624325530816945786311743253,32470161148251430590231,99063207706,696973397761173752458366480077895551162140,29856974723800339718409370964760349,379620269776376397172643614,37192743713720954689317,85080896283817780883480220993607145254,304674690433802035743037223,696981372398555814073007249196632555657002,116241962795,295011108088938300936132398,33649779844097590302512,35420667275173707650866,36601258895891119216436,26861378024972473800502,20284846164662158320711406885869369,23909718829193849739067,696981373615926245292694270235690526578492,37487062721259958671166,220050178208687569570338623,33059484033738884519745,3654553752791684163433583875913,23041728536384761322409794609125194,3793203041324257920268679124811,23909772878986988361548,32321614270791040505678,696981373615698460698393135481845781010256,3763492480381300700669818607441,24339961183164980600127593654916946,696970071039894946381681397786508253992787,3109852876342722328979213031253,37191554706249824999255,34240472037204135483225,102822352731,3793203037191682791817545258844,307094019379952799304161118,3763492480676610709047746139999,37486702611429177890657,470287197922664710911760227,459410703171527897864083301,10385851581424081578169382155884394,25962752021863695313052498836494187,85080896402675740690495679971961870189,2416724951802412891149093476206,26043881718313825678707287722989424,374785156793719442012575602,421299188261089483122322452320491563694337974045388817350007887731,421300192842632296295466587957895555906329866415546003570515941237,421297380676519947168667350932782865886726429256120522712399386486,51428123617904954418559437143305880786120898783025582354372471,51427657640486404530974753381931791357831807085905893554820984,421297380308646178977618906415518961609045824656700458798758664057,421294166408064674394790110918425567694573659326093634490279565178,421299188334685194986829187468240950763833806016716667875364870011,3451282953047354493963412051077625569988504526064009682361549788714876,421294166064743763950629724339524883828662298683364467479034107773,421295371464463322898900142865280147199743061830083824403442734974,3451289533659169639217504494607147683455719999106740044233005526161283,3451282946819488679526122012309940692899152396340593452987151163496324,3451282953047354520898886870274243175992445728453613372246602460075909,421299188261089490795652068664196790151248921652455370898392651655,3763492480381408751883483223945,188758245818256041771140290495912908683,32174472690159777060748,32174472690159508330381,30108185147923100735374,32173968282603196323727,32174472685761461819280,27451601799733551110033,34535655966782998517650,33945288098829181196179,34535439789602838222740,27451890065298370402197,34535655962384952006550,30108185147923906336663,31584104822205691008920,309522645737445879256586137,36750112020318482077594,31436639013189729228699,360275537912893099765471132,442485446296811935570007965,442483380261475680100226974,319167042423477278177630111,319167042423459685991585696,442485446314837330271344545,355439244338615427194230690,423142632912737698656753571,406215605402765844656953252,3763492480381408787059264886693,3763491271455481050856539723686,3109856503562975099229216085927,67796956609947007405797159546214553512,493256788495342665231177641,4278451353337037569476274821034,4278468280955347790035913349035,4090253029095270880087980480429,4090272371908672979719595071407,4209143638755366494641562392497,115167762354,115168221107,113023031220,105504937909,475112864947218479671547831,475123491568991181428037561,106577565626,106578548667,106579531708,484794898125908214825686974,51427755732175102862513775924984318837451507677157981298792383,51427755732175102862513775924984318827780101120240947901142976,51427755732175102862513775924984318810855139645636139455256513,51427755732175102862513775924984388163302633478068004824455106,51427755732175102862513775924984318795130987315105563735857091,51427755732175102862513775924984318820526546202553172852905924,51427755732175102862513775925146706861253732539712777992705989,51427755732175102862513775924984318795133053458589783451146182,421297380553872403913983540586422031269170475119607904674346080202,51428099059071858264680063787660445853487913865541719700707275,421299790960938792399396853529560543013079095307968658097709160396,421296174957978442649712852379466436605283034901779009434177935309,30255578934535570724814,34682797512225863112655,6277676487720903787934066760752242844933180145605221980114,6277676487720903760704166490722229657577480714263896954837,301056326636048318546352087,3451284597949457225024803576739718143405699299003934897738968430712795,1267804147680352996499180034013,2416677798529620899475105159135,35420883269812655396833,37487062721259959588835,897986070980790432665326748704344868022670013302511592,421287737650459802261552148992314529223479516532364469227198781420,166173459780896683451945461498086234093,305893801810869576514279406,443690829170483356947781619,51427657640486404530974753381931900323151632230891926521288692,2416750342639167902335458449398,421291755240772731988764340253137494477021154423979939688604407800,34240472021809630517242,34240327906621554661372,220051213280179667255105533,3763492480381300689674971224062,231610021363185308204612176240282331375200319514416791047419331174701893949439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3050817460024179882159634031767729378449111230634076745680470316123384479269186022220843063415966714574738129962203730288526378652902921819718693285766672102894744943074908077164551261990910257965383322101443179974329548534012190741133141557938998853584149726068264505715993393701830548767680383749680704356774169756381927708212386481674760272915083782537020705440312949441919836098192937594679734881191577738906890498730523274259136395485212404355708994776032419669641652999490211111674804589986846942065448895433952555128071769529324860811397662490585148415941901735356682314094980077150227853571296001895987348009574666713555966685773616266468261110361215413763609984757817061934552755399126607171664941135643215360143797102380932379271059073956412048626940369390234087040273767460743261654649703910826451126642485218369075854072107245194975662198223697775884740529050217479105630886863305407035018536543899587775693273284947157879596146085830539087008896125507061113477554383331883500446906294634411838648327977807618685715639061288785139191864099292979996349950762659056410200375239996951575315498901031331336125785987769191412600092692652733893246348738608528123672328952922791885426925324562171085830117174834149309277085796567699925825148965134669718750277971343655941425890406908785915818585522825321549729688004856842578542356147775810810367033433759496650234385233895523382441696751113712437999441898507785923619958030473544351926853480975725746003954665099234032988474546050524359149436447017367003053282105507207219733605578851872651303337479588455558161540717858696012916021765726379777647220512285407801821744830002157131889504606121965008551350394267535904332613220627351056096631491607883191332837611850323322561053411890044534310180203885617274575637960920613694744671848017427029800405228704914178072726548163193482791789285535164008258248671191368924473910329611965229917677236674154761296887942457020954000379224532972863993156091639656877504690168472999066411001978915078533855194304111229282347137377230680751400600345310761638256233510541247760095721049486392579445212983122952310092421762482640808506528829062758913891350246155122430999770597017188063122591126274868358180935976666555783501892710369081049634431169443163102707031158379386119234212145364587232391088279451567927998576791357447649015939690688111283448397590735175502143020083337511973455399761761841095011041321821864176483855835184913913371421343207758369350093731759051312804379917209934255256284491754295353514518386926955262491722754650751048222663963597778560625146345784226605046416515545127578874874520479253523223948874409913825801058347318550664267616000458472202179575703947447906718318321718098713517503480121360683142130954740092160339613881202126961398204889067407698447294739748248774831773690162117822439125230546290654830892507145371763793012466416608654087452845643966563458959936386224689575898518642720015742861372032633080328648524437834635536010533928219171069741202379090359766516517323585787683860969559839789643488621837122554106713300659397623145970034328170737889037906946473172810521297696290325071304366020982941524663174679858221576042440652549560336667835855351129783076523617870758510476832520355000330039426068351444997763528257210881977094823038537793686393891312585025487308299307956017872427949049995846702191970167151887168358799142289348491454489718223133495373914487469900997832901628340392634920359954597889660838404112776525410744233745496059084845315247625244919712876327632312602140)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302267467019820483630143489,99064256514,696973397598874853089400212283006481111044,664272391165903886098524722651838063974406,27156778182317086840840,208703562655783283247874723706804443148,28272734695252733526337001981719625136053462736870789247877388660875630606,1049896470536797712518548264978,421287737650459801530801330326863070121637100174222955001185998870,34978161647371867461656,2238410805652363463629657446425,696981373615767788967370575634328238168090,421299188261113437499979735508511557527232977949732433353109313568,411048357058066173695498274,696981374102783355927101626065837685741603,10385831759877228674468166723475494,2535592586705838537851002165288,2069153403604909313644324564816465576990762,25232525848965277569521101042522157,2387020430027524740010880538670,2416730997464582686614689028143,3109856503120181183861853427760,2069153403604909313643881680776333404280882,421294166408073653860849871985955011134185868168966400539823609907,392916535835196397548017716,51427829339857761459196660286742332311278527567554981393242166,27585225980556892053241344731945015,37783490024808610928697,309522350535433726526887994,3109852882245806566348700850235,231612120033346075914146157696834557644737329136191498319769175789607282710591,3109858921414632362678089488448,470287197976725500236961858,309522645611320897482627140,3451287888958547296611073690977968866904960230318403383973083760990278,287759176754973586400647239,51427731245174811648175950390020005530631342139782801851848777,421294166408064666356085085241994773955915808438504686659241416779,2535609509748491449034037270604,309522645611320900167080013,3451264842051096734235824776387614300391347228846704826684852463900752,2535609513438380746312258525265,15701118585837321164321657661906027670506838099,421296777706879580394407074479810630466652616069848030590696069204,2228558065830944903022669633622,231611125993114662588131251144932272090232329415372564689936195046190873483351,36455018197933184129113,4129898543899848922490707777626,35126023839124121131101,2535592586705766480249178593374,23041728512206245164304390127392866,309522645683378491520424035,3109856503562993133419739551844,3783299521305176813237878626405,35420883505112438839401,2535592586705766480255890495594,2535609509748473419229479868523,168822178809387606603971444087015479405,421292157171473157886610234510158280702513933484822476201067976814,14929656121781454110424799922886769,309522645683378489909811315,37192905966481298561141,2416720116099134423836301367414,309518217906306064357267576,290175255524937218701301881,29856974740725743986936139279145082,2535573241531253205572873132155,304684728399169200084916350,34481304692310739782954165007095936,301058541308287839143499906,1361292982525234388692270779564035243088005,307089590593983891093854343,28272909954657348149231340272677399145720167300024225837127163537406204043,34093618750726335109261,2080011867264755377696292891230525643757710,3451289536271081604999542805157413953854854464951699961206863081412752,3451282953047575101479721808415008859834194968008996085887769405986963,20284687688992545070144558971295893,23041728512206245164304391738005654,3451282953047379040827540724495976909544880133400551272072557397711002,421299188604392429519196794539461562865607459111198750088562120859,2080011867345974132072969990744461946951837,388084079850297963568535710,85080734004727866412416634278225385632,43204940494874025228984791968219207841,309521760167550372834744483,304682366206947704148236453,4169524714710469279939035863206,10142363585037494817379169937856683,555407955725550533873889756378362844354733,85080571794990405781694210867874371762,421299188530856596839075976094815294825222993310412296914258008246,421299188334649269083885117521692220997552814859088295214820792503,23204334450932379557535878146889913,23203690676168195185877944975694011,74445774203715787254945616538280204476,421299188604440320004759645132996845292904901918968509115487131837,421299187844175864199966065955803307238649136977919353058002639038,696982703330798934589699265315005591984319,3763492480381246631086010570946,374785156793719442013100228,3763492480381408725489834432709,309522350535433719547336903,421299188334649276757214733865397447454463762466154848763205556424,28272909954657347879610902130030814912569220681974776578613870460585023689,80808483018,30830500685095894941901854964881611,93547479203727314449488581177599095229110697793745,2822654423304230979103673424082,309521760167585557207357651,421299188677952215480759459740662220168822299924898227953375025366,85080895838114635599865756829499791576,33059303711606328695002,25962752096817538851015077942565084,577178715886279451109385750502753301633246,83086161844304760256977487909752543459,19797493857452180447155474391046375,1842265156787323367406785075442,3109856504005751019983640271094,222469064847410715129256313,170161873994446090742926733858180766139,3451189146832566691147168877169578882395207645470030870259272696895935,291377836529406975846160833,28272990745628652625531532654895938172537095207785844176774839668969478611,5909871571602383943662004890686878421234709708123770984946,1786147274348613719433746005842494096891024140198481864698507736687728628568332799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 880039407320782492893248602947138812207293333803313102227481799410025408950640627575504169424379658465238366524374634901005876716073548895652582720078718881253638605740397545616662685619252197737814202329408447312732034421219080379059584593346937998546283970303026677279987257858180253710484163366003203023862607937116364212833714907000116828828250163993306041264400612382339873044584365794188215078447125675643311126489099120016790049690228321530487244784784022862113374746837413047575171287339206116796483242678862822897976672456097433718602546770146360905664047490680437224983892057749516365946295249943639520533499663733539775835763884282493472201267835493115846818805594504082130164828300997900159971652609801443334807827592422806048502515247371505296221303198778843247950229839035843294506909522409844961506992563980311029993091425190906939183109594893215373931514315944038770382537322031290218804577948629922999834781953608689271520342068989900017179402017307325725368283236619164632422890979987462168209015593152780390697070751789834062123361876286852815255143788659570266954139569761537401499998275566853194849885259150589406516874246349127992319720163591639985779399088750793818766159928643613519417201192151524294652300360302408898688017550484763105995384444172350263318403743252577483856634181199018537729328004849127219980223773392433789115954364275310896880787118643325986908360082577810623979211494593517908371579237740246563872829255656640237703327591473809102594611933378022758244453040042553126112377318349458819299880020572051485906124766139618360414537752373210870159736724481401928414867426089691330256552258965647526866685398126562822313347366769215214054696804635088728536494860738533410143914634146774268059248335407426217176647346462847885874627450584232970037140296062113552991098388976440154312101616112850672057744357880174498890175577005493794807868458211196549080508478155665283833065465797187791408581076115696160300543597404966789988567489951091546336082698652211330556247339222589471031802030631278992235805589101615572606723183968343992511810294117727439277572372781357841387375648170978739290311539729728580966027682432130043397511407440826692253114919204619584932217310453365797595730211289166336917520449272179974290056494427712700461218948589931526523189802114776461071496137545012023742430991736427925871213893878949785685753122383646296665619098464512621424047421747237726922047758011666375672270262814424264797747517359567757900684717275798778768538981736817464237193309714589965390827900924035857896541268269255390783525157435163883250446321897011393359068675574986693863997335667793573091846813140525718813670258789157366441811975543626322436415215399382612933287878207154366864361405999377289875623011615991743502216107247226947412095111621227818220069088028324686115359293065020624673220481977816680660020068659389793411903191533795986958648661169515194274767361451581339918751732660137288117345996502057934521707874157401024759581688476905223562983444093243743772883922710485559430810099527121637063985863852411366421097751845896933259653072035562199913618796364246920400650191589051648375854196837596574181504279693779211694033073312426407451989061664265273615706615269847022356922700145978629419714633915413836505485200235949142900184885596960147086672302209979804750770205639350)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309522350535497504375315119,3451289536271081479285556199250744092350304570771785674927965767375538,3763492480381156539303864474336,305885979526585640750291681,2387032521352044518912463149794,2535609513438380717724418382563,90471439079,11151712112846314364934975364545932863846324970,2535602259293131225964594633451,301058097577522590191426284,23041778062448813709110373809429229,25962128096456822802563099775245038,421299188653489156778527849667993393601327004637640927074906446578,309521759627092029271743219,421299188604293652469446939701543432705202492052813957661069318903,51428123608922564909503351343120146238670776763519866206329592,302264220284781517201021689,421300393930582136982797171340763306776493737103585742034345827069,25962742176372263129407868882033407,297430878405763609203546880,3451282953449383271107480689820538501706949238447418918603759920519939,34979170576848733149956,37487819466748268157702,212694653870081251430629978591428778759,37488107906035924114186,51428123576005894728738446832783542159394139034019480246065932,3451282951440342818076154486726748578824661733361093423242416143375120,309522350373304133230172945,91545705234,302267762492004611255802643,281713809660911340265544472,4413800345921788701,85080490189924980418096507144166087454,170161387176995477069626962895728024355,3070166259093691409269766527780,295005647204103770776640293,1101609793560812796280038959378483634583517714694806316,36749301299813494135598,309521760131528181208062770,257528356446190115056556851,272040779520321841877621557,3367337155682124784364033809207,421299991999890700417128399163470308196374414954344219545271442233,34978125583382422362938,28272842526813486525545670050737538686167251338004572509259544655135939389,478752777568851908727479103,281709381649664939238497089,33507511276721658901699567054592834,3169263123504034417097611057988,2535602259293131190783443770181,33060384707474399075143,252571494337839955330118649648293780297,27894846130026611874635,3644650234838800546445638769485,10304058361208794047365393947499345,3763492480380742148762907876178,2268149173217337386396398394195,243021246520722781740604245,83086161844304760256959469112122809174,3208861485036234814373688154968,411053226980487224038824802,1372183347169914200114682729336362161314665,22717170333585490806856248589949802,33797822254624552360812,276871759909884328860097389,222468326869541575619484526,299849023337181875510745967,25962752021863400093087526690986864,227305210955804590183979889,32616690140372225661812,5709682301696517132684382637595283649372756858,37192960029470452226940,35422018535405181606782,51428123573016758504987417639327455755281161188068184212544384,299846662153929443692813185,307104351286022945397316483,421295974385000973180476394072737837376965085425538560226705185668,680645826161727554313344410589044968659845,26861720371111921392518,51427731248169063127657637743689804852210565909751589619276680,421297581494687717864379716186370081425675176672640711275043527561,35421856282648058960778,51426725787409643607710309964209671583392527832887941271559053,421300393734395782873120279935623537512478588604360234638685150095,37783526058003408853904,37783489989615380241297,37340461887071689808786,421287737650459800434362859222152682727504386554380757259068021651,442483380261466868974721940,379621155166037737070304149,295004614078322860752018326,272039746358481350119562135,51428221658705627016866298992199333045422776367253147513428892,51428123516134748958638986872204603579179400411604020917869469,309522645611327484350405534,218841401908813687305313183,309522645521233511772429216,421299188310117367808707089464541159894299260484909774431134325665,291384329711228145885453220,421299188530796725693395085068143131803943782926008208025573039017,3109852876490368361153159928746,421299188653480177312468088600463950161714795794768161025362402220,4209143639198070324804252408749,2971186667866548685143282326446,2812711000024906160495431031727,3367348035571725408464978877361,2812711000024906160493820418994,2990941722028486155076035451827,1267792054142494204109090364342,4090256657200985369275139726264,4090256657200985375872209492923,10304553583165017636569135665093564,8600633083084024112648552952437693,23041778053986333224013949181926334,20608176124192823071773857920719807,9087618921352024811390322480585664,252582202588480234453816423091140697025,85080734083947566003203784101304638402,253907698650631607918955630976775789507,166173297363152648434486575964558793669,70456386216586847059251190246918003654,1897362869031238288958640900009358889724312409492645257011755823921176945582054343,85080733846238899944036504130804292560,128617809089700860333219428829049656055407378111445,23041728506159402204740819974921174,299849172784728667197676503,37045548195469024041945,37339633152170874706908,19797493857452180447151076344536036,1897358344798378649723716210054997198327424948860692784030889973421263175310810088,421299990798273506749674109581557518974419402301551854600479218665,2535607095586705494857716997098,307103760846097398615809004,37488324114002409987057,3109858921414614328486222699506,37191734672094975073267,309521759915375181981064180,10304078168249422613473980783991799,2080014525801965732132583763304575209905144,3109858921414632362678088965113,461847149182795861154798587,2535592585820304712929216273404,2416730997464690779602815687677,28272909901990755819999197567310284558939586244520021604284286870676741118,3070244840157428127491186433023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1002015608583034232451148498033785645101435720051399634626826977772736587785308132554121634236247197666700138947721753157855642629707211051726782818542978268097186514858240650554194721232153999300070238085247904980197895393470161604913380972635880995248863814002290355956459368051082973318713286945904749227761735612881491115076694541906247371510715213394013684781817962881270571123705980068018332145120717934307885210520254323561534199553617658329629316081166487391479053962181084717373934529114991515886567225761929041448958552952299082323678960672648627619288564526002238791557387916538008105178617815819720049179253234578171553810432699282245886158900572425710563645360661761113898665985857914571159305658099361550299191806450682272759842768757854670641430006068588051609867166723003947310846532447329291817495738297731510765331330186045131961282881960193226271135424798242614572259223122093860628056149469701419310152908734527147819083205648977108661662059082741198432360302339935801974640271432277849092263771207240545887263453599772605867034673605263510486733404830792019444852036511457417708417914583958652310973509436150950124689678195334040903588660663181136980250100689090067101251052983744475596527894718229004158280427193038042317399972743968258785621489234096700857507726597445375997223203062551063284994548813342140666919948915850445466148738389313392966083603750371461577855231701407057062464942099480669669145276305866588784139109841774387659966477299118193020045101262047403739329021943459775806937766782466894609497532794258647257732273538599725659355954478341288016302301729472404941616208918776604072778931378702162651837351107114799942671120145969629579041944384674218049884061247027628448028136611350521520619832600946998729754785764070284157313356708345544971684302746908763257808505468923569566607325951429225555192224804311020364164324612038320704705328944366107806367851653373556311272274189920738937208168682601147392986015418440467915162283186665221701112225119362841478969339849225063053885821923487373917832102113537285211637225860742709298424662385073391818058877511902508364245566445983541893781033649614288861996292476447316708325446986858367745261426344898907428400440479494455189396129141643386869331879042392862633019596497005051415494820980791696579601961840313550054794999638914409995800750124919861718725987014231505537798875571088256603332748603380763383392869142411460035240798094475914749650620643252963907011056515600361591782424417197925660333509911562569773121098885451181591942880937956720863349947842727528104945135100596579720582452809280486706668193902991899548324150216229301081781429979462263650346485204638758273639073257258443805075502242775238939284464137614428761820737493379703618141376377679122501259278520318489819562033513566518130087990480754420225301573126881680540600288000879477173015688916351781720258101540037016520186752456423435397028487195630896443803986716779489372808477865433635825884354434175363838964895764211056060051105776949197141111402335812497214462065947034716828650716687303733169180140197787570374517850725930574772362976113499172542340198798932746992066648775158404631963491297382124826168373791316178043717546822017253812804203283137725930819695750053344691020033614780995349690853514347887632943055248806357824762803964841157448756518704940206987710130102891380030172723076791133335614183785046829138644225033558912270556613074137)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535592584787124932802786139136,231611678281121859963615647139038438659213069902143069450315490793610128825347,421300192842632297391592815956072744559093490952758268312465349637,10385851542738602978499239236574240,3451289536070140663965759350505465396949441525528835491321468322487329,305894244640800547561446435,19797890041790804217986280237177894,299839283726515924628970536,2476177510334213595615309437993,34536502762275232357418,1822460533715320677875035839531,374785747035486605189782582,461828554846755158048349240,231611125993116308695633617949249739491922941127756542135432766652552785599547,2535607095586795531661597350972,3451230286455245869337016441300420750025292234111456224066288640498751,421291956108028264362682625585203811458402328131272962941700185153,308311653576219420471172163,960849276335010646989219394831348487276977704111643723,37783489987422799666254,3783298310312817347042902776912,231610684200453814833627133571392893789751764976660047500049898906991431949398,23041778062448813961316353404705879,309522645611292308568743000,309522350535486500937538650,379621450331966117467987035,2387025266911683102404143881308,276871169560024181851692125,309522645737445878182714463,295005647258153567937764450,309522645737434879845342307,307103760557867022464097381,3179184777706134175465432161382,20771653705707346338470061759667305,2307781386147956292213910674539,291385954105731089848114286,2416686261453242200228716780655,309522645665377289028508784,309521760077484977357626481,2535609513438380717723344641144,3451282953047354520907290861500819044262087180813224361983408167885946,25962128096456822802563097896197243,51428123561032079257444324519421474782946223793282151095377020,85080734143406172115689785660422921343,421299188604356511654957750269343789107158623739707685890385943726,25962752060549764262578407898848507,33650122190237037894909,3451292827882920550795755142799249226596909987968858347708460255059342,309522350535486504961482127,421299188506321694369750460238768380323441593882371075177702137268,3496097430124663032834954894773,231611677917108271677433426471406118732114345029554853431832908072657536064954,3793203037191682791815397776827,28272909925027819622496082157167571872653957367129179322006364439865761263,15543196616770971989294930340470285162983929539559123017495644892888607658328443493880,14273789207412799088627459738562970562116591100,14006109455061010765912597848816883751680810495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 658485608863360810185988067472531610143167759484710062443219019164864392441283500530706899722468754659527899220437104113231066361870817294336787963154815175638239121021604291974740915631204874637848207855146444442190534945175391708650830406904863286401856312813669552001166297513563531959869832576494047053976750132895573250719863205976821043969849582600077457403537686135398602226252253715835115065029375230011269241885230087018959260665884949934239882460801113046983452557557179969482023356163896761856934381947337542138135657266183428361464113936148765899828921712402710600943710988912926135015038677916365867273384463103549573210895401293118350723952665771437497443870070382232501193071612192643271057383749347457150989745693276814367952075347039122925995103221094143545511427549998362399582646736956432859429711699825510917866395931007228332567651776043515214690434179339990523689105928940623819445663261974910087682924396601892168921804923957034433725144687204811767116328806325739391909668320290249920552640415500389194169227714705404364324314938150424720445230451115710429564263799926440644503861454759987293311320316663654705369377154181368472487047481831141900989196603211131525121613234109326040585734800725805731693237862456588486179343140488983126984639615370843074175839809743342731039870519977568931890343677067012348500590862455823942449782050065102960361097424974319457782604492013542100187673393783779038939045496115914793238617400726131851526509915562586782315500354710513024454312447929769965225372102964626305766848779723741464647677969401804914402404838671877018940629168157109530421753552194029826839803479162858799773514755532594328221748191896342161677243375115887841025954569607708693621533854083600617216547660255149943615511232090255824220409626372722283611045399814405052506174756491411866748739804837481764717194551466532163277727139202620601329139187166270281897337819350682983365707503122286650495876770392518222935666591358022130368283571737097225081436137765812198799177420240005934052435188019204617999061057724925920552038583843442721975589617444970948514534234743649332681235013571390747423532342004520669234161609757494007485560264907086831278077514380599173104192452891774880184619702310616245959099122173719172817770974964680265680072542971189043421068334347689647914171710344109289555917511954880772509934452846761850054540693478714180497755228645699168655381516081009584930482617328419021161838305318118739385561591647206352629227258133869926013889277012648129891073466398892861213943315341803634108197990632470817626117738246526992649871056140875360179905241787298802171649665096422744991109069705299928290026216554110314527899296663107899541798082142881452158688680644422364732693864660856960546352256451049204299080952785869402745875998229657478055546924520940270857050579814361823080265099466297269739148387464724523136893615833260073866457818889779941525130218489225681152920928366652143334560819332144538760394892747927578707764306538455357712551691498443085819903475450054)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [304684285785520993186750023,5709682299035464655925693369731698959655411276,51428123561032079257444324519421474782941648892623698627829325,696982703574168036743981425095202143477327,213351478877943934578174558548930469464,28272990841080372240272998465169080291992753984058107540592374466508398180,83086161844296297776240185505529601718,309521760077504764539871023,309522350535468914121023427,3763492480380958365525756190660,766317930629993137510931241137857612765512684494233561,309522350535468915193946074,309522645665370679878852571,2535602259293131190792571592670,51428123608934622744031687757101214204116532679132382388723680,6277676487720903760702834341276983361190474211711649161215]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23513337380057704333597532868747068176682456534874100092221682441384698081908076883762155856373987942478179846675682471754688431545523762683248291934590473403302863041654397343560022158649969508130283028364582681237554948107151610682444927730878909581050067466578779763997073718237983870545568729230062560858455239878423615723756405188354074776237251001557579352314022155682969181954338635814189973239979844676330716391722245615504456200894781304133899265446312830726418885119045655857619771009476325648383111177636468977987541098601602137212160695722888800347440168560346318402626754371495172012964535278912705385870702766628000607563812128252609277100535998975152957348234903013674892566735383705084733331904671893816506710813355288593671691959262646498291442095157626984320817372204028309605637881371478962355456055488139950509373787811308584744873687013481283222608204120560428382727623008974567424810536994052290972219674911108484438448290930926829169141262160646864639376077959522223747894784378023162918823249146178315056436260285078204483026447509401340963339698751004614596780241494670734891188896715558346976651580193248276978235719572959543357014023382054858652670250174791692059945960347894583343813571706938157119004779613566205089722219856391092642337580482090703054584945911345076277381540407071069023965870940735494598525889444004510795080668439881299856383609960799800788112851843846695467911279949720825316510796341648922724507844546379561208423963543690358308172390957225338390050845123457361137607212434528912228740180564824447697653597141973193385049288424741676490462055916064859183949533345109229840832844504407043569929748431191062145851436873720637048656231514122621240039680344199309535293457159415779868438686924532750603035943025264417431297636104137803799191672963134960924704218168877442793532144737676719543077930278655202901421913261598852309054921000445163939861622766855203053341513317737274576699638635749457748680170272293765229139395934161321764076412879033109869425654006294459702646818102003017548960783550720904939557972394026074791999575704796322501251605005593330170998869689303219981783803340546573663118216949080422769434195928726808201388022095495709455203985916737862186999273335317929828212289542094524999820587605296793712246550521954749980826285094365227324565031375861987324682084654461958033542804265272678901967624067426712506979034554308566134302435670170922794000072035459872388914077359476281267236060448417392040023660707704682103866524398558767302939879399152552989219467848499249077401565695843377777835317207060810212482733151890227856860682436854324765227124446082701006876484688546116753871919525073303397256957268854048294214966505121012496451766319149853858928671659150608177837298684963777862411685545713415599234604472692395187819971493291741886687027690535018512385618809591012133565512075995759667448721254451153745917468778294443160604348407503947838951209999234369072)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [276871169560024183193870339,696982703574227486886433140666165929943052,190084633999391830029682438423401930765,4090275999424091667344141688847,309522645737417289002295315,3109815400085126236027799543831,10304058361208794047365393947598872,3119687488328099291270843736089,3525789855851890215112350801949,231605383093062748445071982254260180912912511420208657694530856271109417017376,34683914569881133916193,673062790670160680884990073284881720227919731867298675745313988644,3783299521305122741461758976038,3119762449255853519696972193831,2535592586705838537842411216940,3109849250008075445639591141421,3451289534262163811478246558600269831987922874641653459770955713650741,231605383093062748445071982252798500831504406585401904014404279427659643101238,640152699523736560041890689633733087476045376947046633014382698551,659898754211591032547750319824421293535838207334649591374566006840,651671231424985002336975473911637867633161856000745046314148864057,659898754211591032547750319824424620158075535328912945630891909178,640152699523736560041890689633736414098282704941309987270708600891,653316735982306208379130443094191891515907263872115271921171570748,231605383093062748445071982252799169891975975607806617748468906696862507704381,231605383093062748445071982254260180874799556204582290964612551248328184176702,28272141490852386284798825959039718031562259672972992668839921843469983807,231605383093062748445071982254260716158025182583190502565612412438354971533376,79549710867307739543087826405472759438834517951316789044355137,1307904423212623236130460206724409060423223512029918324671843481345108635803768123597934239810,56377825827973983313989,3367337155829698736953710190667,3109849250008075445639590813773,28558900526089675608296524681814095,5709682301696517112872505862614483629014392913,14929596692195906993169891098075256,1709784646780773366659653855012436197449849,85080896283817785163665322033730822271,154209109150353388801793822260113711232,1822460534305670535827316449409,2466271563903627561579649998980,411052931922660649335398533,664292329748109851069134687923989281120390,25962128096456822802567497016451208,3070215825937757376390993780874,309522350427382523064328333,5709518932262241315602464264299583217519501458,421294166408073654956976099984132199786949492706178665281773019283,6277859089928215026899508731078053969981011320486042181780,276870284008211258962714776,302264663042668083249225881,3763492480381300654490329718938,28272141494143596560995795276164435349089192370144236300909464224065822878,31436566948994058133669,309521760167576760308506792,252580904543996712395385896879654740146,304685907207250112625549491,3763492480381408787072150282420,2248670961509874850176664857702510758207679,252571818856393613757007678943158771908,299840464462251830116393158,304676167740719142908240072,2822658041669001642295201636554,4107749086650343628,22716853391916786698027702912458957,696981373615767788967370575634326090686672,291385805829104797376520403,20122259999118463997752442510647517,421299188310168251449623193747252923468134106240303788807907352801,6277859078601577337585011114999496516429817918152564973794,6277859091755092073563137378832660010876365095055957860579,6277859087370587161570428624221605512727516036088160231652,6277859089562839617566783001527132761801940565572059046117,33207976850400554950886,309522350517430324744298727,27747164064665387049192,499298908349729660140626153,421299188604413393665440778991799199739024311997088160624780681450,295004613916182279050862827,3451251682434281774590668617078593000165259040527478132199157660557548,1257880076069948437562737533165,2535602254864903716616667275502,1257898205234768078945442570479,3109856503267827205044978917616,10385802025136883935279261779665137,10385831759876785952599403114963186,231611678213733514238169962127151465594928150729888671807230019954825052987635,10385831768339709429784969992773876,10142413171556249846133802480869621,34724099332255402363421858569462006,33507134947786305012361049418703095,10385831735697826784416854743261432,84416120086063570990229074940846416121,253908023169185266345754480522927448314,83086648671663730686843616574586757371,83086648671663730686843616574586233084,696982702518977619131554366400334152900861,51426725787409643919958857027432960787678652908151052365111551,9168609895973645505203130618913025,10142353727457689917378763070284035,84416120086069615619327148086719848709,166173459780906357072363864557716840710,295005499630151183516180743,3451282953047575200256771558269846777964355372976054470680196898791691,309522645665370678268043534,3763488853160777663870545043727,2268149173217337386396398952720,3451282950234771485952834762229769045674210991943084721823099642618131,28883300218163141336404689796866330,36602447800010035339547,309522645611318701143826717,2476177510334555939558418129182,122303742949633672072599960972804923679,270826244791447953365311777,309522645665335493895430434,85080734004733911041550745019358290213,1897311298298370035262029678647857336276233233297275227271618079212573023237513510,309522350535431527503634727,309522350427358332196888873,159522613688678429739258135161049981236,231605383173944236361954326537467698832095215412492234569448430563501320085814,51427829291961064425178977125804010076094546239190642805612855,276871759909884330202276153,295005056854212828848562490,6277847114749174157703423704140486506554911922347532263748,1941308821377711254501098430790,295005647204103772118819143,295005056854223827994550601,2109672296007189433541062336843,309521760131525973862293838,3367348036162021218834153349455,4169533181618947636968785846608,220049884628039459394691409,23042055352555870766752495372378450,298640689669089370341253459,2297893584083135722607916261717,3070244840157410102094338924886,51428123584990841419639505248170245612695258540787193856565591,37488107697127641096536,3451282942601178227644980638795234601978228171934987789670306200592730,1372180684819442497272825006425504413000027,1822459324789465032247671529821,270824768565526694137340254,19797731541939723078021076520542559,257528946796050267701944673,231605383093062748445071982248413639096694832814448838016672240998520025391459,257528356446190116398080356,183777976041308259002786149,2535592586410618522291388588390,290169057905317204532699496,198285677884097350955344233,421300394028676817374980326721579922246800539593306322603336442218,167502525002367305317672434099403530606,1897368297558592131812212610600177927900481054657455253712432449473319994003464569,305894243776030252389769595,12282968514462227892139574078968115349415619241520624103704765070252639596658646921925855233122687,231605383093062748445071982248413639096694832814448838016672240998521904505216,29856974723800339592255804840255873,309522350535486475164623235,3783299521305122776650426032517,5709682303027043301730011855023843929941483912,3138889131154653661585979077023686343558736944697031467413,421287737650459800434362859222152926096598074519348844281152938390,2387028896198043255503705383320,61149518437970387446862592061469237657,19797741476890780271250157168894362,20690494345853826389068939088994716,291384920277302867188097439,421299992196062092769168524782710778046230897709964530286592958880,309522350535479910310224289,421299992171542180558813436574267848726685699837287603126414516643,290168910637725959495098789,37339579102378276299175,2505862679259589916954194649513,23041778053987071111786897221493163,32912919032622482006444,6277859073851607840502037125055031519088681575208398528945,28272734687024206109184231944031590528046114556836143896351242608316424627,25475944480814817207829395441787317,2822658050523853139839573467575,2832579695427316550430121206200,18499736590530773621099648954540474,309522645467177119419146683,379619974628471217819820476,388082455365773622042763709,213349856354515998466567698872810676676,3179143669062061910571241382342,270824769051853881242329544,81851763843860230920230321894451463037062415819211,85080896313541645766305691673683796429,1219710258334838891068355997659837873005008,1897311298298370035262029678579004531480124070416127160130956245370817526202769873,2971186667128732985183248458195,18499786108131754740537671220306394,36454045257665012638171,2535592584787088871020418605532,2416686261453242204630790316509,301050276248127125394170334,66505996651887078614928819986096480709452078293477,274495966981184685871136544758338822630,220049883060782391560118759,4103816290599479792122311665905450514641461740,32174058358994058977773,23204007592447390921342438517285359,85080734143402543567235408905850757618,31584104822205691109875,51428123614920933450539066110063507278922427927643082084753908,421299188236566561313204185330869946030696628514083062615865467383,51428123552052613197683258984875070698406332819434047106097658,3451274719296702085469263445964285310162501647935944645352767102034430,166172729059506660381316098211758023167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 35437313168815250891451425763067865137372603724414368936903242564321780987724224641510446261585686081402017313146194617649867171690384468590809847660677305266458190212792384838290859776844161954914253486824060896220160062867287879427959321432435860672842700368125488507501461009650218459565331058316446162969070293828444118717877790801355362926398994041845436947625629492772720252534925647146431571661689436837654287779753831512370026760107760330038662946369869242789321890090708053026810840309313426024569389421379509933327556333587871783896007696857436326137592241975104832773382925603843306571172579614725163896867559012596723783044799949224323440103961264950438236545577440519426825845664853307043228335546690153178082855979342473097253656791226217143892078164693838169957514570458123356502740626124679669695066306393278893551892881126097765010320717485978195911196866767135365243709058070758695137371089377500246951981491689887988778891664152445525512784498119012235749707662037312073780386243849463446048118136045622116308978199725224163178467362564233976111700819072878221696461236791158567199891485838685998458865410890789351177366024084398975790702340003471312383813980579432824559587615707267231003071559316348328725307768833558906384759778588420988417658038373696304725422808959959265684945603596856472987271247074552947829437111265373552426760497478919527278230173804541795864524162762278448860855992080236817003686850869508530215583320559512322439516903529364837418306365640234946753472981295507583507816368540860027527041442109428299047157162784788313503222287609994555606439404172399670214711739074594969992869792949675081875508138489114488747084101402822648633336451720762255454876910435465176876791473093433926536818328156032818450885297390435065119807048061945205828296841329148922561756861018913995967582368424440916676535230893244883253545084805902501204707161597313700903749322355262825689503009123377013586659206303548491783107777944668254472353997068537515030717946832073676172019265754895109826330114861872141571089955745272417090463125387928183453448017595798945619815934742576360355482519536330571208940108943049808184047611707820693862525007600629500990971038342907806643527063148981620140476933648281414835123177610979966934163146521919666273722535692461043538293961292127896729670688407891566404209413408547660421487513886471922231777270090770010264824014023985865183089910039554572249987597026764373682374737215237782369199394555615836738989639987923133080296046811276632317277220837503047487691359989604892569551527081388200244905775527755068679662559488734416384752765099994424325547852942101858086402934062663705253620096418089830903795766214482971109092096032583738733641463316078029394228257345002608214387456977315042705879040402321137461339586028849726063579607079340819487942908332749399905368566439907758340663280992863139392969262121748379118448824356232183799178833816478641210428863559758087461227947979560660150305594884413095970318195019476042116995732044427780470706100641538791497526052264861026518442609602624981009410375927474026748848483623540652351467459672373410658465101637286889120397540450929867936589088631711629058572012952695361840284168721568578938940550932033908065315269380209012532609140782607853441430283233223220159157954127400286496609764616403721618058523862270435534279441735218329342994691622685531220319893710178349041317175460742325501946096627971464369095436359423681670227551431361624978147766534729521869581129743369360917718988546058291664150690580956983129824429716603268438677406104587390514715007011843247435231145893370466930474805630999971428660964356345010675286450746841633224654989997673048339513046102241014647738603231167298011913108206016392869782491375905470503485179560462557697813851940420729683905712216963765280131019100136723317032)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28272748160414517118941643240309297578886956144004964370169297593518957066,231611788655131994134767065313387763490496912405821266060710649908038596469259,1307904423212623236130460206726055971100388271792168569526291876189952708326560673997439312408,51428270755432886437129860812364757392354907515638923565900313,257527913670269359289573919,85080896432393559910628975008767975980,5709682267798363366064926684111179056516440712,2535607095439077472669736936169,6277676487720903777045030856666314148361320403843651904329,27585225986601521151314490605478730,5709518951538156872677786492638446969074656076,26043881735236867899202532417643343,500954137036049502311660617508715479311186,309522645665315703492354899,1267801728500530170732697527125,379621450331966111025308506,23204007592448571530990749651608411,64472426158248702742460201314458149734,19489294636437643112696114282698273228112884283638858582063383028493542365382391833462,51427902908612592971744827985379866965620224083290036653433766,6277820162831881710848296745053776269577552221994469991419,51428221643739850027584948630112358897819058715739331410961404,3109858921119466405711731139581,26859630445771010319358,85080734083956028926662957472991421439]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 54266152451174548925413610939596550960298818530374757021015987351303633928206772178273878824837007974633951607527468616203067075584289695445868054406298761841850600431092898388978538502865591010397368769641581270883034766086254213423574639733629837386787489286832818799290256679201436137194898466683576621234020976147057074076539114067420002565286169994987191045511989084100311987404514783067051023717977373010342397521301719153704904668595743182385891588974533977520064414117387857789642139560161530213268523753939078152888543221986297896299123986351788841782667439196202132195681005601142557189235650011189000360370086255488953618782775766975728943710412002699887539372617233941351876008181496934905726249717149735434251862252438148703203893340035596968982599008515394564203231324734305448668045885469826999597751534947899751505136562880263804429205389686842579358288848111070927619693010716043782636752926940536472719859065485470944774857719463728234685226056382069762633359242272371307623396883533954492268819444438418661308542781878973817889211087089794878739600027236621255623842455589787195682315854518739203761602565885445128768605043174158855006603091406945798757615631037846203181366273917909151583828970744870323955575039525087723926317410205075292070689753485782849775251850587992704327665564706579601333840808235297719081912384129004897471689268604733753897810528175328423600645396262155234254410329134123994293079189235220119638845346649845276486008188280746790191927992428946893739136033680283392891477793904330464864626291851631965128747642496657744300473294075213302135858591417771200709824527686896750782175010579273684445343304673006920083852742671098790117160168940562543073384928735477387495493895418915948080830081003935227461061450657961239559799446537152607156704043163595123363627352145129307497838333700352046028920065486855604095210436394277742839816867441583702764737625539566387590551109699522210037456121457353519597447287891464919325828961535780760068075155897693735281655794351895100339435835449199658647888022361642077547944264322329510706569639581955636080618923487519721985783676385876603782645645589514543393757863137171499266450093070738635637748372159632521050308758168584309857205773389469798539008138398438739864006074064066319628627463072915867868000197571278626639284484402807194471619502347372711573721679682036752803904950413766082211673289891002852512895350422077183178465278219445610585337856487893548441900906259991292500081827290622449516870287551388006664910039699462548200627454283678221063566052790364846072448944489529161223466088998868366953246534634189017985223244879241682281479741496876379122071956081101349115611759826193300217476888605317324748399004777839595563551453604544959409163192856832144701064167128010370634452101262894554772173523505728467892314993351593058832054225686614575164967946700921123932179401399434365951869872689409676648261215980697498556854410178448)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28272141494143596560995795276253616549816367058818640039528283297190683648,93544669266356583844167505819752546371997855360073,51428221664691937500360772865480384659639692085526780347065422,421299990798249559313926460117824737095266480874500399017812206672,309522350517454505678578774,290177175950145438522713175,51427633054701755657116684967789944045213546037381585630569560,51426725808363923912864960195520244093897046502367516378965081,6277676487720903760708818788469698070373531632998217065562,51426725787409643607726643516198996592762912165941612785869915,304677644146914148392281180,30107896884559181423709,28272141500725614790280619810382750642100058149789605358846580213391729758,28272734626135515561709017518914144451743871531468947116666453228914648159,34535439787401395217504,34535655960183509001313,30107896891158667109474,28272734626134310333640926653334541804204280186897844713975483946211648611,421297580391183170828870029900523735058280623812266642778786538596,51426725787409643607726648170362963523504421008269470885389413,51426725787409643607726648170362963523504421008269470885389414,51427633054701755657116684967789944045213546037381585630569575,51427927293845601907821048571841028597731858592658431773942888,51426725787409643964593020513244271296977672019253518735942761,421297580391183170828870062576271833866997630143602355799413662826,421296375187664942728483468066827475323724585498755361626892706923,421297581494648806844787418224416315487221649780919497936734168172,421297581494738601505385028899710749883343738209647158432174613613,51428221532992005830970450923121284250285459406026645085004910,51428221571904121549496408394564842000148315733610935058605167,421296776922181993786758860935703522907450021944752318024797561968,421287737773062441243893617776311206198886778238820791449948169329,421287737650459802627016799422112585574797391527272876841513165938,51428221679657714266629218747886117346654430206803529587139699,421290349169984005372273208361888311805733606296816178631581541492,421290349169984005372273208359229206777056457697554998198979699829,51428221661698782147107083688999238122236744461271430499050614,51426725787409643607726643516198996592762912165941612785869943,28272141490852386284798825958593566996033252757007068361133334891071677560,3451282950033364762057425946188488307343814841428957982060625901036665,51428123453276659663264850537452444788081349665212997368194170,671417286112839474842835104102325749134786946114193242362833970299,653316735982306208379130443094194893579976851592223863865999271036,640152699523736560041890689633736089540114964667155224959210398845,78143640078581123051988609574430308529790695428106278444082302,80554047144969608465301552712942052433573999918780467697034367,79750578122840113327530571666771471132312898421889071279383680,3451269787604481784744998634976956992978030273846966117993258033259649,28272761658493825074401689106797645996997975247764530942706334503183230082,37192905966481294402691,28272141490852386284798825958771994735693305200754674190016180572305630340,28272141490852386284798825958771994735692412715294066669344668889645491333,11151712112846314364934975364545932863573763206,28272141490852386284798825958772060077883933420799621895216358940228887687,35422018535405177447560,28272802101705035757739395084638722406205644704668393675109515016159536265,28272141490852386284798825958771994740345765554224689659976911165906920586,82160985189228598740843514805283413113759732893957357879075979,6277676487720903760708818788469698070373531632998217065612,3451282953046373613002330743098809807707442904667956546177195391755405,3451250032509884680957963068403965555781132645518631837253427209872526,6277676487720903760708818788469698070373531632998217065615,3451274715078367107672792493057714063143998299219420719550725815706768,28272802096759683068304917707585018219478229708324261040618885525151851665,1897354721436207828822931155341295265800296361735134974445369714663656474534651026,34978161645170424456339,34977837320018503050388,19797741476888418943878138688873621,28272141490852386284798825958058305553795755958795024171957060668764595350,231605383093062748445071982256818522494657377111483792391554941310128542885015,28272748160414517118941643240309281236693118498183127357838094677310350488,304684285785520993182590105,4594214810876880026,1802591824586478829138210628784,3169277630613869799247730156725,6277862067006604249592287881122283948914409087895841187141,6277676489913200883532443131833280133445422236549331723724,51426725787409643607677618927635458512913454787356000139519479,20771693322210144116268522238944763,4192894032196291158623390878493549431511000575]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 146411968792639443336280507709265494472929388878294038141855583525118408666943039333424483381630150742251292459365508043948939530390268656872190370174296051949091686850949358901119760735607996562142628324438729166828209392205225106194991688438453267348353289860384291616191103196051106380770418561155043510406293005293749319684211270600502719746692621264032931058212457322807927236354747103285764258024860203081312188930885566705775441197884504974077225863505242712701803684375498436569707138010924447830365797851652480759329858877918646448813850054112252897752176304523260539438531158492205779951266032560349182002207097990429751533122961856435775095791064428485881232109509631808887161626989705158529670511118912555104093773624057463196106605280495402837470780901190418492127969059548472866426318294937866915029640904178827943123858845282825777482454459415142318259423830694417372106766193708153738810209203891839067468889751420556027874493896078100366316237770451523839043875556267579476461070658473917673364239769537727758165136563364641879085022383862434987843031106408933108701757635345988663660264663973429308022609907670890434403082206273093491686203426040241092954277483378683545280569850361304247718146101711243348275475006461413571804786689120397940912510994661635367218198982059006953236272724589175847793403130252670858085599969659222541097442819280584297781290218647354587411320461268630274794988452920241231234259152108448204267588333789683446897009559715708506086373850789645162785225177663139244014196788000357214528340064339690296657292733058082475200598671484622870713931434176380749546092279379798211414736485068899778544456463478121213500314097069007816236802292111610908269473675430261568144728337641434021820868416605206006230708361856998957035696781413056198984447362441719259046988505790885198359136598964760430319301739946256217631301199188633333548193420952862951472609895317129081948732263946106278091198377291218340790096107073689877014421873733187864569643627339740014117789815870942375759352409025128220285082405949545729210621664275755876154572664235470080827668861197812123485153488487152431350663207926153698913201766320630962541168243443784715055266197936499491022584907280120209409187895788120909687339061704466866699014009688780956404050453241212798257659281832355196365028282375290102328204158444206279663733039798522331010936200450518383872726469286829431662956235092732698663123025752933406294816455632098727679782002766270146161930018448600519791602564294556816400220098457229149574750048726348658770499345716297433085004687499925517712786530116391033195624928641184447128165332286473050204242229483957313308866411019975464911493996086372972559797857082126353835786810940705619219105798143757256123802633983099357243042706984740624104485210477451787569930243393649377885392523615927964817497213457057424159844070542020304881895788976290138704022111712812649913225911698636476605546861930571859233459006546340817952040575174350992434834856476926040939395705063452056925048451745109364412771875271501039272873988113505602064523999673600679455219503645823813996168507596681995722877908978982)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5351970701167052459041836589827643901889261869547720096845920643655191,5709518945554764682175115186762483932917802520,3109777922941762106782305297947,680645826161727554313344897034982282667549,25962752094399687247816815367071262,6277862067006604249592287881449156946915946888645122631201,28272141490852386284798825958593566992045000802739327019379112037717255714,653316735982306208379130443094194893579969597004180379790717396516,640152699523736560041890689633736414098280285466249151353419900456,5244130914498449899863168529479566045756089925496303388999298108925481,231605383093062748445071982252799169891969993757247606008811526781378222597674,28272141490852386284798825958771994734363184719503106167342788683491321387,28272141490852386284798825958771994727051943826206296826319084329216943660,28272141490852386284798825958772060077883933400987744530246019724910437933,79549710867307739543087826405472759436415042890480871755654702,28272141490852386284798825958771994740345603186001880630677268417873618479,28272141490852386284798825958058294657448773595464965708584831470528505394,231605383093062748445071982256818522494657377111483792389636371798290250769971,231605383093062748445071982248413549833820353456328086582674529352730477209141,2379064286674516981530287388024691556166052789053810286180734642830545188534494777,25962752079892577412447866098558524,19489294692532166872639169144681400424475646023277973741006920746692451717316007077449,67698542790897686260965855974212751613396375968518125014623818,301050276248127125393155659,696982702843813119293798148591810379392588,4090275999424091673941211457103,2535607094258431808755455010385,16415341244740042831715561625286403323728438869,208713946784002256839533280177427555931,28272141490852386284798825958593566992045000802746581459884641537506584157,5338490727833477139144503082284142065490429130385887219798353455785568,3109834742898240070094595466850,51428221532989448158438288588601612810169329911560137564137059,10304583307029900516083011270190693,290177175950145443086116457,3070233960267827496788071065247,1257883702847407281449993217720,51427216215914640135347205513276429722697236145552802284742329,301050276248127121098679995,51427216215914640135347205512951554619337019158813787410048715,24421259233415234599813242592306895,252563461612305570331042327748819199696,1393966066892852104447464275923517426935507,309522350373323924171302613,19489294636437643112696114282502080862481463830973604953070734860072639508224569812724,309522350427393520863946485,231605383093062748445071982252433303866242900353987558926015091560379446798071,231605383093062748445071994231997563342073397462504915049192930018972956272385,28272977366036118973395796585102147764752983323726121877320738726837397291,51428123552052613197683256989978362018343365345751185696401197,2535592586705766480248910161710,2535609513438290645730796742447,2535592584787070889605378647857,28272680706241377791407298689746155873298977894609241565947267245488908083,2129510768263911259776335062836,37783454024602115385141,10304702158944044785323150825924406,309522350517454505409947451,309522645521207120807569212,51428123599943098849742287802415409014129972886024806468593470,2436561008569273250905637693248,1897311298298370035262029678626903421391127512495477775250200267546015596575598401,24339961177118580614623372737947458,309521760167592153471821636,85080734083975371739830841334800852805,51427657640486404530974753381931791373547842740896072826005318,51427657640486404530974753381931791356622881266291264380118855,51427657640486404530974753381931860709070375098723129749317448,51427657640486404530974753381931791361458584544749781078943561,51427657640486404530974753381931791368712139462437556127180618,51428099047097775171622014590572670886757660904313772328265547,421295371390864625917745179704785234981621529304835839586518968140,37487819466751489386317,37339579102378276824910,309522645737445873887749967,37783489987423336539984,309522645737445874961622865,421299187329245389116818958301290648649924310199574769222242182994,302267762221753456221333331,379611415068972046080714580,309522350535453520957974357,2525695110577859666619090970454,2258268626773776076794390751063,3109856504005696967994166814552,3070233959382329738054484141913,3486192698523052831414101714778,2535602256783509215467315275611,3451291182378338802448875262878658994854498386018548249332233431590748,85079273245348761317871070309357365085,183030493772957144560509533866563794853448111904224634639654473934893690436269754016507742,696962762638935165121800108964654170941279,696982698705835094834100370023654982952800,1897311298298370035262029874828241212165872522900862049865440160303096330724484963,291380788206617160766236516,2535609513881102610678624528230,10304583255039596334212659381970797,309522645737439278428792686,13381971624003563297959823989270695592199366531,1897368290821584442036459998878741727206765466636244629767791650367777979306518484,28272963846566658432054022685473895529623446236273850002471361791801599986,66505550734987755179782827598962283878527743731707,1802636565616162436281146320893,28272909928323248012925622372186262577644616564936294316614096055480264703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4821442905069309596048391592861717769976447194424022359693151220427731106712254654278798395400702603860713752325191945098196382396719121137560678408873082689308651202181422312142365680249034945262282188946956428254272651763838545014288008511455447801513088986552834496831660555659759304385380662549667671994259108150317321925859471778274300763166692700544804286768599937538185001455032370965121295707753423538065804085347915503512042140873708040519715813255155725185475103246219135549141745268817634475852967590850765349390926546138617295222004006649079329149866814302973170726536272330633327795090586196606324121174328027065117357110787198958901187920289212359790264038222526163520077625233098962213052591777972639415017354655231232471609367584908433400943277827525742211217275474120121117745160441028164546899802675399043904152841674462251551905942387367164042815363822724589766581874643081939288568697589705510849624728147050812633884719696542255350537164657950835377504329986836037369061599921810461072582880359866558549478427059732025591765594489269203522409372813199668521920776157115680489814136534233317781657820885622530004601671488689112683983118258720339566456108765678753102897117014339377560060645390442279112355003632940094097100180091444914091896832997085579640736857996683117585028613897047026998707188766557578791349998690127727162741274082562699778017487851390696217542930077643564225164322328995723615022366312773220329230774501459734859860354100869702614352443212692479931410841930964361627433321337043702779532527351220764992647828644769771596829463461564479476525319093650023887404841213855752761833716116396394263535207688390231695877956039292091912582265543609488638255166475966167867969699147290491785034294392452086834444255243073123793866451188139274161832058890760229804388961945271158387339772321076028868889738789594650982583734064989492428243441698026723810091009844324659765488509178545112218313148256328247609342126743129964287683187871131253197624439576717791377514009272217904472631947340036773859251544233091175843181677405230244251800532745323015864739003990992760765858146934503652765133419436517208640065337934761880377857049216433432689550946744357631224799841808493443934205170747425858005207595772913741979949890434941850945975744320430548217247348332265830869039720094050240826703537963628964310533128238127337788235483921107587564113199292609438688331329011911150805067986208851519835404605946272136461096761093420413964177167042463470350450034816658686505600010223450267980943894680686014958331214588502302003652235548838944965091455563396214307998885628047022041750857625193970850119158093008020290320200715679571547545402880586161087644456078864098742861738893621957019468156490872461866547923740440678921946376812118742399196817011887730836190315230605520040938075287787934945976746977878776075073155840988374165459708271238036117508197478885046798659767784895958256134655872930483254559408616677064514415882593232043833914982332849759750609222917060337122211566089874703499187703189754686641549284468391994076979024282423407941496504094751335665200827768468324740836518168343793910360222769349156642262983819214435023363743204424453652976973505909690177291718513242533422383348161724798764501466621945626297268367265746590931842985593340985098632)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419359170842272489374579214503609229007825005,200722352237835079918160240026747087077,421287737650459800434362859222151952422028363662213459274835601683,4326823742584786023537666192282773117016516931,1257864355311818869322107758919,3070244839714706269717056498000,3451282942601031105075517209213460965544362836585485266199050422495599,2080014540567569833150925644613477519567217,3451282942601031105075517209213456976724441658268272108403782904097150,28272909865787646812778636977876639553326625876360754511658006404030966228,231611678281121854941296707755234004176370904809519305460294465728765590677978,231611677620532402690503294434930290539411111529295624610980387992144087788031]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 643698649611400395098504769629581348454382014432226430630678388669848145370197274807974814369692970673874261283927338516713360170984466747367727151826041702878830533618297032441566396559294449560514387008439944025391941483137240244438525156938669669885947625122908782253500646762361653477146648465611817992403394004222839251708976809210166917648520353690281729636406236990060607287874621816037031794557360420788814915737464293039496768026441558226389208808566600672118475008341382392524013424362743381015399150938417694241456769902934292079729592427088317793438866638503625854895610578936613498782175443270763599827510231545718376253143978327227332043615166060240661273365292269273791137742419073927532254667648922449989500959097500408770380534044315518880423074705155433443152567645057746029935122829087838272126532851092453185199380357561921449801018156175660012726388828388180140902485446340776448134311025572340692735124508984043134450280505124212898009004810916348463908623902789814450539596284518841514965793723860485511741091469654008144959043457635588091015219925028753969008285276526550989853012762626509398567550706925295493137308064288232726087870650501705051561928455760859172509496764387809216345344680757043910426063766743800003334056149548307960904286524990992917580387066878940271319595932372115027704939149335716207344884515173529199152036827998624199267555998236845705734379242374288893701113346862464714730154024535055008313557722889473229690153751476684557376987628589586852310987758155967888421401763471214598433891087967766588789083261962503122988280231156354849939334030496157188343861719748682496485982348987774212140734375427315258804280591266843044514754330988643162809514991370702840828192740517865316538944968789745186215246028533138335278710006507562304475973299330723903932075213886829128160315475783136531411601492087642867711191809568859723113792324136749841688419095918090104611895886562716721783956155918922665596968456333780485046271835928919767354469830194475851398133845749296207765118057911931786222102496779243151271147161992539541035500253638318386597979085534357129032029357731170437763652785807917840499310850055568492876537991941456951292171977023525018675826133570548772119104426290269134487481424907914233061738276220967716772454357098448085997251377873102398186240406266197688956948629064253098579855046212208092052423163531336914263508517340966350010604837432356112854845743353684551207432892717164047662669778944661226974309966644484726527359444926469188062199980425356747010182051723280653616036469520009618492268905775266879245203017164238248684296398846072387793894773682386565444751503145688756986991020877866568638616474110511881648139802656444084158946699873128046565180655484505956622023298271275169424865004784927797886469607951010031263914009986649)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10385831735697826784416850179435011,25962603507745050016952017342147090,51426725787409643607710309963641595754642134236072655604066896,14929656102436279525083733486217811,2535592586705640326683054877268,28272734626134310333640926653334541804202657049428679526175193204515056213,51426725787409643607710309963641595754642134236072655604066902,309521760167585556402055767,499301269460948690666629720,479160777402877334834305760142925125790301,31731660751601301826146,208891302066266049952589410768791843722727890466565617810361343405207653591247179382663782,4103816290599479792122311665905450514641627751,23204007592448571512971953095617128,64474454428924465145944010310200109674,309521760131561158234909291,85080896402656397139494066352808700525,51427240735845486375900202143710601314866295693688797918046834,2416750341606096287780224248436,51427657640486404530974753381931791340898728935780480407480951,51428123617904954418559437143305880769187820632900169207032455,6277676487720903760708818788727256090350683466297544452744,421299991999890700417128399163470308196341765840539103952852920973,2535592586705766442863904205454,3451223704437016584512847509186033822612689273438093833111716261440143,51428270740487205898248535851175529794509192774603915599456913,309521760077504773130824338,169105443153483118580158830918051076786637478165364453786874357977319082364307027169553044,20771653653718813620313394050181782,51427755732175102862513775924984318795130987315125355482622615,421299790715661675782920380439701267194855474213192913963029801625,3451282950234845111591137099750789281400365870465833400476558815046298,2416730997464690779610332048027,51426725787409643607726643517253681892152799027986869852744349,85078461948960988030855354577700203167,421298182992967727247896695565681873704199818079992184842587384483,28272141490852386284798825958772011077223015547256148015053204894494927524,28272963839988858660343649121657115283110218907279975630617838184530094757,231612341010570326179166250654345545096490599879102198257422794959898295577269,43204940484966876809023267388385045176,421298182992967727978692181064385068253834528465089535950285875899,3169280050826692269940902636221,6277784244967419653673699371312336859718390356012461632196,159656301661697172379206568203864254284709517373620282584122648994493937976288790683888328,421297581494687717864379716183710570392207888100034817484758362925,1393956765138023519500501265801823294073658,3451269786198582701378242521750211493324054474269302313979183979473723,3451251684643919731022140562738938089254001482855616557898458054175548,421299188653432286826816029573640251807195895240346888023707495235,421299992245033111888703065748292477043283664707685943059353086789,29856974723799011426673701659519814,20284846164660239679069400882588487,421299990798264525456603426583859194978393818026830328660562291677,2971186667128732985179490135006,3451250036728464878993791010064475613427753511599283314861193986747359,291385510302846657558752225,20771574443689743694238255846009828,289508496057156803080097873092353875737058614098918020388098708937151534083061,20771713123197289147194773915577334,127329866721650317791036539648954177441810317532181736121455988788489173316333406916455423]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 321997660904995388985746634023651988922108481950601947657829839080090502160325342462783051078057501062824820484767280890575167479417954791374897823595590948326356175151163232406399799661329433666990656517017339530868139592127480867901588241978203211511438374047517020675362838585819803126193900933341102223098083264939385725923952585264810242529377248329823160059400561054645364241779571402232696544322074515736096892936342331110778063304027241685731992060982006392040795268447401929319572610949825445771641502014566514431949950256696482370979758791031503096102451344719603584376248791370971057757395903670752436039678416537848376649458597563836259515044414638854590282087277794406034676384027037228506309894231419542634303188864423920882885761456188166044971330466063198265276907346890093078765083755423815726954994816226039561694281333609430017128483335158229998993258203504500997677747607051770425972960546457078514901166694283044451615501565867402828905416246687284814138757544476780403300628525248018196687290454819916046041161870902018371666686916144559144877154342677445510099254714150568632199846350965946565048556862711726260649498867423914900945565106727759562904732408443718569597194413512199523475498196215006227960231221318826932430717038008367068658863770815525615254067347566172979186354301206481448529333995008754645482893520654328588798503555340202026479089909740313534232612674466254937401519069783780857285165058820449011858098974860335834933932389997708339344031332036864410498280779033609464448588054549602940423624614291218589016871332432768595872819313045502317870123988553721921145271646927155721718022114464236722662051708776492969067194463618501173632657592472443110639088746826987719729521294389590963558623107660155681376122435440218101809758139661287079543184625210033354160391867865434314434530305895836556129308135287523553884239660291668769141829430490437677891667393481203460354820179490478091138919721900153546900689582976522142216573473245421714708204585414556736495726815767979610078656016042651550752103184946468022243657580463526954165465150012558883061876007345667816296779279367360290766654216271241277174048975036106715451805933128818149835285271758927155206148986829098587091551745668497581184079372791390483986853629433779405974089437524470943435570293907684048310476719403221773151418677436521631657637627218968463051712922739431479185652289248459261619075091444754901015878076557637913784477363046683965505892755588447956803827208791016956119372520979625590131617100610791332076783761620451027175493766479074370561637959064298785006649883005982504901244125668316708058181756953082708489741215003166907410221953269055892756332918571091757218731582970651466152175538755492025138071122370449907985386270441803292963716278588120579140065269599446024959482126161718289720081155869818728493532623321997512733095953229840452571112860037890084449443367823812172815893503752786445265656262600102597378124527588966934241527631426885408034050076006469719062407108313697443985677152944552)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51428221610815141141794367688819746986386634848930483082800204,3451282950235041280007872698311403110219288554405965609158710228069563,3109815400085126236027799710908,51428221532989448158438288591197870178160200767212191067417813,421299992073414559014245357087219317202708120603194060807510863063,55646507458955259194401140281654032094479853515147178749865176,3644650234838872560057064107226,28272842526810874711749397288709100425001183773219660227204922937950776540,421299188261089490795652068664196790151231988574305245485245312222,3451189146832566685156106684420411508044228870310238505540902976138463,231612120033354305846824893652675390502218854760323956310818167438791228173551,149212513697091652893943540991173612677787964938419778944946739552828315217738630192246001,71783180135056067456534819369097538803,272037975092747905303882998,14767178939696195331808270503357688,37635411622863194139900,2535609513881012503499825982717,90623985269195425192606503812155006253543451503874,4090256657201417734630576598275,38482044897723679620600658405236793365258251893792073518438627418580622209143851853526413857626794413184094973203,3451292825471924943261487843582130848397693520717264852215487471201561,51428270737476877543889839544620487198869448031855898832842010,28272640312401330066054096230530105442882162751878995834761827619735252254,421299188261089483122322452320491563694321040967238691936860548383,299840464858568597325196577,3451269788006535132712324243033414325799300375359303224187385021377834,231610242057307080999553047691928529876487235134774017155300580074311679651116,3451274715078367107672792493057708745420718775409862287364594642890029,51428123576005894728738446832783542142461060883894067098725679,83083889986636094340876362341111606578,6277847108172416778824659243071531201755157447236551355708,20771713103859051582579305629986117,3451289534462810363714435407815576333477168150581129550643362429578579,26861594019615181090135,421299991264158137483521621467559561366202708119885719092715236696,231612340848789256023921732442389339550659174099241054517483850471597277097305,51428000853633755767565514595420150567217016369966830341500250,3451251684643919731014467233122594384027544571908009491344909669412187,421291554373532165757656831282872537932727613570430948153924431197,1393966071031969182457858705866885908835686,2535592586705766480247299550567,38483072523984223437200337074870933121631529786597045397313007180950540404821440751468017058279544667894711233921,1043089251941008170257571930818709516883176041211301350149119418546625500790472794007952862673,231605383093062748445071982256452700956071847129537483136268947115081115774423,51427927416576663894964576964364066902885557685286427597647322,421291554373532165757656831282873998226538503427776567438935502303,11419370053893891542693569592822107126900370927,15446986685366250018287962834275320709525061617132089985654553850429968212238889703695878854361165713012506031023908535923964122310979069,45096715104503902135587960081696444636602534369184203289335344902911240360202399114527658892885832367459126095359]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 76489518199617721906767225527758777966323171041434425285218179117128494430201657195347855699706929162808807204992875070851487847512922708670578176151778659036499523208787552397626961771017696426317204347232741196734105385991944428175131417788287537938097073411109913890751118831408633975322141793704969327669453504032229109273167819088377720594204826390881246617117545066522893454510538345878055819997280847921877844084934365933155549940385179533128869148135789238794284458158043400553031260584735442708589780745926226702939734201143088135479941267673690368824831295513812244881065035565696531045971001196952317075163882740978493013496834309483749751518303262043673423944479055802268061200840006677556229686975874639768174050477108491221310036456417059765579955694865861508619054435945642639442953662468697668385200641138930897817907584722821557788128281983012967844086624331892243843639325327703161129741974587241335164503583409630950012131283542730565536488725524833388574092148952674536083003768830307297858179426638793732452433601881246262444807513365131710923324638748191860970888384196250813056598837606330306128470778509141868723143360897737689067027849559111895596673010636650950452420367833031801295960507711255251585540199135270519382290907692535540566619665052252286113059959972503382396257332682673193240536269773984651548436129352988470211882569922957536731393778522012337158665643391757375210213365890913556368941496433096016548214618375647625959667005152334680031467968865496829818441820637593186500475141726076388899267745159769097129862323928288772528399807215021490527097359820909126811091914494504284837160201040827144964735455257216334624028815653804800797873387006748689313497086766669166091243768657644576066269203098354250370794695668941316745793887389091297535588858787705092945682584421318138153900837297861301508486255538352365746051908357677032501646181475436612153556255158525064652890416872991185390825613594805233651539514507698500610538398884052652439399661022099228263006144718577840001929689751076029983680424813396162895566444367210987046111507764298416840067684479982980796076114250480097654955542064757677083222016899969908965794145649973792352076549092775542222801001210228586287416625953721121896799043007586780280495015369742867896546981280081706154833742966830256516927092927469297826424636639641877569210793187014326232967208809035990055818770082653086150668927268183831885477188837476322516573513582089704974743003189979277761026071630154098577429967776962372980699208716627488370363677213010070208146954860968190918104409582035336709247044793379614596336749523236620462792692612160724559073385844591970935042295767075454977482322618586957023812720347760741054006049299690172084867070201372738092754393991078447854522800287216112079294552462462092723394496479405455806811205622450913803686716921132202050748181765971597568844399989094423431683931715957924118581944189313271061652599112310611973738104667176692745961)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [304685909206868140266401571,421291554373532165757656831282872537893071219909612267336037740329,231610794790201124242658813844516002329186199704795572347129682725354058198830,421300192131413669857306064212821104011528023395259941941819649840,421293563511981101522419453619190196715792619307910587921374031744,421291554373532165757656831282872537893047040507506043236842909632,1043089252244616908052885157302023185748590198265029902250353489160794451772411773363856256967,315253330061398952417666727857211210649479188374728305053544439422448046767847408377446080967454910972048555983679487]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 64975727748861542522040453572417918108115673140226309949651670077193521804134465809180591835913015735271504298886716793274764106002130329097882201611511589246309713781400930138675283068973622670935384514219726803287784786842605548776111145970043232254927011550626867442449387863786822478508289793119144582455088267938958380902517378698796898417376400409343104404742154004964585788804651918587706079581029748915222435787583306608291316397510696413584234280460381896640447834574072416209985811726041634546172265054919632589710276326401684336289221368996957695786056983202084448055234245837571697646232267713656964308645119007378444970846565111767407760243158786933521624464308005434360310777548856840802026078872973547829331920496014755724783994024743911401321465267435944895278144589317629889262589255761744782409161298271781355721355917277293709618598517127015612418788581503517724038534606177382411995974790527868720195740028657937389269148396500411978644905120703867912049550818189219563078084328523349848572129007786197118057871409375180849344672490122808799833179638831624633970715792639687525165301154159168086836713997939682149185164463639676065860530228382035698627723715129651953200409934513842624984500214389406378931941457514986162734444194748073857935393931299123494469909865874773502988821711963499225921244879440741127806217729480891766560390089744153667952864155385089168403460223816100747212773919680218122777294621595445255771742801622767119566488382055313591848601057506433113860019243840503070198594427357678563932770726310501028359974848701411441677981318939928541741939399260646945352600415480505153905860461667690282055600960658633196834658335365543177129145014367106800433206084098075016895735756604848167829556004545844125439998779450689888165496434196635745352549397361302873663966322559224163882234765283384975496263246028498231966096531488672533179543308195404825750845498545718145525639427376787172054989572867326421862001786061271605623040506487922996519182846135484455125776441138795525428682337582886926975968638073912727704647314581840339250996838937087014907645630007772716237896279385133362935157200923434599897605142907095078657297798534263846610913777894802412189904663931395069742781877510878859031445611149511200702087992021735934287765572091880295099861356780782269475061787934961274906392851081309994002584297175321684822930634906722601991195729811937865650702167122734842973173720295356046261303647823892000237148528121689326224416933603972114497805474049400749331270808750808331199852609043526733986386841629480367502039752773825446679166199298291201747425192344306158299581818550462584190849213029568908915734636251389790957900657725278634982345802345156485199666072593532652225440)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51427191695987813202838968662460026598272343811942622784565396,3451269785194074784209584792005336248435206904287292227420667763404951,309522645683349901532934296,231612340848785964010397303467942427092746179855194644019229847626377711235228,17526121473371511968435389931466910,143573987278221692486536657732689768607,51428123516134749047847420160620520863250676479805178413756582,421299188261113437499979735508511557527216044871582307939961974951,421295371660634732424476547835559717718026263652695881577573298345,4129919104789592549397148610730,231605383093062748445071982254260671556534120177670626861596712346925732016299,421291956108028264362950234523598251530120204368939099338243485879,6277847108903167597490110702173373618113298957064517628088,141255341914535066619457425020824430148431046288113057546204909468056293396181927709782218,6277820162831658697943817145070800202199716795760734286130,83083646369913287366921568327295611191,28272977366041743746979208047594214214673728391755251555199288529495437626,51428123599955156684270620227657774574974611656240919697338685,421299187329227429819056368881822602765481140394859217524550971711,51427731245166772943150273959063670855700699955039319570166080,51428246232511077006641533422731223150647483464427648320450888,140912934652882389667612260199467594058,421295169984134742371925539885461928623472400905891404209684656462,3451215476914180935627788766284887014816663817787660513115444989571410,3070162632316232565382242414931,25962128096456822802569696576844116,231612340970117242946382629442049280265269889729554349638962581093996768964952,2535592585820304750312342204761,231610794790201124242560668276829015139048474585405665006296676459903210926429,11151712112845665367448994356736367393067905377,598938176717083698697919056341292748190051,51426725787409643607677640196176223138460980207517830772175214,51428221709593652750098459686358408223420079012245044282175855,28272141494143596560992802120766558384132033579207603110697996904200843632,421299992195915424503060382861855232578457158551858761449497080178,231612230245588303362953535595879634751958161920660195590933027833801461215638,28272963881132700679879574548428490881292099316161017771121837010783744407,6277847119133679058806431129599167447127280094656045429170,1372167394161502905825408445304825925382584,51427216215914640135347205512951554619337018870563619512037818,51428123453274832741600362958131238852723071203106136561463740,760351717444267086307316759611692347373936070720532928,92082721450748285351335398971157276378864212914634,3070196483124643542324197962195,6752763290088324676502106193352192153512450088426492013818219480159579171198049894235039489595728710245200344,127326405883168746118074767235191705330595455172478568975254857771950970977238716510941674,231611125480827950655455775346371069677532945455452756169772759837655295767021,231612120033332911074267605775944602362861194442019673387257592712046870180343,6277847114749174146813722374988112948978431035688247800317,127330170322934896905191244599645020635691555128189255387249037890204200273005044585902590,5493008819511355266183970877306634688766518369762075783679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12659693485554056036652690773579638425559027259928824072967827670227520841833756578072675977372884179511238519302931575896267684613771654576115866683908687924668396286777200762924054789397363898998425376131762032229025973124038791389735988444633671861548016983261600306115054071612133354168326282299215967851147553370043319614312115527669300017057440102926977760264047896474503450266185076745681603799203339202474085429351055540089048699438670880737797269438075901539426489887503549762170078188705598349691771613829210953352960745701308869636909876729908177204409288769825606780523551232183684779189635157275304458887529792920231922728440099931148743717187442082190026277202916461739820446093621040710518106113981295913128072001794862450420807172029391530683893157745064015607720562213536071492290925188614023988445474781986302912951363213278764103910693584937955718258778750826463754604486592237055800245044883585659947687568712188193101719854735023269272205633265368641984855841887445372643304368395431508636546408232546356421345422247318922439150750715813058704486261611391088715398502805947914069268771702046651659017299741246950254260299623308783839387709752414446208761995523454154540412322519747448156340463590615620304046813413559931683533791314280308172226169626870766407446289133915448274153719277719236994441228331801148789209604037330432665436759223856755453167851758040662523075074391963380738908663898256920725947699257397148106052626513576898046485656084801595645883072400919481912030567557580510148979650211576032899228402221947648158063785195179882658350560973301068780868457196790270888304600080230743367522969333994376664357411256621732076440846964403192387280804714885825201600120748432623057073875674630946616597260213414679571223653308203599519665255871673422926216504943773384260617204513007450271217625773270470210744967997032108020010249762664734162295891589479566685885189464734336899784262721731719321899526959141313025673800630116881359009623701074139313562325313624729736586888119196941395048065729581652089188153599322798518538091064005525237400100961932958722759633718210416493783300526214966103234639649306190622881374458442320629916029417448903343184043612675750091832839890607689011019467193200632402872812097242023628660873382947991355389209482742825604514376860590173119701767538783082982094979294972822195686607217432613821044302206708942003978130691089067462046296152948255341460524410578844602012684033329264885686758885513973405419257072820501064814502007018108664858953850421146631439720069318064805143802812759649070339250994332051913694584796118801067304178105301009303850994080217651266301569190135490689860341779306455834127172605492943786176972722971353245253639418211859204199178839308504001480217767789179101366452626538186904373117643153172071806732287597297648638414983587917281156470478042147968487515608831509946878950814501662976493295509255575623877652575364384886124150991740598278615735440973812026694196388988594370404597354039352956814817650745933398571462760360700582835647656560411233704495001)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [696973397761173752458366480077894745862743,766338757474345456682910824632517090860476952812106471,421294366932002286556318125755692164998734911512972624699721691887,421291152957795139286959096776769338056619188993719563413057614576,3451264850086228344178464705676465945362210845542498228742458027455217,3451264850890285844595652344769056596791217865530109321456772948341490,3451264850889697366307959843447446991532792146803599725633854445105907,3451261559077113701766380395738100830661200880070766961582731330237172,3451264850890285892489791795550123664199993036207568530982774816813813,421287737650459803357678344316071629920597933419465797875415298806,51426725787409643964560344763117142391443659376808179436270327,421287737650459803357946024044497070930313799721626862852816941816,421300393685227202712087034681489181320068893880863609960367305465,421300393685355912046075670800839451786764866339921749316423561978,421299991901804989990798341842849261627304341913373651708339467003,421300393685343939424662656044133527200615254549424727917031502588,51428221532989448158438288588601642520730272760686735143121662,51426725787409643964593020513244271353798071255072605647844097,421297179711058970116119063822370289257244061723276740554946163458,51427731161358423052046977017591567808418166475889523825750787,421291152859715424671542209841835128318999401242120259593307075333,421294366931990313934905110998986240412585299722475603300329632518,51428123552052613197683256989978035185239915855233199180264199,421294366931963371882927067635888230119444021151306432818478756616,299847992139194518105273097,421297179662070000103214660555664945045157663668304588905078764298,421297179662019112808410631243938925858464998675464526461653660427,51426725787409643964560344765145462636791739919359585020719884,421297179073540825115909309634333667432746272165868703543150424845,3451263201769137096728808457688080466334397400322702850716232831644430,3451292823463252468754771414050945637870922192944765998753369985823503,3451243450491655396130505222327799000529937853470688963813976394609424,307103758846479370974966545,421298987467318904172470572386506941067441964203367273397614457618,28272761658491815568138857391544731205260355981146510895120039734347215635,28272721146162583720900184567600033534276705930011969147883249399394906900,28272842538332620489080370887727806813307486062336514540459594335090815765,3451250032509933723809522256329120376555800813260391709244515794465558,3451203958382328730040341649555839145830097251384236066655072466940695,28272586392505585357708118410640554555851260046407787813222218551129977624,3451292821052600122260899121943572637262712142166785439765872868504345,28272990846016282771031586162350664209143485698232528114234863425430663962,28272586390863093809219897975252204772151075250458428759417828888720356123,28272761658491815568138857391812410933687825311107725277823656117333308188,421296777559709118253028376182626685452746978816352989196585972509,421299991901754106349793029126849082136168491803761310760923214622,3451289533860306613965070675527084279476780042357830874122556573397791,304685907207250112625554209,3451289531248640030059355320765790739435655116994546694302290626392866,28272990846012064387025905735897814422516223105566278766077401909674554147,1897366487313130566243628774458184004107755921036063012007583302443299983319806756,3451243455714988710618606834170941171525353967474191280056742156612390,51427731200269442644344936311846472794656485591209071849943847,231612340754419567250726660747374000135081632703132722951401296314454965662504,231612340970102433003509529101872589449236108529516317167722495811253905044265,231610242596561966921175866246315365311230118116211319528090417400787801912106,28272963881132700164955077006576664087200661362239495899659343532330496811,28272586382632357146525349784193954658288169426915907835808200722586972973,28272990799935927545488521859623882416693740192195866786432301773861335854,421295974360472057021857385595043885168272999002581224739941823280,308308849310788272138171185,3451292826476506510006382782670529425978385734352118483121705472406322,309522350535468912777802547,3451258266662173520801512940952612464575939394941893906903961994965812,3451281306135745485110374066761248566500213433720746330772399465607990,28272990846012064387025907197444085910923426965626675402868031738367357759,231612341010530832262524710280274001953542959590788512076650022790312831660865,28272842500478583386078504857305360165289980191954741708178936822399677255,295011108070923909943046984,3451264848680304675023771339869531249908756265595452678706315003867977,28272141490852386456495214393267264139214486162928262056672084726842831695,3451250036728342261391589619433667898851068434435492179871871536116570,379620269830417386161746780,10142323978210235342801102615524196,353934872452848664491367885220452628116327,51426725787409643607710309964209671583389723819660564920972136,34979134512859288056681,231612340970125468459564806122963174603807134999821975751216999105654630036332,7626829814755565147317009296175987,28272141490852386284798837651811118248087430656226592635973637985188885400,15543241068264172048565241504511777399773732461468733083504566759745329448770539008935,154209109150353389834901573368532874153,15543241089074207340274563052269341076269963155930158878558294405110188827836561667005,149212149743145535136853165213209083890549241511893218118005067508447034831171255496389573,315250623641195821719528607726853215356561339178375160794028381081201601145813599645428122211387114228377610401395666,127330230927591686941157002027045285749341291124275153377288697501548844211040209337234404,28796481099598902308178447600153672592854937198778674957268237199770318363503898192994696349699712676093636009055781950377697387770618273105507419722684155400958969,26947248835079611728685298726982236050417008903139466588179798277071778815]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16436007682153874868028278317885544348372110521637212904084284447532361411032143856107683837833947962929395882234253463827773149708899211021124286654711810060748126100590382993668714872162908173014597207673014805954854462316994750998230329604739843634440210742989668166212254598569868324068108256838106789854733000169911942042316316983246164230973191397390922770521579234008577713666799297095712548688385469701530297094578228138315562578623609974172252532163807563005355026302601317375247187518810721920330374549046904855171550229509122339612985424271901365601733617083663050393181453984229574916012736250530708233536905921667545429723399254085316041297819196718739566053512042441961740161691440692012377484821703145253443065471902005798936667481324590609999153870977755875599662068728711719599292578487461574427753132316304517328373236222258893336663496019247836424754918424356841073587675871495989841212975591479089178185324024327050851849288206301121456892374520761873975306189672984205304617354428129992090909753775029745823278193428285242268682954150347925898256795688320176739637815025823321684064842854560566661109739589604159615042091413117251738445921128468990496059672837527659024780954273515142697435721652618443487703626901454749450691401045237012865868779380356873172764855358970993514679053090956459893187715124089427989046280333824935151001606178669362135293413560321204178505474754525921035267051800893215085995954988505522158262710260120900831986933923440961648357112943743842819964145028914667094766936972860087395783925157686293990407802656594628297623284162585978631940846456591960246348454484708988280381431273839168618069120881083220926120108987838840532673550782722331124666031787862508884250323707785376636817995269569792834092424746868812572040908258269335060358479436898507878487175321874712222486681739519101565584446212986074613861563039645549093722439649268607228853232432300297572906262785762218965226546450957659838196432254899459640585076940270936942240683000183667184145484170197911934739942889760717124503256290930077029893726238754616658831734307476511944372382221407616107156332784282336457332136738990550800983027624191835237364715961456595687965945779950713291060338325050187433559758156677665299171349485808599492827264933776062181255946036226256324263094990885217410738618637249475186564095023265185824977189352755164592323158893269331505737738470642472227829569363171567026921950386640280707833975249605183147957422836493951433347196943709497872132374036196880120292361044853934624932282189738439711085433822662358268990957903859447105771377290506285261618987726555513994397566201926525328364749102972008985791500314165431273006468664772495345620554119588875140588087718001669203530817031846962120448334298271091686018613371804536038736717414646912135336442301782337351428578842863093837184475746264213127151090118915753724599044927156963796186098509001245872362799546165972053280551093778663054144425674925909498493974945758826890873722153166612304455521047438380041872478074461800991663927731772293772326297775575877644212898874562257548137785984672993352547224273183174870641811617727936693048314984)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28272141490852386284798829247998270395267316375410451226350808806707868933,1897367389840144147989347313286909637599386045165250950109896595733332138029659466,1897366487975590375748050801914761134108794260186051964619953807356822269662377320,10514104280681070148640494129458700534636318450956871934890657414524249956807776632546100536456580,231605383093062748445072054098393631547941598676032006026823249795772182345192,28272586392503777307206045160432621045565019471519476615023015990439884269,231612119925499708834546597094642106532538953835923871442293349019904367310323,3451250032509933723809521988649381314370078550158352276517971509032438,6277862067006604249592287881181754636758711540887162107383,200733549237235756978854610069810558457,1897361963521874884687043794264368455643716234872230656984531422637287746726016509,28272990799931307353408995376433772252811876553599494051778131861336667647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 16932104151237390239819974174420094899949531672384797546183168061970001306242866105604315515029288463055567068994570131316070681525865750283325468136825143347008590965867561077189534914206069080622525185296975806215681843191553216386790804964634932888539756689226659035645412345822795591053458442832279189695763839172555054413702139780807127602762206123118993762184886572441403158009956477190528263653946482040394490500159519690995434877305321741770078280451918405160577756601148674314071595673782525674262710937264066400387788627388401224463405464714758979324792269308071364363938642278974499748780081961588164360351375404484918067719012676432903495187321443402332064702214440316932755185827054492538552611915029926980443916133491454881503050317741111088492210761379447425932843121221552085357248507183984833117272213554909417780219875573428068049110413036984716882153391248865685330866188116717404464938277786498157900265222805811742323861983025273613294034366556271972967627625405854181155813365495725846399888591809137389321892428974856286160259654673163900173033254155992271590030336888947043280998400961386792413534189929495227750145216412856652194405911191409927269812766830566263204371137621127876260127267618631003498906440546519715674931082712903505043053576239195576766282988586528168058938828013902542866653487322722864136437531394887024352446781243055475156670903937921174709961598080979419931997394423568583172518771010348737322881930258172071309604308196226126314639879054440094560143517102279176464217727792983020725469649247092079899641788808412228379166270664757843509394646179146931007244847865787433372761805360191493920265130756077775738376256788372873880503254730758873021918193558624011667944185464263307974143307046248280390038363174150023234420348712504302700907052335636974995397184967791785386692335769180450555384788888394663217949470078723825915516061433216079168839079715537873393697895064236192199568668819580024855734482473031391847150879073184612440323207331796726965524247192383644467010640704778236668716288149358056122972363284010715499654429848622218250399984323590747662971252314467452775678951198274033166380343889353066413412082318607857197715174970151943506411067708725720870578065400956666303024791866477824831966823378888647851163939495662005292468074567493839686455787421444714186042449410110358116519087273874787086312505345836573587076038055032352999526156885310283205746925199568212910982632564839096049962069273235445223879164759292464861640865058968117469451764442657225568257470141269491071155837469467107581918026177990051705165946233087519352918787494856495136843152445418913766140894276713422657350528992984400035545955670496289068719605948784254802399407697100597102078866081671390209564994966047035336)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451292826877995731986277412967846807396641663424738340150632860530214,231612340188181694584577866276041063415465416186422943570423419556979842922023,28272141490852386456480248616679401632985142273238622267111755009246017080,5274040586543808204226472801383997,51426725787409643830755873571932938069519547798735375026796101,18821502204735269613950369956882575415618353374685821454332652465195039315501452473929,1897368297557823684466516027545380949269920025819380520247837692915519549512529522,15543233682899980380991652345889303831542871480848810494729188520498661314443715557027,51426725787409643607677621586659218895108016692992987693495979,2476177507677936498795610748597,6277856080695897742213934918868872790234896945789080090294,766317930629993134851420207675412860293761792450934455,43204940484966877989668929101764441784,3451223704437016584512847509186029834279664811373621668124223379257017,23041411575373391781799358620022460,256941970136786160982332921813985067516947241148309424426824105130203183363777,307095495822172210739525315,232141947342031821443413700,32174472685761458058949,766317930629993138175545239058128959744093082100872902,270827720693235399315666631,766317930629993134851420445454205619226023784017213128,231612120033341133574661715632102539553044018884088592226351229819593293739721,28272990841079769099067969497432028149878638043344717154124753664077641418,231612340943076656511358829798732530075388054649319438194523084319180265633483,18256288239655006581357136241997516,1897367392932126511351520061754065409034508470789460555135576533071806121653057229,15543115092806995557644578120956043115873008875451170337772918971924461592097393129166,51426725787409643607677624909729683733627815177735472960944052,6277676487720903793378584468871360394603517733350639843322,28272438066721373435649146321235017816388512918099778315547132547499472892,85080895838114635599721624046285010943]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 33065144831047262291753660642832663157325178619620919762927127436495649136818297288855769440088089966943463359466120393283330672119255660110063722614181794879326043814786300559150560821568267473710746960506042850895673242922635386891357507792590292531337956253340781461443778553980955900189164430038541053046004810385237307712406490385840788365763171043856062616751469770905613091006713133235071728135404643921388856022317107866332559651325706408939988213317638839357123507541197183672807500552456790835571496011325025792345044791013797838063406326372721661054766636531796651011506510390756685901165801431116454804815926007000144226028505435707776958432963285340462704402363583370202467262042311716575081619629217307768638262777354499219297428678188229419628919173857784817663490297590090507314998892844414468748512105077826879068789307066599003608635850116874965520532434029517755001836920520494967957915065827087273871909023363405830035230614093076139211315343710052756751546081153388834907583298515481835154830211576163189132257203438229288460182004871555716567149780070572783507856961449502470761273898674453064631602914520673361176124327997524838103938134524571976053399425501573572641651259966599821741960391881067182998652655678715722857180153892558495241552700769083919811104845861755994763336535792817798132159397063046651902094388195177593654444144216676046611187424041812118328951896606814069461647164127421606704148419559324019570899808564980312614412592623113387094236986512197730854225732950869631221230044024246437454720156482329846590834191209910021003620678904921846074803201386860212217119883921374986203635466906590942883354900213438693633443334518059133337697297888520462244866499416716761674441034431529220936811749283667718673707724139377515380432146484632054609151171804644138555348171048628816638323333957985155681226498635843202403167939294952619275225564942059347853392094215080811216740255483020598328790729991215051879482875348053864021010010066222623892631919700894333898200775020150108417146824249584614846425617197147164143726924191010478902842363628979204706689129402441228745348409529700522742332939653795400625197361044571237417382611710465282439370515620259009040789069655625588436528021900680985992075805902062286815111501532469646908510209408582113495693793740070295329442639704331008281307118126019193285266100031715269533957581230991212122956757992826877620772098510429221813247156594350982917779794302231682007551043500310683093739704461930710485876875786096103713470112255003066787369603542696841134894871025886795879662668572650500497591814487477410905984002199106542002145126857655358926325815644945368867938826924094322983005317616619222035339693994317697250780806507081469288077217931935387328193175029466394332275909550194175632974555696202009098848088054438060699857096045905771270087892037434294798301747164630276556885586822541680904280395760795678384621408950349907962221762576078349717173712939323032157640686204832999931529512821882165016427776368926646362386)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3451291181372629223202738625446539128547977354846294976738549685991427,6277676487720903793378584468871418423928356994284612663629,231605383146984289694828212658130842912750453447667562553154098289251422484921,231611567192590854041433673583018532909429782819171048874206730411498288364031]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 332242787310171094005742843455378693094078650227771685646876647915963170686869340345588552802287717469070271913055922949835960708487784648698285278467651938721583378503557174153532151908310031168417882071139379282354754749625496562524295568723875726066620146679447591498854522599837156566761539195886156447597953775629913299397746753976222970037629895603528139671040880945333693180781243512598048105371198456666811851859868639725667538602470924923046149679181267577918115714693756433201523007131957585424693426272788125220039639956495481192094503131567433467482790996618318793773690211936802778454088650999150098567385758047311614443957188609816834025972465526867997814522815483208816814010529756798568022675750240424137376578189943893045932748180608721960669795617672618986542246595178273248215861309040509179244783547852066126800105619172136865108378970229549155944345239689162695569795208350618887493230213499079711885050471976688952274408823110365445944507702384331579540573060863893565158353327152290193315657388985730410895320639248041142354796045722978731814524639101538405214398718829816296925853893122777387591996176725553059573706040990905331369748872495150654949505618223324251319471459988153719096965653231489111998063131481791632070102683112051424649272836136890752825530341981416341167553280703819877677512556566806210903451371984825273924091422160293557623903124113756235444585002472507118831913450935294928314307507831771675510201336745204765953654009078457786477654538090105721709537125660828751266639535853419687861812111292991822890885747255513978453387447294891720817321519650664766818250321258304805229450060960747562049132084441051006953217173710045204660776709860169913358243403529708775548735913831272757552242656089805897928978609777256859561752346106764252496096157789544977938547647908689550396196993289883162213870770817240725806211974689584017079046222639610989462889314270682363613585191354993004841000400854026897405613123837134634308051185248705944481907737964711217944459463898395843162863302806061943837574601380558011980857748611491525411237044713522192541202432170510600838174863174932969373400338418738360539706412239122944254183663465480469133153724093620423738564438422521955324402574344579006643867341592960288423606718861871623388451796144426571028788663740197254460450972325351409818585919155096586725764175110047469916921592660689373567356391693169312597367857385950674601854034454664819178254205743248691543132735475340255795027099321667197188512698275369587108803930504849883104515820772764970395853146579939488795448610831779501154353098332773452580275276095938860566523537407309563077261049388638754335011064195764365165345829987596214640991484684664493756421863774151722055240055591944828178617411837704)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93544669266356583844167505819752546391789602257888]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 481 s21 14848 (Replay.Compact.unpack 481 14848 45199167571525264510883166860028340176392372299638237046960297648198914501534454281882841087269975727663010047516618254950769790603864578037298922402225817760667666228176879622020489549367057607727067474460801268538834098314371705140500295879327957403485214417514386312155536317492637765846326150315564825826024157156361176769497599271880482979046786849830758516811019177253586201324533473811187878094982215913866936922747323822229076361536290131323785774656785239460013628443977765095180173777867424206702087780470801434933066571527240935963788137244115456245398420004874181441320394808213166496064511033016155846823922213213314531378123231471162533585935490878467638249535922639646753885538693193957228248963691160584715329419390778716470546168014182251918332507387459542762112926575413815446947118013946756795065715178530040571969918853090977508815493806677474156761012104685402208634357716532303379321149313335883441185687282730358756580216345349775740131337577948634005099289730128834419480888686790184463014393223925761953709205612976049625085279434766500956453672098006184936620266526514117892743817706205991527818426725292069259101601865232163050699240222205493906760858094677122687177830207713134571789374663824019353712316302350980150526930363863256344271736722400128692098204888623713944406372107516205112257159888768464068288280281380947373565484442451687789417946129812464876004842796761694579997197276584660712062451458609502708776451782009703799539144425545431382964872408588360515969936946384156303964720587549419066742010442882716765235499792010494590567163229669859866655795544891513457599400110777056111425043581807276603268949660752263765491285597997103219226756092947209923863431867542459952213702933924335714966430438370279088463499050250580688013293427416491707898903918439437385443326179573981386739174425549698517209609505802842787151925869889919084846386771761002238962425719656490434778337948911963536725564494784622613614934379738649948694348662162904723072691160045568177084716547145531973032418523167674583352422784300349503497944866134091621157712906101636805671481045218109809435157525562657897998403741058367501468497923065454211995231420367162425778508238290468709664495722323066920270598798949048223919738474979087501240213518736164534104725231859382055921808020688053189605768396655504714704872670491319658881239805127125873420209109224767070010061240809741186788095697724159538508547219180209599892450070013158298229782380053960786225013817957671114649680059118636134178463411576614917477175494806882178812894008817339732275951165065167486410513170555921943452)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282465699966116012728951681281879353699396738422407168 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15328
  rw [show get s22 15328 = 115792089237316195429857282465699966116012728951681281879353699396738422407168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have bit10 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857282465699966116012728951681281879353699396738422407168 : Nat).testBit i → i=29 ∨ i=31 ∨ i=40 ∨ i=59 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282465699966116012728951681281879353699396738422407168 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282465699966116012728951681281879353699396738422407168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282465699966116012728951681281879353699396738422407168 : Nat).testBit i.val → i.val=29 ∨ i.val=31 ∨ i.val=40 ∨ i.val=59 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
