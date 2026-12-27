import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 7379454317793767399558) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (leaf 42334217805837))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 12645793161219)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 98416425328771) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118208171548823)))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551489900678) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 101715631349911)) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 17044376608787) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 120407194820755) (leaf 6862900449933387776138)) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86441664369572614550798358) (leaf 122606352326811))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 1351717)))) (.fork (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 1368103) (leaf 30239321546787)))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540137507))) (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204361715875) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (.fork (leaf 103915728511141) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030833297)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610002467) (leaf 63225610002451))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 1482805))) (.fork (.fork (leaf 103916265447603) (leaf 101716973740197)) (.fork (leaf 103916265447589) (leaf 103916265447573)))) (.fork (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 1515577)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953443865)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 1548349)) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 140200551768223))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 1728595))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 1744981) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785989) (leaf 121510599237829)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287348761) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 1794139))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 138003542139083) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 51133398294557))))) (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 123709890961617))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))))) (.fork (.fork (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (.fork (leaf 128108474179749) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 57731273498665) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 8855486620552901755048) (leaf 61030211084363))) (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900334283)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (leaf 140203907735787))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (.fork (leaf 132507057856721) (leaf 132507057660081)) (.fork (leaf 132506789224625) (leaf 9445818464107210014928)))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 136905775456441)))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 70926889607261)) (.fork (leaf 68727732019293) (leaf 70926889558109))))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 139105067049149) (leaf 9445872513900345131228)))) (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926084087873) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3482023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3457297)) (.fork (leaf 3277077) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3326231) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3391773) (leaf 3359007))))) (.fork (.fork (.fork (leaf 3359011) (.fork (leaf 3211559) (leaf 3424553))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3391789) (leaf 3359023)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3490121) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3244369))))) (.fork (.fork (.fork (leaf 3293521) (.fork (leaf 3391829) (leaf 3539287))) (.fork (.fork (leaf 3359067) (leaf 3244381)) (.fork (leaf 3211615) (leaf 3277151)))) (.fork (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309933) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3219847))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 9664782352)) (.fork (leaf 10201653272) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 14228185172))) (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 11678081070) (leaf 12214951990))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 14228217940))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 9664323600) (leaf 125353990062096))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 116558836432926))) (.fork (.fork (leaf 125354929586206) (leaf 139648580960286)) (.fork (leaf 102266124582956) (leaf 139649520484396))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 102266258800686) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 139649654702126) (leaf 102266795671606)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))))) (.fork (.fork (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 17046683727) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.upC 61 0 [63, 57, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [60, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 4 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 42 5 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,151736094461967,81369497767952,310099059052561,327692318838802,362876690927635,433247582588948,433251877556245,50583172648984,59379265671193,59379802542106,340888606314523,393665164447772,393665701318685,94567933251615,376077273894944,376077810765857,19596021794,27651706915,23354118180,27649085477,57720213543,62015180840,62015639593,57718050858,62013018155,178140481753133,230917039886382,160547220000815,459649822396464,477242008440881,512426380529714,477244156055603,512428528144436,459649820430389,512430675628086,512426378563639,28725579832,398961164933269543421546554,58794086459,63089053756,55033827389,63089512510,63086891071,34536232497912903700545,178141553659970,204529834561603,169343313154116,239718501879877,459650896138310,486040249208903,521224621297736,486039175204937,521223547293770,521227842523211,486039173369932,21745864782,25503961168,29798928466,21206896724,208931102888021,195736424386646,208930563919959,490440443531352,490439906529369,472846644777050,490439904563291,543216462696540,208932176760925,204533591281758,208931637792863,490441517404256,552014168559713,486042931925090,490440980271203,490440978436196,481642737930341,552013629591654,34536448719079703908455,244119770468456,230925091967081,244119231500394,525629111111787,512434432610412,525628574109805,543222907768942,543220758188144,244120844341361,270509660278898,244120305373299,525630184984692,521231601340533,521231599505526,525629647851639,552019000922232,525629646016633,31947657338,33021399163,31410196604,31409672317,31408623742,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26576785542,22281818247,66311590024,67385331849,65773605003,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,56645750933,302267762492004626020765846,274909317206167,274909316681880,257312835670169,556419732115610,547622564827291,547622564303004,547622563254429,556418657849502,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279307900653732,279307900129445,279307899080870,261711418069159,261707123101864,560817778692265,547623101763754,547623101239467,560817241297068,560817240772781,279309511921838,274910928015535,274910927491248,279308974526641,279308974002354,560818852565171,556420268658868,556420268134581,560818315169974,560818314645687,25962752060549764190503218990452921,295012731564574974149791931,196734912055399041382967610202922291389,27451673835331179581632,309522645737434884140306625,295005647204103767823323332,25962752021863695240977312612389061,311907879299243541086212295,23909610725211147210952,2416152778,4026765516,6174249165,10469216462,36780085456,38390698194,40538181844,44833149142,3490025688,4026896602,7248122076,11543089374,37853958368,38390829282,41612054756,45907022054,120959970414823,120959969890536,398071264547049,398071264022762,391704363136410020340699371,391706724319651455163306220,33650680691584670011629,31289353326164871090414,33650536567599693697263,394124871286943072905269488,33945864629959086248177,200133935993074,186939257491699,472847183614196,481643276636405,468448598135030,481643813507319,472846644646136,481642737668345,226526510551290,235322603573499,222127925072124,508035851194621,516831944216830,503637265715455,508035312226560,516831405248769,2476177510334501902959958921475,257527913381994995692802309,3179184782133857213496648732936,110876397834,20203726429766389912307142815322384,29856974723800339790458176694391057,461828554846805744978694419,473913975381508598435877140,2476177510334555939557612818709,494455678061052546466844951,2535607095586705494856107430168,23041778044314926414897535674814746,2367220645020199975997378335003,2060145022143449308805405741340,2476152119350389026202514690333,116243075358,301056917940763964056211744,291385511383846930658562338,36750364204313750999332,20771653705709708026163038458679589,461828554846805749273661735,278084965896596592349352233,31288614639056880046379,291386101679666085457367341,126291426936989628764777006963582243120,110874038577,309521760167592166357209394,102284431667,3773395991840173693419877044532,696981374102783336584288512231770890441013,113021522230,478750269027835068952154424,484784271504135513069195578,309522350427382525748711739,37783490022612003590462,27747218134252147839296,2535609513438380717716632736065,37783417958417406103875,170161387127468202615645079795671437641,20771653705709708188292620749050189,67797605706495997883648211980384342353,3070244840157428127491185906002,2416744297419774144189433155925,309522645683402684265075030,20771653687573164220604610439745880,309521760167618551144026460,105505788253,309521760077484981921517919,170161387157184808187556202357419348325,111948763494,301056475002715806500065640,309522645665370692764242283,309522645665357482517565804,2535609513290716715134036709744,170161387176991852063163601292348789108,37783526058004213338486,111950074239,4129922732009881355041239863680,3783299521305122734857978089857,3525801946881099906468214346114,20771653668229170118764887961440643,2228539926482603772240298643844,1881880445346907620353327534469,309522645665377284733538695,297430878405763610013012360,2535592586705838537843216519561,2535609513881156618677163889037,1393964742453139244577114759052521990459794,696981374102783336584288512231770889916820,302266581756288516842918295,37192960000856571285914,37488324078818037895583,309522645611314291016176032,25962752060549764298607202233389474,30830530399284500837764638853992867,25151356598886822673028006196384164,86177976741,3080073407070967122474071757222,301058836456188620449812904,3773395991840173693417729036713,70456386216624323759461067773664432557,111946928558,2535602259293131199580342620591,115170382256,461828554846790351815905714,30830530399284500837729454481379763,30830520495764186554687255288385972,479948568225676996370370998,479958604479581744309408185,70457359891139638563532955323616924092,110873776573,115168022974,24015403004544226530929624579445184,25151445798269497118827035401425346,114097164739,2535602259293131190784249074116,227305210955793596409876933,25151356598886822673028008880935367,3763492480676610742045980365256,3783299521305122734856098255306,3783299521305122776637540635085,3783299521305122741453168021966,3367345621852282965716307153359,25962752021863695313052498836361680,102821302737,3793203032468739777818262507986,3763492480381408725488492253652,22717170333585490824875045145940437,111947452886,3179160593728676871368181158360,309521760167611944681116122,113021063643,86177518044,5575850602598093892719091464805437723013583329,3763492480381408776077034000866,374776154674522877107835364,3070166259093691429063660081637,127895220370994013727906730510039206600894300590568,114094019049,113020539370,110873252331,25962752060549764298607203038302700,3793203032468739777818263032301,461828554846790343225610734,2416716485041508486718147039727,309522350535497504375312880,696967412583903376551116235834102146798066,29856974723800044570495402229895667,22717170368644487167647482841928180,295005647150053978173772277,3080149569840360739476367479286,309522350535497500080345591,163514598081719703039442609691827180026,305893801864919384413311484,34831632655246777520638,111949287935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5943067957919143134096408336773640560233757032967342924997197579352715073816492971580956160197155363013057498804575189565207995094313315874650718802895303561818492509331021469486157366478632995455712463792487877279828738812551425295942089486663312373990899864718826418210318114560558725944631276885756608960966957494363365457232387758406110019360238622568290265111911222850334156676169876019394994881760071339137419064404345123678253274934138490215542046042485623922294846559441287591656491305802807333182249271621768805066025167144914147543651217068080904886299371594717583403978661222323886740758183164849693284938750443787432205107241937603467994995004826004432605478624823777415891285843904478239661003561974231178451585424596581065627916221563881447724795034124776388396191470971174043003544973647404750550197037797340745925645575978972735097328493224179359119430505309078632345671516510812356515041987603115974124817350361973059240467954618819973159907297746837501059111790909288445935746171277734129132211733095077764818585239782052555149598742175862106276232389270203530610979953347948972712884334859873891805419019476327274254393698133874410015036962992931872459610061217204875683454819270083686155865613654635340521962391945173260148315637750031817111254178551395968837751482318891377803384477300869803197396863285969525100561104055399136098168702108620605284954336885334189763278959731519394869920713296166966582516858997450550997728151912599131077115099173035158111617198408538047762729533492480888001456744980276224638098484786723880799367261622170647176417228453390280440780778047165788008161161769696398356443421095379445384371898222584044631343335230906092940751543666711654490938375703917153227704234288148865582552441188613498616500425481607779185910393071165343406572749856789327032159774405067505112215095940538634406789648264884057331241374581485567865307982556519518627857063036323943352006601821374440184939019286598613694805916520854915628281998544969362183794651521807475493945091138631843712961498777467462875647781138398597471096216537147123251921694735873428112421389970627917544380683357226782016443729468210361627084684948866096169758694466536382187811899697740971933151322602830093871227732930060354274842105443326963596538307224863306858073474909922022142304352951120413420077751128854706506182723288655967383891073797491446328184789019524398653734806408028489443003726912591366039673401182552689596202429926815188415636479494475920653708496716455904409415119910073908770730089519476052646657875287380524591608569267747638091865244089884977931177571148710678716190485266600461462560047030365531264330035468854238373417106186839261226590347153481614568338943685933067030393417420368168416577428760598651589649452546603339378746898886499445376654186275882671011536467280294821366836530111143829174458396534242928763200238195971104205326571254358741113522888150560532165155728008900532204687791824249945743215896422976554511443348671248741086253041621374204180882009019585952081549671601343012390511945581816397140003089620484859357684811405589380780354175077072228361785425246224561556338750263753359241469888457760497274159083345115618061356242266125120639580265403345022262342422473681671651976650919025799371538803724108295261162691581099806868614733964030235102347166837710798568416493779349190577784312692778699261175844891544869667703672280882587219488837237955121920214478172459159629120337887041509665332273576698188032044390408395932214281846136854986588940797082532332248014219776354356998027187088060544854338043720533132221939736303904469991103522022888601769394752408802798806568711830782209119451927073888566903530774329250654480351762406143230550845003970920020603925527131864961023711176411004436722914779999650666571848911443792241681104964974892447662624651637721532911437849269537993104200534357098814578593186922021855311501845608788843825768172259284965410280816739749233903260502490632800879398126609329351657304015880401735481171106024760687035207864840845680612702591756064134877793453952829802804881776103557869201231650988431819332506163377172026172476129327124968476799432211261217642151540411464157852876371811737146145889536728036819001258393180581075509396052322640369469002755174923503960205511686987760110845812644795744250711140420986863618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [276877368242553078756577795,696981374102783355927101626065837685215749,374784271350003903954096647,3783299521305122770042350178825,696973397761173752458366480077895551160844,3783299521304906568672933286416,26043881735241000870702729293337111,3179184781838709303918712459800,277154422952952319776017004191995269659,302267467254038449236808221,307094608108371947339878942,127895220419994674564521869248765150071068923040287,26861378024972473799201,20284846164662158320711406885868068,23909718829193849737766,220050178208687569570337319,212794558696984766614901288,32321614270791040504362,304676756469138290944414251,696970071039894946381681397786508253991469,307094019379952799304159794,3763492480676610709047746138675,37486702611429177889333,459410703171527897864081975,25962752021863695313052498836492858,22717170333583424789525594193957435,85080896402675740690495679971961868861,270826834600862953365213760,85080896402675740690495677771059335745,5709671416650001142840272022768066078206071362,25962752094399687247816819125555780,374785156793719442012574278,3783299521305122770040470344263,2466254643221887598878313484872,468280382616925646485327670351186534470218,2515784337298990773606111056461,2515783127635229241674271887951,2377133843235266650885569974864,301058983453621070770016849,278084522940507657128972882,2377115705658155273134339330643,2218658173032152669816417489492,2387030109256474011974443536981,2466258271770738349567987487318,170161387157173928150219493876086674007,2218641246004390527169610977880,170161387008599358343713916928835523162,1393962083348219515827364133398170193171035,11419359170176116493505317820497416161951814236,170161387157173929478132861205995131486,2466254643222374060205836931680,3763492480381408751883483222626,3644650234838908650420291539556,32174472690159777059429,30108185147923100734054,32174472685761461817959,27451601799733551108712,34535655966782998516329,34535655962384952005228,31584104822205959606893,29517817271173190390382,31584104809011551474287,29517817271175069602417,30108185147923906335346,26861305980577678692979,309522645737445879256584820,33945288085635041661557,340930363831959589640278647,442485446296811935570006648,360275538129070279925764729,442483380261475680100225658,336094069753274360757031547,355439244482743809409618556,423138205676134613663027837,20203726411630140948365143583822463,406213243949297436000260736,3763491271455481050856539722369,680645825512462633388560897749691210175106,493256788495342665231176323,493257378863210619048628868,4278463442890525758129441542789,4090272371908672979719595070087,4090301392622498481251604566665,4248735956100614165207198208651,4129898548622791936488379912845,475112864947218479671546511,475123491568991181428036241,106579530386,484794898125908214825685652,108727407253,108727866006,489619974782594029768020632,489630601404366731524510362,109799379611,282920816586834130061038238,282920816586834126302941855,282920816586834134356005536,282920816586834128450425505,282920816586834136503489187,34536232493510022730406,30255578934535570723495,34682797512225863111336,4863988760683451051,4863953572553265838,27451890034504525222577,27451601773342047933108,27451890003718199644855,309522645737428285192540857,32470161148247404024507,20284796639806441709963896967467711,2505885652097600298778958631616,295012731564541987458781889,307094610216060972338844356,278084522940507665987343048,2099771190740063979258993513163,302264663006639271734514382,2436534410725430145565474788047,3819512132756706001,2525695107773648276458404778706,2416739461273719756116578144979,37487134910811498943188,34240472021809630515926,1225164080639384158060621961327484711277272,252573927969500865359264574892102456025,183777976401605026627982043,295011698492852656843920093,302267467019816075650634463,37044413121220783444704,2416735833905766943472515977955,156867889997223168094324776972974887653,155536227795333265574222034063136199398,308313128739176798293398248,388084079814264776556417769,295012731564508993519981290,696981374102476294813105850433238800831213,2466254644403037738517286163186,388078766485388219376079606,270826835087190140470203128,696981374102783355927101626065837685740281,3486308759976618446889656783610,10385851615277841612275916682859259,2535592586705838537851002163964,3763492480676610673863373525757,28883389355890008650011861386040063,25151356591633120091309052928168705,2218658173032206713011945935618,24339961177118137820708011818652420,2416730997464582686614689026821,2218658173474874527585446728454,37783490024808610927368,309522350535433726526886665,2505873561363520463021172134666,11419359166853939276727489570535899941039837966,308313129279648350223536912,309522645611320897482625810,2307797108824817486477393728276,4107742508908417813,2535609509748491449034037269271,37045314008291889779481,309522645683396087192195866,2535592584787124932802786136859,32911838036754411623196,2337507670653596706381431477022,276877220776704463463420706,1328615238961551985240533201467905381569315,36455018197933184127782,256315592694814884812985127,1285060426603059688528044073344819240178473,224885882604043194320360234,2535592586705838553236111790891,25962752096817538851017280992875309,20771415994624026314210533200499502,35126023839124121129777,297428959638095568348844852,25962752021863400093072131648688949,2535592586705766480249178592060,11240887867063642683024572968627634448782267198,23041728512206245164304390127391552,309522645467170511610942273,309522645467163914541175618,25962752060549764262578405214032708,309522645683378491520422725,3783299521305176813237878625094,25962752021863400093072132722430791,286549217611358090137768777,291386101679666080086037323,25680714168521618854733,309522645683378489909809999,1285060426603059688532028966447478678033232,3763492480381156550297638572881,67797605706495997293460516603259196243,309518217906306064357266261,1393965405119936693077053824904035022213976,123626479682905264308842688850356736858,19311171596153290128352630305919837,309522645467199112336872286,309518217960349229013046112,297427631472515661773640545,301058541308287839143498595,28883300220580402643788181124977508,2466275195846841296438855275366,1393962083753946968700662272773349044982633,34093618750726335107947,3892234614885201898028365321069,170161387157184804055089144904447497072,25962752060549764298589608973472625,2080011867345974132072969990744461946950515,696981372966780223431342817348940668375927,25962742176372263129399068762051449,2505877187107655354400796119931,1393956101173092447338212647738464888755071,2466267943767591076960090788737,74445774203715787254945616538280203138,5709671416650001251754816520731342320740635524,170161386850109183097034083749974578053,696982703330798934589699265315005591982982,374785156793719442013098888,2535592586410672580881959850889,3070240004454149668973682398090,3763492480676610709049088316299,3763492480381408725489834431372,309520579431856254428025742,1393966071681293525720833334998239012524947,309521760167585557207356308,35273525729731649311637,1361292982525125447550667509570521130439578,33059303711606328693660,25962752096817538851015077942563742,3466348180898894686956422927264,577178715886279451109385750502753301631906,3763491271455481086042254513061,3882296034098782459322528666534,24339485793635942417332290862617512,409054566224811,305893801954896804196717485,229723357652873638582653875,32617194543530491057076,309522350535497504375313333,3070233959825051595825124316086,1842250647316016467262979249080,3763492480381156539303864472505,2060145022143431281212756726714,5709671412660369727223117164495756429138105280,2535609513438380704522493203393,2416735833167915194939288622018,2535609513438380717724418380739,309520579395827449620632516,1355848464654430051047786185371511336801221,24015403015424706445376282373133254,1393954107331098769964994128327367089525708,2535609512847994848568916415437,3070244839271966386558696985550,2436557382677474330519436202961,25962128096456822802563099775243218,28558890586300848794977315641627603,2535592584787124941598610723797,2535592584787088910602568504278,24339961183164980600127596876305367,579285906007988436431581652728403278976458865303760303301979673569,302264220284781517201019874,90989450219105611911955673713368495808538866422757,2228552017806835285576793920487,25962742176372263129407868882129896,25962742176372263129407868882031593,34979170576848733148138,1393946130908349612467946705881550094341099,2466271569364566459110237279213,11419364598742845947864640156965149125675652080,37487819466748268155890,212694653870081251430629978591428776947,37488107906035924112374,25680714304861597832184,5040545601560716992998840440027482803316921337,615300976753017211059428764651775691265018,2515783127635283284869800334331,16950254236503935526301952709224730419492754428,2270569992821679877870015292642574184682495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3258719380708924966653619873433481790372064410832005377360338433675847823582702811873905352291634546304937652817879536856710574816558619923586935910657939849497964396498464323996300709387877289466350915728623201810959772740665209423567798698698994506492616444960360094745605780239881481607684264405629899425230061222297914458701302197343901255396036169152829961019618707151122646750340162878337518535353989840983746585714045077553732672598180690642072126062869784325499864031700834238855727881448996537844831131082374904909556969306113227938636649117403499798712737502672402510812755597817475339742663440028284253691056822596817231507479767656148511539424206101228531814801234581625174547861576624437136236185651764901086974061534009665727834341142544061504667311453558601345275452520524283217368830585590327507668528776057546770636897522474784504905375185788263766299598313452454826405110278399881501122752933049058440921417859923986489246738494743284049199152625684841302943325635656736073793982403795479440085211190806821714923119787196222178110201879649152362619210129882456918276379306696402608388370224435386837926077661750575155953963032638003092415770744351529919075850640556552903661478626467700448453035779730991867169936032167874464013693165942424574251105632821854059617313572831592493278458756182797436824477066418626304154213121817494635184259206794912256138607939481596751310905497708894226348667179738513211725224346696180032313501256149803363300673954417985855059197030582163343290951396971857982120450638358463788608698052917375033481373379529705563269036270303649574382573074009889295925195880057501382636041990515917727850327996671147745834766092221389662307442725236228338556690796116651268763168456212941771203125433374352278204634487187632714025231799042895453076933161599992214911098324956535506692598824514536250142323353807397300482048909966273596423654170332573695130733306123219390262403106231099392501074559058738219140552115960490269421860705420918651392071525231979359542569490570500704562961716187588879350088890157009667107678196669524372293185200272059545583801624915591624107759002320395547420712792948892878239077224595509246831817604521474371398283058409218167531275029896088489633746715195957159722960930289685089527197521444099112875228682130340087516796643385238521261003474269726862317280856786904993454115859317892506633765527277719321278578445781301633914902729356256955843046291517584439234051325049728301981074908080357315572089529038582382224537838593766061578684543225010562695118279788894450427142210515531462495990718277829662473380502082939875807160234004125677728925146652608785807421912406619101940122671395908389518477621366049548077525022967024677495701373972560041225383746356560517357591562762497913785477750764270303660725197832984512129123313967057769340850345838865166190916516437658545997340260792096178994130192077988452883908082396994933057741684825070975965241276728885827274023948010324468586076755890608138034417753854745886003273500428894437348935522519142826032868391455440515405632697275812341457319768944931979296826709123095614063647401864135758763264541974229951145350949960200618670151253041409279993722594231512795502127991853031308370155980985850242946371668425745228262929717042843084171424175791070651544213780386589280172395005446326435796599812309920467217850675252086427655182136498839029045319222531488007110560326060008848567447320185064806902842929002306887333450419958684504361552418244304615924536574980194653934719291821071443244974316166498227239216014600262596686040016327544918445625418704827011371250891391164776762591586551987402856080889035473339412882613722220597599701768049902778076723390228142120683404480055971715920431135166341513327151160019628381022396914989244891444171533778439648278082582151943522942945652228950813830833947406346876163098119726290331034962219060823069953199326291648879636115397984705726329532455944954555120405123966795739368832436594541770355316241789471327734914053047583846)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [213351479155266679680882796648219743234,3070166259093691409269766525955,295005647204103770776638468,74445774203715786664649797383481398280,2505882017350193135371082404874,36749301299813494133772,24014927624686742370886763183379470,257528356446190115056555023,357850307612056555664675857,37783490022612004639764,2505882025615091113713096004630,3070196483124643542324197757976,24015373314535170207209913720804378,19554610058014967474882323840570395,1328614575402279006253741032043989604045852,34388009943404070900765,33507511276721658901699567054591008,3169263123504034417097611056162,2535602259293131190783443768355,256314707251099346485908516,256319134469677043489346597,90989450219101622767208941065596021264151551480873,4090301392622498481252409873450,22717170333585490806856248589947947,253907698650631610280138872415893885998,188759219443241657185356673294426313775,3644784427818549221708359275568,33797822254624552358962,276871759909884328860095539,25962752021863400093087526422352949,5709682301696517132684382637595283649372755003,35422018535405181604925,30698553024673011176511,307104349412525485645632577,2307798318193863399417258513474,1842273617939732947107063862341,2525689065948707451321907483719,37783526058003408852040,2188930684470993333658612208714,1842250645987760821963344122955,19960278086147424687370381167498316,20771653668226218585669895144150093,272040041236183747312161870,309522645521233511772427343,459410555597559907776631888,301055737187024657055355985,3525804362961725590651708675154,170161387176991844683601186107305038932,3525793483957514632296224035925,2971186667866548685143282324566,2971128636475674098945734382679,165508034338067274143630648008098255960,2812711000024906160493820417113,24015492193048044501874462109602906,1312287004208619690570959212860249768137819,15091123008167146522075523541242972,9087618921352024811390322480583773,85080734143368688331677951454622815326,253907698650631607918955630976775787615,83085512698250258351621328679371314272,57163132643667681455728475384666264673,70456386216586847059251190246918001762,11107110617132178985172921917501162942684271715,85080733846238899944036504130804290668,696981374102783355927101626057038639699053,15612209523925131172426983630989572082039034990,128617809089700860333219428829049656055407378109555,10884048715314325628377512897066519470498714743,3763492480676610700258364494968,2228535088418015971499210839162,309522350283243140362933376,2535607095586705494857716995201,224887063195663911731664002,2535609513881102575485661975683,499303630770310708948833412,696982703574187846202461666431055875576967,691534862065506381993547226121776928298121,281713808976379604833342603,93546141257103134409788270058743472672642623673522,309521759915375181981062323,1743228743095197694121862141109,82218566838486317567009630713365335729580141253823,1842262738935684133750389150913,37488324114002409985225,309521759915375181981062348,142243623358562665629441401518471058642,224885586339236509943502035,231611678065401143588522130894252384543593970407418386926997771069904300971344,127329866691993065511727931481609323230576410367718786670937797324416471849798112579065258,421294366833883660190736528161589468806124505128796541978152867267,421299991607473057598024371304600337669526955077113379577776641490,284121477454383237738665428,461847149182795861154797014,3060833637736909994782066210645760041964183460353868795183173393466337179177227771,32321794436768246928892,165507709690736415427753567211283617279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6992895561046764096467617445658445809797127606015300084065434044795471352716503552003309600014991107405380901233268668242097726073411235402053001991731288498182665861381933964224990765745891464277426910143512333318349489015199663179112191157657452617537564097330958602718917634761821153466510952791636697639497525778466243343254339710633735868544846969910265597972946461115410794412085409015713314372480563819688554420996765008505222504793801452850594338101043038096668993558163838465798184439061365176243906690155591785385774726510336302515315546966908804825895772935635104237127235874935560669507678673018452431230930668580745836070656153781570174989334235118418054516864399155604012787145818340905232548678059424753702519799766677339985738329035635365413193470877458196759233426646946543242175000760503235880328858978963144155107447093422935964169084131771498539498741512586626627425245344956892146967684093728337400143793179956319686963467762091997689193626458375988110404057871870503061704455326326277481303162040399897100553695693870276038243118916046358811762295253632746432428956884861112628858265259067314023299388523060066704959504690307794650827514634272612457617173901757507716579703124660227159603262909794877687760540705286925706130556816367264274782962099667088575614465166987886289076837924123380717963563684063908274543198326791748740241167177432328154515351047703987527724216294815512746180533436416527110897403774839293552614812728531325241658486391543496787084986911536499999150822494350047992718957758717404592262562815046578104882246396335598934086920323189587847818718002441572300268451626588977260452798100566020432035239345483366769762208497267353291797644200973461299094807644558134099709559651676431823810452081418153055360906132056146657167094146947024881706989591854239083967735090400689797707380230850773068513245939935701665684402264345755337133435360586530005027402714404914789864085836277452981041230014392461695224804696155608253478091594911643097135357381952440108200682845280721914214239303159689472804912439155503476386176020412680172496715259049577166700659044216672687583857400640800853232663339980347279378936283878690570597487280369641867916169120426328139179735906119537170061681438223081819890446689126822531476695518405159594568250886943863473044646046132829555135361677249596554249578416764880709286502681867339859802383890180428439729625976314270625481371726200113854616971850386543782159790616708656603743032537729337062649523226413647073532241303391535251927215776327837563383784826684256935085732173920029445329235960889284117933235235266460323268182427663953005696924545121229132863631637749013645865976735054090460605327899191209790578764559335456618924941750537273142313095605899011717118100449958875096227552052987309752438162326732484850574910151153408727576842664972115527045551719421556390061198054245210644102381687423176829859629422101834073192405459029619767851299108916627276322767691665168538210563321132966634839793009172168073581997764195543996027397251164526630613316007818733523745993937468678519605608835146338210738799851846526313064973839392899470820009788747575426993229204040876551937437450112258184640992524928765124326456591753847353525444)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416730997464690779602815686145,2476167837747515523381427541590,2268180609716298327384800433752,696982698705854903083654755735878830331538,3070244840157428127491186431655,2535592584787124932802786137768,158853131347909094924589251951685047977,421299188138415008776967545430045322959344759039786637606853023402,170161711725256064053231139056433043115,430393531643407235837728429,290169648056909019190171311,156867889997223168094324783572460574385,3070233967941727076852239111858,1257898208186355214924024420019,2535607095586795531661597349556,2525695107773648283055474546357,2525695110135119790055116445366,3783299521305050719057461843640,37340209683300512241344,285340734711847580704872129,1306833179064220114429902127707914011219652,3763488851832612035582506211014,309522645611292308568741575,309522350535486500937537225,276871169560024181851690698,309522645737445878182713036,305885389230764286928852686,165508034357877941549655576294008362703,160191284663678515975019082395018630865,25962752096817538851017276697384658,309522645737434879845340883,25680461966938727552725,3179155757435102593695609919191,22433835009961551173337,37486918810581583501020,35420883269812655265502,20203696714369596246749858442811106,696967412583903371714232239643079863736038,291385954105731089848112873,23041411559657060924858603296429802,2832519253416520878227651761900,309522645665377289028507373,2535609513290770771524779251438,2535609513438380717723344639727,2535609513881156653874959259379,2535592584787088904016773519092,170161387157173929478655283160816621302,25962128096456822802563097896195831,85080734143406172115689785660422919930,85080896432393562271902303833058973437,461842574390338157274928894,1053714924651991962367140609291533174364189976364357377,304684285785520993186748162,2535609513438434796092506740484,67967944304121954417462900466739829510592160339718,213351478877943934578174558548930467600,85080734143368688331677918469273982738,301055737187011454325856019,170161873994436420517592073447528208156,30830500685095895032000235791357725,309521760167611957567559455,309522645521213707139389216,309522350535468914121021218,309522350535468915193943843,20771653702076141534879512035923749,2535602259293131190792571590438,2535609513881156653861535979303,388114462992004796308740597508901231950919962600154996315281703053167186614068,37340732067864687482678,85075865770817532749033080858889459512,2525699946428766116524559079226,461828554846766162560096060,1747775317402283200554601264791981019764545,224886916450593578097121091,696982702600533162111968560114199327709001,220051213172135061398165323,4090275999424091667344141686605,3070244840157428127488770414414,307093872184388361979369296,3367435082362934441677360338769,29856974723800339592247008747099987,224881454268557395223287636,29856974723799454220641849069541206,2535609513881102575481635444567,1328619227943643253091625011587563749447514,9024387428850178427128082408408835087739501991895963277155,1393966072005891313579466962027261856651108,37340732028266162755429,45749042318667342387047,165508034338052766886221319868325369705,29856974723799454220597860818655083,24015403058946036005546125238114157,8296454392569846322438248365644661419361376112,33183864269119844028473760716887923,3783299521305122741461758973813,605583041542621979481216409474164796427034589716405226366891661179,295010370147117773816502141,473917517606792294112368510,2535592586705838537842411214719,25962128096456822802554302876915586,2535602256193555731454431827844,11419337386788614432134643748259989104413710217,169496773129572119229503485552516470667,28042221911050895464333,1393965406418209002295562785208415125575566,1012748121562419363268428543039043153303443,3892308352275585684643925596052,3971536514789850022237469546389,4011150596046982191034241521558,4040861164074389980213006899095,3922018920302993473822690973592,3971536521874408684818655942553,4011150603131540853615427917722,3892308359360144347225111992219,4050764677304114359831013496732,3931922433532717853440697571229,31885790102850254518607882222475166,1012750780342929491594304355894836433393567,1012737487089356538577302090447448512272288,123627291226918528204865446931775035297,1053658649836439058510591347674108887648680013189027746,1012750781316604006905566364672278699120547,7871453871190850939136634596056269917623846694190120638372,1012737487089217885664058597616933472081830,2466267943766762339862671660967,51428221703619033789080786174698904333211973598723993081124862,120974433685535666799036435824421148671]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 79414991438550661149160547121789485178928195297614298905270659532757530600455215365863061435276246888354859801964474296498383629369551274180853382594382453417080904240560886857921569468862119923388713042206363664216918931543262709378752411332234049560575543548997185984078558561521012881651377818328183384279235858063544776135078979834218466888204054510747533121155999399720624268531231879701561760574507699977320266929364758148979186063308471530741364035220553184762720852156406741904635336506813955941357649260456832433543308436191123109596868169979713463258486791784265713112475264238898569402491845540142665739150123090952008769812038178555608902530648827822484868028726995107103680360961967813550704262092588995105017207830422442809908553046270294590523156643373350301808547874973538844307715349149021493532247857996957305317616202589767532668689921467419158865538785713249520169735663644571015489946844282806992461939968166364731672016357111292034544318149000566991542719541010534808391117140944981431268976201021764552998567001782120066748650877678468903332564940397101506311792933713300811812888565659204276788856254543046395845777264891369197329020393052016445322159816768151320976775073357057526864803908586177612020228683857450405331339238617512668829166423157684088272848373795670948097214155489829705497746848215118751607211956095590880316121331317668791049599399774990740452493333625438888678301424670153249428720705992650533445160576584403845773884901728630744038078790512615925536621206673748235524824683733566227386525204849908004109458657813618550507827036848210067004542197511437078034514309995257065482286286548470456152637467385318576062432275532621018261420824614515501106189871383988385316585921226710298742265022590029865996098306968245670976003933398014118048815472567905100003421311095908634918417527692295474129966446625082149337788469192038154897487793254486200993987595930376593148727475477993587223565770594918979696144099558678217756674934189914125992767779829414453225480259306993896314621976911613737700596382509732328179885325462228543905852901340347064918177924830293069260124110404896096502356421156543008091874473460158995149608746430793472736403894922107510034162440560842478091469738854373555606664844692737330008110129397937140731408969163602796147812610744350538178438170663482056494087551411630703177530612183156530860270431794444154730392779696619076511533883197924807903124539222083595213397398101037979916094127892366505634033919997628213718759668187680983515231516292535142013853777760614176269226267459674656134006423183853130991571320260815285213960135937042088055291703029515745030180985622948971250697859456873282689385954239884967722924271504968108500594894326463349315064777684643005414154158528494403991994729736479982637651099059890796915615454866750237767387352974076570814655586748943739735880077804062380801631828090833483853101850725482381276925971457139363081898936043118420138219431328651902397278616576298361562573398932839544882781021602538716486898209506257565750535907753944228519480681325623075776213439291319558959619450083242885525700789712669753878523767193967071487768505967950346067528480599592021946856985655419173568851307928612994277594638028485156995245039252275950093200379190225444285074276926421457338039277217257607140113915544117241112476397032452865132629591032)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302266581756288501004998666,56377825827973983311884,5783356174707484190296241603924352406561785984348482068583604442830862,3367337155829698736953710188560,8296432611839339285225130485805929206328268822,28558900526089675608296524681811992,11330074483727771000319548026841715772445497370,25962752096824622490822376517244956,5709682301696517112872505862614483629014390814,2466273990020326920764349257801,411052931922660649335396426,20771693319791555742423152992589899,162184315222353895374032518914072778828,11419364609377968146825804879446033022769240141,1393966071762472661178631184192247465711694,3070215825937757376390993778768,31879288760580645820498,22433835009961551108182,309522350427382523064326232,766340221518561747507464679698627969861235738726537305,309522645611279106643564634,156867484299491730610544173940651923547,2337507670653596743769121790047,31436566948994058131555,696981374102753636903678039636835883292773,165508034338052762901328217208887515239,67964554449274371863893465688382377332904684623976,309521760167576760308504683,62275102542224527775318358257194909767260492939648821756205175,374784271350003903954622584,224885881487146087343691897,2535609513438434760912161183866,2129476915979868876314823563387,696981374102753636903678039636835883817084,3179184781838457049551477839999,579274657343784501690655370805927760746330578144090486994442524823,4960936276317478023962090901825756041856603560811536332049338308171943,696967412583883564674636817351792330414426,696981372966730681650517068007222308411739,231612340956635616072480761473252933374651712953007274170707654267609002449289,3763492480381408787072150280591,22717170333583424789534391629158800,3763492480381246578311063050642,696967412583883564673603673563082477541779,475120244689819433395427732,62273410301934954001361666996599002565488831378023730488580502,1393962082942531727809469644137502236023192,67964375912618431935337381213861229240789539953049,473913090099949039000689050,156867727846897155285619790820482554270,24015492156778941603716304573045151,304676167236186240122657235,421299188506345639612754901166263092780756061361146609834532968934,26043168585051909413281488311982568,51428123596966020460541369771272350192963385531917815839103465,30992789678531565876379096182626794,270826833519922070271465963,4107749086650341869,307094610071945784262990318,309521760167611957566511599,2831152787421590413056383106130822539317872606448142137896780796828716102775413237,696982703574168036743981425088602657790459,11419337386788614382569892593834006109931510269,93547479525074178317825492903999783751536923318783]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 96163395375902955896537871238253933568658428741744720783915721948542873685031187593558963551208237379416114940325840189090934153973863710094675821841104642702360811642725221005763617485493584441909146593898025692813001328923903079178165944743743704043004051171577903997865787110388695680282619872294899184009169514690720421251724547685563988644377765274982312580917218047354799221013962216781089301818747031330735005110599505761502678877902086062876699040434202447596296593299860249142458438486027880219586347634361160925497120635246033319160442166789855664130197342847305502147189315838515273437888502724643384153071234225775178135593756972044657115153012386145116392606412516270817270778495004914654771923541056756818211192535587687467928858160983767507757552561502247930305007859987482870529045531239742337249802205153454854584349578185939916656439432398408259562505455362474765982533086104892668330150345536136163061432721751538682247927026807188174903673398570440682173224568342168485235391918527229174146308251576945739374969074083840052836733757423278847080632162900848085200788717921996297224810738401477081904305098839998436519839858998783547476462726288055641831087151187440788930850190575870698540828156043730973757150425068959815534113496265334108940975594122916521431346762725208824469700770696461534750330436785831841455561669781105736522304281910429416930149989136143032192381601220163059763334085856581323960943099198485539168514966585044737464052674680525081571676669037926431866411151022348301862272700001647584156095723045819939601082505063269081918632940826108524268736229548687625595347709554913030304353536750281510731350394965913503292396440532428128074156431906518318043634621897463457333494708633250626628277659650087693839960978770755438165904853380507395686731092432580136274555239697800966348336398464390717881229422101249488459771620603719203722285138650433611067460227363404301640829343395863893423398495412569690854818195335478193533690794929611700647336784721614922785015367249464741238037503348514025175327542355530635744709677956958069714506293671754098910939556302051152882928691067192571823929659393088535257995298064687908391159543925371026283724487605160529090532991817915405464168557106706130990669448862876350333183954084278926795192795654557654917757672890248975783755957254364320953068626945340057115969311628447282347507351222256094470820142070796600130902168005425557807862441068833994922539521467129786367604360080829351477984513722815751026636510223550844575454944584936732447434992227481646020289427460414862042285399750185890124231689047564309443304124759029968465246477169043252442840767681254922011870914508468994462432550528694139081841431194070827943236673314267609300017869595159113164818066928834696796122203291812719236885708831540400174426453470199484396530983926909243977790766381213213714770964089650021775299642919453196993376132286767014896108163276667433168456908193072191815131602135064156452745183549775108632375310608708450580303096837991000253379141466988229567247980315886430780825362848755510304374220585659164263017115881785968854799728401208)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393958760278249887178221021078019966638600,696982703330798950301454735186554700962313,473914123135642561435081227,30830500685095894815801069962926605,2535592584787088897419703753232,309520579395704285259405841,1611700922059155821331504237873032659245590,2535609512109836822241314642456,309522645521220304209156633,51428123552052613376094671073003579462798833488878605563763227,421300393930558191740149553241434482960282222190955168133920234014,766340221518392967453471894220750136055949581693655583,766340221518588970096818354775705039829830280183454240,766340221518523635882369534590720071905203380686854689,766340221518556302989593944683212555867516830435154466,36749967916137334839844,309522350517430324744296997,309522645665370691153435174,37339525052583531092519,34831578539479455078952,276877220704646869425494569,308310325320560923475384874,20771653705709708188312412492732971,19148862829527799146794942837103148,459410260233429169751366189,285340291827831633759869486,20203617472906831408853541868870191,2931578636846685117654940916272,160191284693422927431311389523707370033,2535607094258377719380438391346,3169280050826692272139925953075,15416433952269241792575318232865333,10385831768339709429784969992772150,10304702158946406058651975116921399,10142413171556249846133802480867896,8276074915343749669611879468177977,1012748121562419346340958311255606592576058,85080734083956028926590880087207615036,84416120105873029470470410794578516541,85080895838114635157125884663571356222,8296868200521985667520463534511104531079633471,85080896313541645765621162123046722112,83086648671663730686843616574586755649,83086648671663730686843616574586231362,128627310138182612593645093906624390137673543359048,345599705495799610968796765885110173256576245904314225817478124612880383646281,2466261898843615314620559727179,10385623761771669292130675460708941,1012748120913184164991041738001424509606479,10385623761771374396451268792031825,1393962083348219529122301342020752696482421,2466237717670549623838492695161,297428516934256595875502720,170161387157184809810509392868567489160,421299188408233000288452223650387590431224845908046980036099480202,1012801294009031453555481953561174862633897,3451291181574575385529262985184647396696286543344281091933547292171188,28272909938191856130105587802294218344235566982222044168713497072538262508,943002536991636541546184560012368772165406111319460214286913345836025466340256250751782195186301320076287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2033702160408171118893171008615380456310998964344189064169829677198287683936520295568469823474615892092956944642439305759929627020199294345731569815724955644420727312377628565477063399710175067990261122567283997393787544839584761574404249675973866045945805693730531142828890629818564108048784157341616133014525662633689598714406544879800780047761229810466356374693077145712257849528811993049990329787478861213784341176023929178679506939008314247385861559186885731126981043033818934624949592863420389554161639073317829506464025773382934095607350415501649207367588258909612271431186455401005994823328690876362499268318995683960395196927792035999560271069373534409225856472691091220597396813655863150736853030090430326766495041181193217206771849551605704744492260523946293814113156108265783434876373624469998442431754693440325422912411186464907854279352868619784518345327305763290928616865124301296714110612585874323719683868656045065395943315964537922767040171460179252427141234454347402213832398546872755516434116382309181762744512213050410368344973589170739714249964557953332371069930349352250873896334182733052445146556670297816671869856685909458413575287576252433784952542734967401459140749132642220086616783594299933835536799493427907659092446665914137396693226302023733427123208899822399048917770989197062174952605549675456308438789350475415252254656019147622713622970162368858703713055790252384968169045552558866252759994323585068252192070594917419188149411602026554193113652400550036372820182845822046249472758415216890944931287302837930726242348004020603759834705914834864697456266570118699969327391703520785319809004642899614886626337895091867787794582042190195196920289084543208975981467294650602765784041612154301868292319612130360683055115466319923692402086332692923475513053587709892538115302069245355818858067490620402923432316860606355488336309333744833815632942754839420122568442013062250766723380762163031867988318154087068937918027396385968566415483260859030443796124670300673223508104705171445260247668089188610679460694545237858352706150055553357541285414903422174678133063742256106794153778628141230361228662818135761031019417953904892764066757678126770556019930795415349231972345480675794060894053305029243158955846840763825974033941394044855660830456556604786971762354558247892295944560938080030438335118616684588747887403987996913120411773785287386812600098561484840856518277373344928363319481968655982429827859562286646271866970566484312454556913738856632712818592366366555651213893325601267479296342317002495705133705504024421004352289819582344781233107770899837714862713046885414903212429696861862180185541108749935803855642892523673301608964780532456033150974765218282711577905201826693247428962869393023198167753755458669074059613918707908757309210222005593767984152766991342260289276278117594913212703179968402191436033535323528526535024418479284856687059351395022839059463787970302151509078488450581139554786660965686083835027070038600530920733368758672785282274378446461995908538283135799922085492857365642821950820116312622664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393962083591657961967692946434305900223523,298637885547795384210627630,93547211899800236261612730756377973388160838474799,11419337388782861638199625784451913664240196659,26861197702846362197045,696981374102704119302106624425839918324796,2476177510334555939558418127940,29856974723800044444341829394275397,309522645665335493895429190,11419364609377805867747980109336487961275735119,8296492514830144825862346626189842268800883797,2466248598592465264361053756579,10385831787687245000189298854501582,309522350535431527503633641,309522350427358332196887787,93547479546857567037703042677725687367579442420987,18957027384822792142966529716887119950551457067,1742414545682584939680590087007211588427053,2505891689494709887342454054195,766338757474367235419981486654618842582105144987393334,305891440447455566609849655,85080895838114635157125884663303544121,22068380863840977474162800867188030,276871759909884330202275135,20771653687569031753608739514293577,224887063646008479694757195,224887062078755809369824588,309521760131525973862292814,170161387157170296945253769354351025487,224887063646023873126505810,1743211817100561295000876916051,15416473547005324375427447540620630,20203617475326897377995964255378778,224882634860178119077436763,3666858831874579144968276804229056296452736366240209322972557791665504,1546383988547836548377599427683219512368483,11419370061872261640838157354338890842984226148,29856974723800339592255804840254821,3783299521305122776650426031463,309522350157131355680284008,302266581756288502347177321,1393962083347724301113625361600819072638317,2535573241531181121590555876718,1383031172137134184441108010570889343442288,20690494353107233696687365702884721,309522350535479910310223219,2535607093520453959427827047796,20771693319791555400059412228676983,301058836564314606005329272,64482950112795450893407310610568414900955182542895720794627449,23041778053987071111786897221492133,605583041542621979481216398581805417020448811344038112170709556647,104451235704748643106375340087349383530288338434159494116977923716793219132388043309275513138704489901,305893801810869588326653358,2535592586410618588272556219823,20771693319791555616232194342460850,305893801954967176964021684,2535602254422145823446029639093,42188218928286906166253702194858085392697027005279652159798229362656091578,28272909905281765057253225907902708682313919195761246888123334572634971642,6277856101522742132650715629513654078263175332437613780475,10393388736222119400280866110277635290743217663]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3382966831606571787555036510828721531583133746763339980179297914108968303674535274074579629034219218473807714369949635476523614839204490524932543603917741026416225733631993421620594511825145458740774027302147940213916775601131474356670210630741194735046669590403504279683868625520554112225364006159514957095228689102285162311333907219394568188779704213938920564785380284814823944747024064508804186090963703983046788421810551114451654683206258406176100907028311159245870110645167235287943764637926436717466323413562882799205368714133058209109523784661568264687768574221960096472927270269479603856186646023426204690633655041289601483925930050039422327731409644276143397373341442336184355300018305720005307506257006401623765472666631337937374388984869323576372072820554910806283793154529931930508644228216428744919247549794244845717732370340855383105258764973684345586738616643764200410529309469138659238297345660814809775070234732704959228913891363548769475809119967061018387691614523680457343560198817493828791765237927055976864823374760143277384796335257065533383980259698330599392652511936895001258067494795664955011551985281332143348966067950111539493025749239295896889602953459563487254601534120801816539269419612341646593856602014629160320040911733925237339293345932262294146123857935514596954249996713618093137079057880446173110465797197692020198335334145775260810196298658140850580017965245830506229371676929073002218084386592855246269909970128620208799392462910990256033700410683389693730878742060309325423759870574571959440641852144776769944350048400202287138835403131169230652362709811435448498290938160005981393167799262023787119207233635614902436305054639959769501685581314815637953975259491489619701097156860431770213281461558228460948825204887626191065348642166650136187465759524290191056667358498587091338779125242846387132178012627618503416080418672911249905444167746325217960086595428066267411452212155791957530647992358122924624492648517562344305085782152172242834866816746970840387773928794732710787485716207898250837024327518990194330731799486575324990784441910027161556575278295678577321098580424240643335156832690035824337960208390733564737542427206009218147696555448374802031094784347096293723748147562891131551500938184462042514048325066062601270508043773361571318474746792585040975846337897897507236334893999968292622371717646722252791360424280289950998329526064355650527935639074670804708540464549019773835805379696101178937989702377943473953767148957945697490792070340416885085549199845220809869874633751305307812796928843036436353975512016770337356383803727323020628331809989481837962131100369919154659253575090805524362038335249793448906505450968457820654440445967133733952546998947617795330364706133660787787040865871872602705140704189110158653985688662284563504594341569009775371081640031781122941898879519178608151387541518033178963141418978871473263238296460812726699641819617926597744949847277863577281537557667337737797082480551955425635243053535458788389602089868197052297599782176709953674579937261)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51428123453276294287855511165583241758464325241980521961922367,170161387127454900299072154243784580928,24340010744287881575528233358892866,3763492480381246631096749006659,301049243176385011509763909,170160981320802880477821166983538057033,37635879973044040310602,23319422840687685443404,309522645467177119419146061,19797969280834093634738913020616526,38874464198330636031423772547123663258607471791151472849713959855306088274,212694654236540526576022376203923922771,29856974723799454148540266781777749,19797890041791246993900453969010518,24340010751541436493220407257997144,28558900509164714061609924083752794,22717170333585490824870647099400028,2971186667128732985183248457566,309518217960358054099689312,1137533503806243035861737651977435468490087391418654562,556772572627324113953071454358297463602868764674006886,691536856232048340511687632346929394360167,766335836433808616182557345210467535183934344572706668,33507798525965078973630738949119863,309522645665315703492353912,22717259503954093588206726867984249,3070159005391055660314035691386,2505877188731221034475227783036,2693854246192123169167184011136,766340221518523635882369534570154903615937448271323009,766338757474367235419981348001694235804853232315834242,2080058390325826637983610346104371633102723,459410260233473144847769476,309522350157142350796562315,6277859094677827739282559468003824239458793173490454142862,304684285785520988619186063,276871464707900745444630416,19148456752552440618924865037410193,304677644146914148392279954,290170534095326230542196627,232139881090491989481660308,30107896891158667108245,291378574471174721038065558,291378574471240691735732119,291386101247250112754098072,291386101787682068038557593,305886127190616791586316186,766340221518392967453471894200184967766683649278123931,284125019517515323575508892,766340221518588970096818354755139871540564347767922589,247857244388578522352197534,224881603211769205075877791,766340221518556302989593944662647387578250898019622816,18580925650067413665145759215263650,475135296908640830644952997,489642406744016380741427110,494478110022474897440251815,479971000187099347343777704,286549217611358059267235753,35273525729731376750507,224869795854245219969965998,35422018535405177446319,160191284663678515975019053803954937776,170160738060650326442259414433186324401,19148862829527798786462972049235890,2505891689494709843336487116724,304684285785520993182588855,2525695109101831875173613772729,528244327103326006037495107387889823576005689972288727537922383814,2466273990020272877568820813767,24339485793635942417332294083846089,25962752094399687247816815367069642,15091123008167146522075523541245899,473926371881774099594026956,479971000979847245467557837,493269185067674557594017742,478762075232299007497543631,484806704330372153371074512,489642407608830670069899217,475135297773455119973425106,15091162627084697228513195717697491,123625181470024420797902649832373362644,123626804241056077112765676521387368405,15091162641593873603720533023465430,86178722600750389550570273456207723518809578493137510229123032,123626479682905264308770644455022206937,73923711125813097118766470280673444894799347698819149096853466,123626479682888336838610905413796011995,123626479405586141261226879950210244572,42187464049780225948339448960584737946359242619685533031838645988063223773,123627291226918528204793380541644087262,54640454528847026004914593759125171360687011285708477108363232,123627372307034504798983732256141287393,960870833930252415663187742237094336655206766321901539,123625181331371507554409819317333172196,212688812456887237235283544189514457061,3990493405925623929013524345226373794369953710480063105443200880254953,5709551623295813058546935834961247533507157995,85080895838114635157125880259350732781,2080011867345974132076659447647800379875311,5149929093303359570244021382646315690546265931860991424502026088652793,1355839822887437019949258499388484027490301,556793399739367050588343096190492414347150498502844414,696982702843813119293798148591810379390975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1479135920360327268578812993663560212627970104937806162642751994990282774096490075947832421038690103201586799313080954195827183727022376304540949354103626624010530701982473299564842953813691648357502483627484468019477468473329582416356610002998218174516495858824881521694408717552589361641943805084911394938403186784527830291245428878752478738059414145191743671770764604170445855189237007342640629719022010260046219240535832065325168969051426196251185356360739777694208926402588565783142499513709219509348133291305475918314083870035737762969403084808869174449842538254564119553368886352191532215293131034550039620380163477747998436045227623861694824174617057947834249240925416381726646168490652383850432225758328229382453184300824875748685121469864723258598879759041692797355045631637671400231023646420407203740554363240045782646200373189465440199347142747180885998282987313577819203579649293028315400978727089020610124736142043159135206967072094342726275941160492922101086586776230304976903048400710300404524710423954115692384825583918848771900608758558400171136119883584223149607375254985622765958266200852157222704866261987312555071023076454713295724647652978912696106628776470018784063770425012859117676793721560293539195541288975984076134404018403875799294325319101607935168152995895250687860809420419075263940847071504554062114890196137247193655796319065708267872542824145057699208589041977040772031142095831040520672104576707995277953486014147486896089703948280032784228077577160150153709131505699103120303457415329467856950239700736708454989551700742137310255413058571232976857215374797448950664443450146813219806061509823641461983766246490058137188510145530128901449483629742210449548803311778175525878557268365790493539727249970223276895306966362141019091004829336117935137158989467831048174773132897846761032104675236042084719504237435019500229576813821837523573741602860909783598295622464197564399408021385431054316404102911370904496124298385771657015194466832621993989035385716070909726890900671769862758364381428007089905037730944975053575966376374969316750117996749580671437060657236464238558274273873909240126693636790519828508517199573908582564878754668738905044345845080707103430393721205774642875096155617189739501886142838357604976408501722968499561311366484592434316106232703031019459646033753028550543499342633955699889853562834236206117922321733630086605795873410256030536361540475232794070280340016791149708897161732586788115429601721320298814678959932039830567163543969490059735824100743268275586122413049739270778679939806860291609080749700085436517089053906196209613801624265253182306039902798012380300094543868331125019587596888441831845004169521095261987724470559306131446421088875218373307005704226050130252225854962209781348873344022908693506360143460388044483624427256080391634577138127899029123969321127907908428661292962378061234384628824853840755886632222582472982689096693828927113384480194821779102326372047680417257201663268055919893404826076413980771348842889214889461379527396878204957237050084689746942526792189913555010466004911933389331940094526082476019299792786088714100565916398767617215818751332819614192177277257972518273491023870305805674840774467744955306454330448240424927518066605192508)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4090275999424091673941211455488,696970071039894946382862043457019874254851,3922018921336353441905552826373,3169280048465509030704834191367,64283799617460841038071044180849334056235915507203235363332112,295012731564574978445975569,25962752021863400093065534578925588,309522350427393520863944725,20771653682733328421045443093143574,2535592586705766480248910159895,37488323995253543346201,307104350925734969838968859,2535602258554919147658795327517,170161387127454900299072156442807836706,309522645665364093011075107,2535609513290716693142194069541,76740609743028919684038206643022802194307072595073491566796843,2466248598887937419903254732844,1742369349658533856931197022845649116733487,1203323530166581812971524697892494775427120,2535602258554216495956969201713,3783299521305050683868794789944,24339891873029890508270741239013434,20541322773636993861568639213349899355555988439311921757152604899215581267,2317687326822275443312783925332,33426678756007510029065091068239958,2535609513290716679936242851927,297431321127621364546642009,36749175161640532418651,3070215825937757376390993584223,309520579431856258723258465,93547479546857567524520502967971803514645409243237,278084522940507660618637418,278084522940507656860541035,278084522940507664913604716,33945864616761186132077,36750202129710532730990,2466261898843615314612238229615,309522645737445873887748208,2525689065358411640962128093297,37783489987423336538226,302267762221753456221331571,2535602256783329064885147213940,2535607093520111595687063134325,6277847101230016392560487202829985566218789702389126307958,766338757474367235419981348001694235858927214169858167,276876482852898336198140024,301058836402119036642304121,280504588657459513487663226,309522350535453520957972603,3763488853160849721467804196988,2337507670063300966395765465213,3486192698523052831414101713022,1257864355311836881521593852031,28272909946428619987452617434647212035666694385286071233468230661064007808,10385851542738602906428448911433857,11419370061872261601263971239747973556119347330,10385237513598046985390305850466435,1012801294009031416074059052919606746194052,1012801294009031435416872166753677031547013,8296557853033007889285539163209871974552477831,696966750890602179998405235261374360330376,2535609513881102610678624526475,696982702356718342301898281168583326474381,605583041542663884751886699473351991186383475532650216185607102611,3070244840157428127490381029525,189001651337975223836875150963058475238667171235905509617276881360576357459934000662356128,342153457615845910755745953,109625290238385477457649492281969434623558860054693,25962128096456822802569694965964966,76338581202385416325004740813021151839430598220869956131102887,22716853397962448867816568753660072,213351479175094277214083173126054518956,10385237513598046967382504410751150,556773669422634330530499660403796788784150496255025342,85080734004695224087031339010191204545,696981372966463275720961035451447728971973,691536851607124102752367858209905695301833,886041948939048170813401791547330876054475233546543306,3070159005391055660314035790027,25962603507745050016945418124927180,766338757474367235419981318181120748222890200485765329,20528066697087207301967580558598357,1393964742453178873170204561515676425855209,21371462704820465436757294175888175315912711020218291659501392747123226682182521889013,15543241093599986595473281685621284068598368398274925361751358447982666131199752970550,1897368297558592113711863347328430148686688493730789147897928724217265420925444447,421300394028676817375292564385590714918869150362259855869962265067,123626479682919774075639802924196045293,1897367392491115800857248562981144662730143028326310244816805472049531268270825981,37363786236393317096019394285258482849009899279089113372598783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2591039060022549682071169682114701039778672528277706873092390778604119425860434510044769666392838622301865679387336848814810338936515422164604167685206895695928865731122138221963861637023940663938872675932678301517099643800472174112020758431867350963295804630921431899783727184162750900696752806914583865977714235895077186394145694309117197537114563373310088118268821247452486763221572961879754763935990576689294277618030047380621798712454088147432503551739108910126528107547618513054143594071312521038481835917981794673822329527509708769981185235763540986696248602614485809715271753521669689806238087142438314478133694903080243822952157869951381647252057657290146593692519924601332177830537750758250015612396931645776418769561922779709907322075083356790853397386792392725264714208490474921934829723203163152394895757763169274807774349495789261289569277224069999017318031785852174802432719995094231962715236391228706712916285536501645913639711380124371739281358004593344452079001572047364941611028675667579650105373514525555283110989411233575112666074866845088459679954761117783856377258166923619257636688540411785230396234355823780746822008160473566138167483363856216503479385646169457624761788125079158360277150413779912084751463389114034104720435451716402273099394809810297559619056675161102307114217247588127976854248300907315550430593737861067838309638615721983007381253689690529738026323243347784783726734214651399112310221340286867578811352767186163546889421394421704238837123293355290213290783900490005344078743842893742495057290948512756663191878180826254481070332048010993280100368125418353586044711403326154372905537073065735481363292545664215098231887497603919074039489918766146246314048520256622194582650750930789957452057113006385147205841369328147215155374709334036523925309298045090148197333159940728680716890716670324935329339747279218519004668610579193443867060592459500492761634930758315352278711087650628409931785607633120839840279703000656873446008434617405513089224961304015569493405546959219486076381561254196653659198267209465435884078166288602170899933892579208821122918929446337618091466392578261787895409659456780040256134525928189257785739131755801177845996323313478207806449804203293722418740223740863703741529876692960786471285136723270292745150075286682481196311192239162834985131244315200435023650446906748076741150627039538873121321373376207958316015267533738011378261246731498848287692830179758460605838889746621782025105911164987028554544135404291742622932203422108676651433758235858381484209425969201393723807162069034111528105577210810322493665319272000213788411430012950252972294646297850737649480112242823489389631882072306543394665891351512024780625016075346841732454012414072329999442793768797849284484177671324054084682673756832247345587447659192763540737346610171816689331390798194566132388183557092903677581945935462584200519738383508012405890467175082480968006680777405376174091382868791772709797204548108296324255680360833171576198095443377987059353867010626948471250045624617388165692447995705856544629008156018744477804917887641117543907236716788055478990841198118099905699126)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231612230582628780141419994573025876186860691639829700706053930294235693490698,1157163764667580401455114590210514042426014244222088785369590333127336951902514100336924893725,838174487424473741461018803578737921404433545464259108,20771693325835151696637212481102382,51428221703616477900864148017265179295087246560729283775341145,14273849069193560466680124964324765845597102687,3783299521305122719464814518971,28272977364398046504541261360295202148348495350607712647562487212140307167,1742369351605674850756631283145278051623772,28272990839423416827200650350595641072850005886036740839902324407627850605,1393966071762502375365463868443259953718128,6277847101230016392560486959134024924881345810587565597611,85080896194686101006411829217623581614,170161792696418813031915658633325388721,309521760077478384851755957,33945864616761186132920,28272909865788450306356611894981350534071989493967608655799183751932453820,309520579377813059704038334,309520579377813059704202176,2535573241236033231804097733570,850124084878458885541910179306786498520572842253820877,361496269864865688222573518,421299188677880379752370590515439994932827609562370511917588325342,276871464707900769067410400,1306842482686674560739539740471879649371107,2535599838342042629388156314598,2535573241531181121590287442921,23041728536385499426359923345761258,4697654128798602979779107181211231199839024707477238485433746987328418690579754738867999192253285771143717887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12542508674588835255794440454306017347474012478130610551244907317966142611166625447545415808838810454583482483243387644775668976934960284460025034316051231758738415403760605408140269232645633762555741008829477255372184072686325845060134745061796702706045061513959908556026604309275582421564999668236459566665670610175769257439499820153676614615826398533725187242631525886903819751685185210278963283781524258186207524454932425324575591692576231422951418484713232143380311404483389943140668734456491382117831700070256192860278119597772776419130126401336554508277334851381151092605614166277021364864234806720537968583284682141263899826264713622512145981231489051100059332100088841018855532921640722335882856268871787059205383699796410132889269615505569822402027268958532239179506958544439227626920511122089468930546084471511130303710256648882190171473681042211677795464961123276898127463662758242700830230108665244012667632265496269171947181911274119421892407735077495747433917874968995807242926447660792250061343181310660894345576003564626162595450855714551833180747853183474653256603809330823445159933521096354008246771296579315121487749214644603715715578954630116283842921594694388910812042319611260292736138921713336167542188476989138324124127998281088818510239402063307138653632927727241357244513319866960145546452676167658579156874066985101072699609066158827851811207546239238268152965199613845296155874888556707062646292339257936505476084173491136699384499324909987716173124220553665934066789755925161186620834449545012424074653912458890153755186461923601932916567673796334665776735024270299644396336956024126144410391100084520870552830729785580269796869189974561353525807384919990473995743560918198285151307095617433970159601807345796363746714357571366074394474315292263003278664171529686997764266258931507355505585476061988359964713459295033988660674762143344851229630622067548100245064809264986727985013158053298981237802241950543468442459030744250470555322200651191145791782309646104121526630937624257830739892169831757190130772030054795192854941729783618113174829794329505986339784362957413751582082381970430149343673372521095623068096855925539637698319300353935437256911873902496089160934195238340742695541809094757833432017915640879882268704046826604916042920093788450633343740675542084288245270659703331737069255804934517221373694292873236614060219273128584588532356046598756473900427568252287542755618190676989357754217913713472664460362088075091761294796617140799246371025998597879020565313872956999438136025348371666082947102146389532411816904701082136679262244566788839081263268278366355956278444070338916831277049488225834389931417931203141038705553065437481344043946712957236565427479348387307142384294247183785380667277483754854370955367298143819070805085199102954223592703629947007735254133685279093222759845707311635669608977739154621)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [36750364191115850884258,3451282942601129187787672350461590641528043041794382548492895054832830,719028062573375083928394367133260500267768674905585948002505024609111393584783224596548916420274951890173,6277847121325931536581522577428063880430324856299807745279,282920816586834129792607489,305893801954967176964023556,24015472386006087626070777938879751,4314012765931431606549528526270609358558990556312542990972476220548361,127329866336244484874250830743925672717850989450074329510592229620816233382871507716187408,253907698650631608804507435111357588754,309521760077504773130822935,307100218098457712105694524,6277847121325931536581522577428063882053638334786248287703,6277847121327403418434391360304587056710137005144372323804,421299188678000105966500721748279229709594273295729142488491795950,1043088755285667974452999768783518220368827041489347151809959696150819078881980871194945955327]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 19272787826840793162871114101900079815440641883823865082123831606412737277375432399295418350832136045154264800425506704353023044665307662080681437413846266506330253385008983450180597079179835418071744449532946749588839246589679766291725342994184623422965078457902941780575583849578460943191672563934080071638004534180949867286227996518459854635124700628972735768750635916300644223073112637684175806568208699523683713362485772407435890286480399927602547386582231340156409940181299621687792248794971919487613132318773338613394264671472430503090651937993951726165734700256119524945650426289543548788271725532593121749711394331509092270987960871062441397438165101591185047653940665698541183492445132369693054897904399644763157538130410287498435316015192062020464787986114788168124707126974160445619198930956691421391996450973952973624469401704071348714395023693706387466862227430828578659205015565026249438475779668216916026568167111304291445072926777862479653190289576113188377350641700333500198598756471240924092977710843501931721611368535531992918506741874858861877797446594273482930598915125285402605859099948151454562186204227037397391344129163546780666101934704359440534677395410923503035018301898231261213049048058212129548346646107376113284064831486267503173878288435742947022108590459123519231499706861523824720579042569554537521149801786710544625073455911169932206886811960337484889370585959834266525084533977115113124374381253515726031205143688107330052340444861002993731900675934172673747158818975568192407667299751362234911526060518442886374900282593037510496245576600602453653766753714075273233778908310961378556473190694496266118312970240932780953441800635346876582869900275509460419786822943631930416662037073507043268651939339889761990705984021283088486774725065601491611183670882829057261177516917155727162558458520932112860641859718214317411113134111663384078170003844961355390486934122509724843939608275912452387658344311850946902374287494241718504462459330761691866559953398889856016398783023019580352154648101298936854513463072543008452222269579349778394257875177950992052974247816137307788989112207788828280591518245302639930964844283291036173356277783513785187136331494322810689829099063774133349995800805273804340225615655921276357745426868887556206405387934495193896091877779317014698364463024525356584293787349176660024540286878471034661930477999948752159749982527831256012263098811723145361743736191569502270857496680762967269125071001936444962449721109007782198249585615209474434206607234985660051039540514953387391756164514280671955365428938509128865602481738001812706272548964871574575207878679102046194975472990589353016190177784150189758113097813729665963046629673457405552500526969157977037209994379603819165419077663680445323741407031037913571044379938391003191949835560106868944)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766338759927481877024111642752449203289385863503324694,34536232493510022735383,1012750781316712950465907510354089565038104,2416730997464690779610332046873,20771693319792293485995142724527645,11419370061872261482381831882782099897664841261,291386101481437293377365551,213351479175094277213506707967919957552,1393956765138023519500501265801823294072371,3070232750899231981198634165813,301058098604442270134249015,305893211515041630182516280,421300393930573157516915821687316888554316324128341531720493737532,84416120086082913803342902408424957502,170161387157184810844229626949640463936,2505873561363520493807497717313,2317700629729882789381658191426,766340221518463746185791449400585349685029457066108484,2466254644403037800103895967301,6277859094680414859843182641927462510608114236958603912776,301056475002731208518739530,1393966072005861599396469128630448390350412,165507466272093685407948612886228444755,37635807906653909362260,15091291392193662381574854285174358,20203726411631174452470423276562009,301056917940763958685017691,2466258271770792452151102482012,224887064042325242608330335,766338757474367235419981348001707222438812699732125281,277154422952948692408208216586257213029,224887064042340641677321831,6277847101230016392560487202829951723379480289069249767050,6277847101230016392560487933026445492482872731272290936825,2535607094258197599580035000314,43204778195978277726919076989583009789,170161387176995478250344712990541817854,1065631270401976494352978409149981670434134935652673535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1152807807188583349582783947141043538234416994679014080319456646760494318091307179109925570804113454635872437652671891278524433954591858308449994600738688709132835853132479112741488629815919260039494979331144849611131933931341642301098876131842342528181283572297686822115726031493213196664104801725562672652866584893469304317087688084734889277572003624036815880723488805869207992534934520779040258760297385490771925106104689400275526941218239204704726514184525964517318583199307735233479912931636905390439071443850948765811753866432426753279603112950684749313851742597456970219070662865513929726830441989388615400652409754799293719380122403755348531774807043153886163201280886732316257743968903401927150336525985849398035488797827489553040843500813555141423979975451437841219492531211341920783959963335408597448610625734699885710068065439545373411035816023998969212071674695941187679468271576746583566080030495467631551927529339832941825691064486654634147821943087862194209906694439616112293688815409751609303329692463190148571487020509849375598426904252375601005626262006475623715154079201190610805839190373353394342785530700665115491229752764427538431340668804676008515276515057816372948506937484263092179894465998395343585293195948513521135659793335004508398645770516208250292724433931141964289039985171881923996806921644911253880610174883389488146857747426527125837815032895930154671568041163386459131170035030601678148277878536191525474168114717573336117990697528181236338993918388800037432681740419608139015173452414238027625961889028378748653056633241718000745858217376169759519231751173590965927689728153220412912096427353298594251842408232703536427705541095010568461161266150177552282375498927908758495869453939618292754694718673902134655125825715876817138997639132846391805035327675361609334887263303484740092532667093245233891169789579897104351987392990399564065322433407515349847347912310760706254275145019625384924074542611981265822665004293332013149581805164590407922488889804711901212084459281513759209123209054219821309543445949855894436811393274223941686327422618315897489728452329984241861026716198062210894957857268525870267755992589045724815519779288416836941567545660182370765868487209491560260622897339292491964105602048566573644905094025283401000972022571934323970946343177839146984095198267923935774131578317802497966131485623509319023671363857245094643806052388383690273463230277044250862277811411793061537159881507822951407010928734278227929476278734480436316020826500366409281512270446277793798420892058811250434784624127455105007928777042118367696041174673777242730727099161710929994678747376094636214746063900250017827233746128974931668477121880542855224374774113554852229034627124676479123120965993911749404350194375640838710047009612397360043859235086310725313867128878166392003262727431047368299754374435900204367838280591640380365085105346845431312019593332316779618779812)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1043089252426719834859413989213096840283158871406436523966015069430706389114927151193042757665,1393966071681323238697856935923023118936103,20771653702081897495618819026921517,1393965406418169383378602374581101654779956,13203282623255930242783188037231662111939373114,5274020775876254605336801121708093,149556162187424823981973476970396985406,291386101679666080086042689,1393956766030548583309242237234164732340294,309522645683349901532932167,11419337386788614214197956812252551509120067659,20771653708127116889447347487844430,301056475146855192687618129,165507466272093685408236869652269836376,170161711725250025770551749560888010843,421299992196014211784659814510062072357624382021954766065909016672,4179285444236814191609665285259610430511128328950318925778498572036197,20771683422316459934362984196909159,20203548128917686153010368929933417,1393962083591657975272223380806298377201772,1012801296524317653968017120722227262466159,374781615018857289778669681,93546854973526232046416438246674167623661090744435,306088958913299934161457182590762227138602075736270601407699921054,20771653702081897009164084009838753,3451291181574698113892462533208059499877404760271732772459256627505319,2109674713858540388434470316200,2535602250437558969948562073769,2387031317591907744240822462636,2268133457476974442969879619760,127330048883912433061676213550060586769222939603843223113988109047783962289203698551662778,1742350739330183676772484214919250819459261,26861594224124881774783,6277847119135552555520700187291961351385281104229971667144,11419370059878419617507048166926647122424834249,20771693325836922584068288598059210,170161387127454900296982268486903310542,766340586894031006487031101176445018700643762316323024,1393966071681323238699628039599458780784852,6277847120231991059317112087257180946096064279599715789028,25962742190879372964783418978609381,170161873984532899022014758786952472813,170161387127454905317163062420592994550,15543196618579560330689790963784559493796973397165868703081428319850859672284294850824,15543196618579560330689790963784565485588444914340513241197355446971770173427104131340,16876945707096785960011804034148621,1393966071681293516047655404201999066802455,2535602258555027240652827568409,170161387127464577461103294264962263324,6277847119135150929768270653332395545834525715292771625274,1393966072005891309957411977757045969332615,51428123599955156684292398964728268220301336725064047500634517,20771653705711036353821947369171354,70000468031371541385321832674709388993120940966943076242006457356245728653536154979568339298255022521,15543226268593177952932870904356887120928228848468305755296657615453739992724508944878,28272963879486593349167238047368240302427002446646786872740132300434352635,93547211888909206597118431430272934947193731492351]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4054710536037218042706181168056088736080540437637415414555666298720559485412286570739597663063644548523806146733485904515462048758730878474907883151964180590372538617738377255454318051642946441691237974401292658965824937758579640160862254194487075418977976015602261954474634441010775180658074952376293498923777041878589009997348780896500598550830552678453548187478625228010383581611093542669086460096442571940095516816638600304020831045548534594883300774327764301414159511483427318989502922351531173870599108638880043626227024861948259149562670778986828308723994193588604809879453060013468154488251605371780399624213178107475055569225925144147988225589721722926850110376010497281030558208909665079959592840221869869585831453692895911695863106554867712551235942044449691813289087548710424666427532750017309474580830533793676008631386838009770535488313933505641636547513228977250183767051611456168087629389926922951068591034146617023143463922908214672585231578079110958473460056647702493603705059646604819749405486747553092602603110770723863031378457210447115219996566717599488602273084982609219552493669324891436672357799422167462752733527387545995868653056359651606287899546195280886406354845281881614448552992906803321805990930140297898038707723980578512132346909564972688969471419424118706498655891129343358360617728345693416060450047224112971473783391933579618080179516288203657213963730497844258933619761124951235915761988789769309727000957257188592929300543062599140607237126988316730613867390457635431050663496252496730921949242920157153480704102013898915904372005647054928027459216819042767252264196183366488907689989828519306908661000298630466718214930147638961953376606780760479042753374159138483509778427380551276129397542099578260073567989092185486295760459833062728033010542699394327265956051980255194150268171603581519463765743135302775588803835230480130648662946282410869095261970715616351831493688075392301027057099867180586310239466631982153912355667679236626128338542034026648055793114010913807333064330491099490436024196333789383698363143121995960229291950802026329997445649179396800502368095972430392118181688922829270170944403109007811845063067139023127016530767359867273615005387789532046499210399151355496812701367842296091643340992168273363855850966937334782387772117468605624849366933931017630173719402567458627567784786540057313075237545301090445231026301475447295286486896239361255998922514846166455545980084629716076336286104686229881344290811650885107212157363932806131005686658647583227156992842163593939166425802871211072280467800036754012998953265550214835454100111272997555385386761603218096300527716542603900382743496330238225073412142199466839911154200033921876847000328248501765925107134921688830111057229730058846773230990678542196361258152407350932180890577778119791937437569457097114319942411413314972631483700470335003563539649942746973303928582912473150565056915601129380875167569391908157370186369553202121018425696344909488711892874906384205804049195124621607466846728)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20203508522089981722430641713883842,20771653702081897009164079714872004,6277847119135150962438036982999056176135887148903304178373,375212404841863979090774544076723460273740577837252193758592412441,51428123599956254282402250010699827250302470414720732870126568,25151356629110853625134670737812457,28272909946426611094217934350434740227817212533153259779794937254847097855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 23999275546036970636488793799949258442791348179365248415742291401748583159755168056105599983748725570538970446708272183679717166283682592511530382449373861695886982269188788795861547196945583064905083293330717703033655324873058982366851631714447237863222391459396928175513324399111429144519569749116278961872023025215506541895218392980609425773645886253116704174460008247114096679416116269064326605377830571584671995866743126251553267398451411446473034421008347841411947293913543927964058004200661438891766099079843427918249107266598378004657137137562728972397455624906606870655887287448389373689306477509425980660414299211309253652200834910701759621008007416017928295232389608644495741595682291322212678117191155008223685476009416692328464527353875943955264911969322746442164781552503859888112333804812973321045362369278848383087789034749235803643859436610429401530652732889990708490575793012205870502575386859716341347910156178388996861602672561262803651376572680653300029388462118348175813127631635856465042758016625007021229230474060420998608527631134746649406943994990195141158231750123333993606133633446854034234600995291359763831508664288024387781927441831050183350601640374613307875876170661053673655352534516006118315603604892288832452053538228873838191372100910486757975913890150805056914692315013434304451574121140400721722853328703997160179202817871486077840689393623684896033101488062682425010305608869617414831833973156813006714674377327494353163640153317451919708674791253431464397111191024393052056706753474282082367653652023806915518594569722886928186256406791238376260908580207089081391396391624736519140985298821862912162504961641769345656796651886056858535782500523880845226382393525721292892365473905329516971556989314003691779023962384336193392847244600488753301380223189996092509086928385372663222289612954937793847624012550285407290869820041897406603640748751937249308104059306273520118072484139751184247248598809109138284913327838245713342612631467801736940845069239626508832215788093615733862970059029107694045584803124126803414995673709839059294859028088591021627278255859269842692527421053591195909394653223089404854617242952157365538356861463131697051513759145455598117067478260442874044026303929412502950592901032246348219655991336709150059258406183899445712880419430155157605837125313681743998879306827933268929112955361337150310165160433216700244300830107621369245175976625557712315411753273940573824295691282242622738279968259961212290390221426089326045535192336983812704244820382667768111699486820774920975427571081585235046618178525385353390707145484266819341793675645997755238708790161810187837898314295419330684102848593981565284360476142377492326463143281564976122184177931902309154289223118149648800607997177005786473189770758103169569223846643022272171922346920843649963355438673)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [91354825628431690690142161770384411806582801575050,224883521871146326923390311,123626803924127709396685814288387321200,1524613894542657845616575225729198439968113,36750364160313419181427,9991746650238243485061969802780788426531581300,3070196483124643542324197961077,696973397761173752458366480077894745861494,168830130345964014029154641981404392826,11329932922270741581255285182204738800974605692,3990493405925623929013524345226373793396120750935982999912152998653328,5149859979299810502137016731885657659345212192621754296522044078632339,20771713137711483451103717107772820,232139880982352813545139605,301056917940702366169640342,308311357527462354112818583,766340221518289518955390560057845156257615818664095128,305893211514971241574116761,766338758946249088288764224521244328580100123953900955,11419337390111684411658354710369690433632415132,20771653708127116943490523688938910,20771653708127116403054170357968287,1393962078885554504109532311084058767830432,20771693327044076849714678894243233,2525676975804292926360159858082,51427804813938046750243240525386918740979439503844303055891875,301056917670486388527410599,20771683422307752566704254169951656,11419370061872261422967964290303653999776968105,51428270755453713058491056901325884931671989290658353281674701,20771653708120770632952652003880403,6277865080988801877382032923409130716835395139661684714968,20771713132869433790049734685961703,231612340956609287999563622176578498436552088824622565671767249544882032651766,1043089252426593858494630219763894378324265239993024128929270812380346911062389635214637706751]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 89736890152940895554203370103421787822204385906983282746965308796168584723597368700487640185588429846411182730576640276815959169603641142233294710636720880924391109127564909575117818243963669809509289536876345007119632388908480615234324509213052882800460097707929124068703997441219103697556278869372809766313231104184012904304398207617973827293251894247276612748103762052035400981450181887234639703558721344729083948585452923163867464545439972066709994516749637960693213494224187330517000705208349491285622268956802326294670992359501196474021021810749196954122537281303078979789157952995725807089435442960703767485352062103544350423159168446842201170999366921623323546149605297850249121401936534632603379326512310091838266432636219632876803827812907800688910204636628307526377932380015749012086774586686406061069790882088002854525759749377028490037650498044086548662319684537872684261545067422070324427632629841451762085835608315589162562320687318215727806087971430441020197086532148938032786105197206480858374445004383212307850863097727567428521072714333301724006162131099646810613956789989878608495621772751230877897425097252800524422009568191077654397749587152426668959344211631839149205337731728686870206718976357421753005433451322949103881768819661506623564935829389081330760288583981354000719768001445247824817807107678276240861717245072432224666610896183399902498095014441369233717300623027706174825123581963168167002330344504139539719289877980910836933808012787995551427453771907877622103733536520060315041958758755173764394437687281447942887878280709042870462402612308111894159177619030967794974490763339601538867722611646988726351513502997871547430505403424099203821386951734837933867322463074695673377110917296369029834737848599074329510827427885851558425094854119104053571722104940272446985795267844822256689778083021978728917828074949582907330883727587389849254050416636023339891487069914238151468227985843325867727593420406119412885788838542400143222360473632965551660254606616586677216416561006155267625571275823473080320696442701863429957968799322460706036501073569709652714028117261556964128108949254184687033480761122992705094583162168332320021081393510306460121373021254902926299633927124624784575557415589563280654127021389537852547875075980848677271499574517103529016425373430533198050199769841645477860888249336370881070060107985045744200410156532490343680806401280443729905090790852242441573515747881342654660621937501856042958636465814407452134082073446793558970179408136888017881504049358858806687910212173618339193810791037256341520582862776537970577721773192280541813211700221948173694066187026068143768805240341599239215085579461843179219745940955067438275655274166441465067752871264732907914894482320229796296857566657226773132328766464164120391870298533485566123686712091918988236789847749026865267773903469846060576218817126833450926043887252145934870154158132455650159242147233173174589648986230015358385987291503834412463480673335667633348475921442)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [766338757474367235419981348001701319480709112675610121,766338757474367235419981348001701319480709112675610125,11151712112845908795969855624776571666208468781,162183097941019295238760710808203505527,295011108070923909943046008,93547211605757719167478188261467353136313031110574,3451282949833306694104010340602001747518131363153635371534628917522417,93547211605757719167478188254531341335801220739058,343793215716842577879468831232927259693110586556652145713243730030241157918716,2727415740224715431769430101950656873380659416817613834427575227142996063446609919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1041516622700675465443450251508129792294969188112727267848210250929330660924424004969976730278276597914113103656045865336790597305756486569136327292570050335695882639074565228726688955773012480212902461839731997848648051584883914730448467818304546147042039250652907929256944747721642773283798254922347624244234392336407792964349885322219857466188268872300245635529285991035338666352786207960314583148779906924030971178636780229350294540453489721323586542403428633430248960386611643699445798620939906782581856752149134514382252863828687408496033454253695992757283178059573737192632033505092569788966073312792409441429668951490977287199003688499411122425822534899280301814826827534823076027395583299722464497167831604767031488369569127657119318545036848045030693265344529681493352710568569986534029309058603881404563161740880435399515380811441088791956362751335779566916220787218283132647743014634833129349100905455379921000465561510619709282627832702037508502806989687683647993358643937067304084844061006346409718095520651502723999813461700481512321427136049140401291778946537391097788851954662507557390711751001561700347546514729633016354951206256368894003244672757167468409911065041886856388908492041256421621727435228680498275235328686469443532837875949880518655887310205452236689568501298778750492796260429293112971858217525539145224946625754218381218098391359394967156430888618938192001872096461337794532438293920514019924137420791725794700061092382330382230217703652334221757077385358813351884862442472340271911758825868126966266792408707687948239789981864434239420380312385875887807264555710073765723146450023321135091667770350850325740559417521780242712746723717338042152474597721635890854961825123867709361377863005711633762032077163631281157194515635090348048015924877112013179481689327799880436392479352115706939883497903564116368242075957855983849189955681003430762938621632008596224651366111077797766815089984204334852830967391359835972742924077425192509528282823468528998147307976308465823762820664000726627358085523565316156428582902512857441507104835695670221798350012416066006793212331790620031547754748298550352223062493289426413874830106926495400300747983781019111358976055995297694418897413232609713230685906032409833530365305837701864838579040168949404843750399689155818340612893211840986739339550337614141570937947381727521490888025358549096564680467508786124860404430180526369427731337612063254422055234543447962906532916403066963635573841769735037693337858532421944771924678664271243593061817410139175190535290408171160991152033043071209243289274102202670812495284402502778790522230363431252242361464510183569450328363585409220164017844045161987605933149836726984701914463832159146246273399939999834668393202841488933548650403211330553710990755290369655772864806303096454975882387715384033502492055746144769499642906327001)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93547211605757719167478188254531251226422056595720,93547390322060814052875041381809641827188872229350,5688450011762996842052580449499343192757057580937578147072723180325355580291832084803609357670806513865404908,22342589628893111300322124270883437946753669595401800401052938241552461662453480043003,51428000985347573665215651601919544783913077590483344310022655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5835704129265669786703487520078169177342159840121104499321708332276257445052097474883719859593287154177357424140409685949190123795839965109192893717112604237784882707736312514927867562323478811116182097213061526603729394004922751504037208456765326726743848555438741436076815354166803067771976587840311220469302088689361936722291456670295018283787824288245009743776189058118415327468327318709959682400299683291673544690165051321918593980153928178719675384986304804090780702197867487902094973629285542515047246466681825994394506342003023489538307068725920810056240717607980360610223100456304365598203883678179859839457970731550244502426665977969277860975317023844269814162910161975605862502763122377517782574645299787986535256354856576173082079499608182369257676266610232442831121270817486511257991927190309066830871410394161146709189031940813611924663477239123905752552217342394890653860936117336262441665911072508083389530122587089426811037359343379226169158783411366051114364565111592406948417406601512513335342978019043243646106832014244200762453850235701187687584940788569422299356593808895338558065522530684738305202825027882711447238035474686280247308135310511023690723863369817211177621311485022266761086256741470123942320962828901746773283984707913768323877727543020613358450354756769486131604985927109680195927214402239569969736602048178982082795427878542069379132382276129655891051341447864717458097431966996020395854700614914444597909212779257182109878313699467466501891208951603200295605636244008446165279417511139426717515931583017245758337990892761254816021673343447227246433636169946762513502996433822259113212621811057352477677144691684865192399326286690529714199681496802958569208258520466225675335074785140022526643555209347940058053314744297601946412608010956785833085051128780836807771022735785821562144225357113968985777328934560276501548119811309139620507004992112422942105608620938318659281735180597939696416788491834382991456584406565073032396509666343561397890920036644547861890216505764208602537847875154794663625939758991871242458697845172497738718268868496972169250911579178562462660470261702663301744364026003339634127844797259942339278447759945657755928686658400522988487634072861995771461148014053726600689194477344269120198147099841726228791613825028200578609973648408312006041922350802581097710625056610783572944406327364245509546668196027461454538348293552262001296947607960401682480273406499083118140697010979343874643912975239747227104894169803677323989640022174136852326924726141244812551163971710541461215667551252839687055468157422783656340298205023383952771049533169283319926453407942875104046856827100998571053912727028828411075112119384511490722766094227280902150967574073860635237174609023234018490977917)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11419337354218471578061302277164459378225361512]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 105 s17 12800 (Replay.Compact.unpack 105 12800 936435206142540280016779908952460426949867566724578447856051938201801227901697922361851062771197605846663242621869302477092611785902242165862258797030873978425860148589577741349875454111429439722597861696964165394930025754280166321946502065576804232521363397057118399157237257159385909146924003544038768754588032120476116532168535824189466265889273028718663964551299598978583518866129673504915163726277391701511421076200267383670572823943848223267718660589623732959799757271685067183435104573214294594946651229227275332836997059222452376816322631564951204)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728206702009752406918969627711568336799307053462975443464355840 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12904
  rw [show get s18 12904 = 116696714934482728206702009752406918969627711568336799307053462975443464355840 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728206702009752406918969627711568336799307053462975443464355840 : Nat).testBit i → i=29 ∨ i=41 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=186 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728206702009752406918969627711568336799307053462975443464355840 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728206702009752406918969627711568336799307053462975443464355840 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728206702009752406918969627711568336799307053462975443464355840 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=186 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
