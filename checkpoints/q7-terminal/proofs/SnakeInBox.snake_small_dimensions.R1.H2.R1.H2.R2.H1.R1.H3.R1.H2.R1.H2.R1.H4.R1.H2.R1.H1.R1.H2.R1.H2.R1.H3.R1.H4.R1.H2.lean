import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417992845) (leaf 88520417992841)))) (.fork (.fork (leaf 97316511015049) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 45631141994499))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108257235091) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 31337759301641) (leaf 48932092846103)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 88520954912905)))) (.fork (.fork (leaf 119307280490633) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (.fork (leaf 50029725442067) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51129505521685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 34636831121431) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122606218043535) (leaf 122608365592727)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))))) (.fork (.fork (.fork (leaf 53328528793629) (leaf 53328528793617)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677861009) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 55528894275619) (.fork (leaf 29140078370853) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 125905424130211) (leaf 125905692565667))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (leaf 56628540153895) (leaf 56628540203047)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 6715398561535624495238))) (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 31339370061861) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 32438613270563) (leaf 58826892337187)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645))))) (.fork (.fork (.fork (leaf 130304007577771) (leaf 130303739125925)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 130304007577765)))) (.fork (.fork (leaf 130304812884133) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 34637904994347))) (.fork (.fork (leaf 61026184060971) (leaf 61026049810471)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))))) (.fork (.fork (.fork (leaf 97318524510351) (leaf 96218744414351)) (.fork (leaf 131403384971407) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688745))) (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 132504104607917)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707))))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 31339638579221)))) (.fork (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (leaf 94300641436780481776779288)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 9150418326558640242840)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))) (.fork (.fork (.fork (leaf 103916399648923) (leaf 103916399583387)) (.fork (leaf 138001394393259) (.fork (leaf 138001394393243) (leaf 105015911211163)))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 106115557187757) (leaf 139101174472891)))) (.fork (.fork (leaf 9298010295745849426076) (leaf 1564735)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371806279240076607646) (leaf 1581121)))))) (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744817)) (.fork (leaf 141300197744801) (.fork (leaf 141300197728441) (leaf 141300197728433)))) (.fork (.fork (leaf 141300197728417) (leaf 141300197695665)) (.fork (leaf 141300197695649) (.fork (leaf 141300197630113) (leaf 7121298999747529801888))))) (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (.fork (leaf 198) (leaf 5302198343))))) (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (.fork (leaf 202) (leaf 6107537483)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7181393995) (leaf 6107521035)) (.fork (leaf 7181262859) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 130306155323595)))))) (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62127843418185)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855446076609906933904) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 51133264076869) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411)))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245001371)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 122610245099679)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 1859683)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100056611))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606166782115))))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 130307497681061) (.fork (leaf 134706081112293) (leaf 130307766132933)))))) (.fork (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482311)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 108203214782563847118798886)))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 127008828350631)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579047833768) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 129207851638955)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 1974385)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856946225) (leaf 62129856913489))) (.fork (.fork (leaf 70926084202545) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419314385)))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))) (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))) (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 134706483732693) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315)))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (leaf 69826975096895))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358887647)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141303956250817) (.fork (leaf 9482770506747171700960) (leaf 3162371))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (.fork (leaf 3244301) (leaf 3408145))))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3490067) (leaf 3277077)))) (.fork (.fork (leaf 3326229) (leaf 3211543)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3375385)))))) (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3490077))))) (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (.fork (leaf 3473695) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (leaf 3178789)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3326247)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3522861) (leaf 3457327)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183)))))) (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3326265) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))) (.fork (.fork (leaf 3342661) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3277139))))) (.fork (.fork (.fork (leaf 3342675) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3277145)))) (.fork (.fork (leaf 3342681) (leaf 3359067)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3309923))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3408231)))) (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))) (.fork (.fork (leaf 3359091) (leaf 3424627)) (.fork (leaf 3539315) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (leaf 3506559) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1105931)))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10469212167)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 647175)))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 15033171975)))))) (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (.fork (leaf 85772107743256) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 94568469331996))) (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (.fork (leaf 10469629980) (leaf 13892812828))))) (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 92369580261406)))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (.fork (leaf 102265185058846) (leaf 10603847710)))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 102265856147496))))) (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 102266124582956) (leaf 11543371820)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 13892960302))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 102266795671606)))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 12482895930)) (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 125359358771296) (.fork (leaf 136354475212896) (leaf 136354743648356)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 3, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 24, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 60] (by decide)),⟨(m.upC 28 1 [29, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 15, 63] (by decide)),⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 57] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.upC 62 0 [58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 40 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 43 5 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [2952957952,5100441601,5100638210,9395605507,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81367350284302,151736094461967,81369497767952,151742536912913,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,182524567982112,59379802542113,332092513292322,340888606314531,464033908625444,340889143185445,464034445496358,393666775060519,464035519238184,85771840229417,94567933251626,94568470122539,367281180872748,376077273894957,499222576205870,376077810765871,21208797232,23356280881,27651248178,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,195732667797566,230921334984767,230917037920320,459649822396481,442056560644163,477244156055620,512428528144453,459649820430406,512430675628103,512426378563656,24430153801,28725579850,24427991115,28722958412,398961164933269543421546574,55572861007,58794086480,63089053777,55033827410,58794152019,63089512532,63086891093,34536232497912903700567,204529834561624,169343313154137,239718501879898,459650896138331,521224621297756,459650894303325,486039175204958,521223547293791,450852653797472,521227842523233,486039173369954,521223545458787,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,408630210234900743977504884,32174977212080062009461,195736426352758,208931102888055,195736424386680,208930563919993,477245766996090,490440443531387,543217001664636,477245765030013,490439906529406,472846644777087,490439904563328,208932176760961,204533591281794,208931637792899,490441517404292,486042933760133,486042931925126,490440978436231,481642737930376,427975384820241810414702729,230925093933194,244119770468491,230925091967116,512434434576525,525629111111822,512434432610447,525628574109840,508035312357521,525628572143762,239722258862227,244120305373332,525630184984725,552018464051350,521231599505559,516831405510808,31947657369,33021399194,31410196635,31409672348,31408623773,33021464734,31947067551,31946543264,31945494689,33020809378,33020285091,33019236516,26576785573,22281818278,3664450022650534889795930886311,66311590056,67385331881,65774129322,65773605035,65772556460,67385397421,66311000238,66310475951,66309427376,67384742065,67384217778,67383169203,60941766836,60940718261,56645750966,302267762492004626020765879,274910391472312,266113224183993,266113223659706,266113222611131,274909317206204,274909316681917,274909315633342,257312835670207,257312834621632,257308539654337,547622564827330,547622564303043,538822176313540,279308438048965,266113761120454,266113760596167,266113759547592,279307900653769,279307900129482,279307899080907,261711418069196,261707123101901,560817778692302,547623101763791,547623101239504,560817241297105,560817240772818,279309511921875,274910928015572,274910927491285,274910926442710,279308974526679,279308974002392,279308972953817,270508584964314,270504289997019,556420267086044,560818315170013,560818313597150,552017925607647,552013630640352,379611858025047785011482850,3723878398533908715133967536356,33649887875507965694182,33945864616760112255209,33946116849130403926252,374793864665728548109258992,295012731564574974149791986,2525699939344351588941450088692,27451673835331179581687,3367337155829698736959615799544,30506011840789485172599468301488377,311907879299243541086212347,23909610725211147211004,2416152830,4026765568,6174249217,10469216514,36780085508,38390698246,40538181896,44833149194,3490025740,4026896654,7248122128,11543089426,37853958420,38390829334,41612054808,45907022106,120960507810075,129756600832284,116561923903773,116561923379486,129757137703199,120959970414880,120959969890593,411265404080418,411265403556131,391704363136410020340699428,391706724319651455163306277,31289353326164871090470,33650536567599693697319,33650680682787769553192,394124871286943072905269545,33945864629959086248234,191337842970923,200133935993132,186939257491757,472847183614254,481643276636463,468448598135088,472846644646193,481642737668402,226526510551347,235322603573556,222127925072181,235322064605494,508035851194679,516831944216888,503637265715513,508035312226618,2525699939344351588937154498875,101210296637,110874169662,37635807919851809476928,2079965361398734984301899256130,111947714883,110337102148,102820909381,111947911494,102821105991,110876397896,1399406601705811616492400286812954677154125,20203726429766389912307142815322451,295012141304800008190693716,114094936405,4209126706414113260082641113430,28558900489821163078034899138744663,25475964284228668315065503156441434,461828554846805744978694492,473913975381508598435877213,494455678061052546466845023,2297839181240535331792960917856,24339961177119318538449310005236066,3644784427818549221701916823907,302263925118842132289786212,22068380863841420033864592079065445,2367220645020199975997378335078,295012731600610359648588136,2169130895921137032381904654697,2060145022143449308805405741418,2139382855178826834701491671403,2476177510334592010144664064364,113021456749,82956423534,116241895791,1911609144309427916660282003825,102822875506,1911609144309409902263651832180,1911609144309572047243131523445,1911606725867492890238977347958,1911606725867474862646328332663,3050424500902124420003460845946,2337464144601039569515252420987,301056917940763964056211840,24989077512599129068293972283920769,2416744296976998214624686018947,251485055297462513474867590,696978715322273208257674721511243397075337,85080409585215455019622469322819801485,5709682305685905030576451060872606052309701006,291385511383846930658562448,36750364204313750999442,295010370147117758516138388,85080409585223917500413821525277938069,278084965896596592349352343,2139382853850643246995357667736,2387025268239992790898769662362,3268312835528038054057002471836,126291426936989628764777006963582243231,111410909600,84567364001,116242747811,30830500685095895032031022117589413,2416750342639168027681126224294,102286266791,113023685032,102284235177,110874038698,101210362283,301057360662582140735721901,30550979072081988686256,30551231273664879989171,233350577779496884898763188,113021522357,1862087914042038434918423728567,66464969889521584183671066191439466939,83086161844304760700203810415336296894,478750269027835068952154559,484784271504135513069195713,3723878398533872666537954611650,102285480388,696981374102783342633197795423551758406086,3819501137640591816,3070237586602510439716137669065,101211738571,3773396000105323967912179667404,2198811231504886504404969624014,113022505423,3783299521305122794240196153809,233347625940132953938498003,2466236504464184582819367490007,470287788290532664729211353,105505984986,470277161668759962972721627,67797605706495997883648211980384342495,301058836672367999631790560,3070244840157428127491185906145,102283776482,680645826161727554313344698854611398824420,233350873089307347243700710,85080896402656397139494066357909393898,105505788395,3723877189608053071708579172845,102823268846,461828407236833154376339952,3763492480381354750471275680243,10304702164991478401066422056653300,111948763637,94768894454,301056475002715806500065784,84411008364206417289128929221346529786,10304702166201142054406405964435966,3050424501049752422387882791423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 51101416197265490840944062925505449113397160590358392673771733350264636797700936201523970365427778197713888577463621035632079037670579985973105269797669942692149051434593998993783974752770521535831355560751534341501777070347550863506948930438315789745588643973994551909490670840685787263368345345568695150906841083587688746637955362217973795972117888315824253309972276913436081715851641450348604185735574532513286504844996267994981972689119462494052860541889561697496022517406177358277203859922656391735402482245329016542760152131947655935574991736052286163658263913432612633972494103993093539725752396908965979163921974052429926267337397928687196678905102858816450844981130538405552054090315473688134536146625745452133712264529148800181379659966642725813358378895941687174284279917426807241739770483395505092764310214959305671877994525838548122196783337098666948789882963846474161906902731148599819673055406469126745794962230851312540418698995325376675516308301927993316200829927410673525368378991740295272969933873328067492121728300153376635810461916828203542620130473253163985582631662646329029025817604595244189064226704151038877048858841449907731166539852684861563732570274895145432068001290401931716230035189992239004609141846530019922943206537240545056646190750699753172011326588395609301939955306620044857317091175207716492769644256866372613875165104238818423437549315753702164853851113847116744589321918961204776404360607918910903574384790921425756686626363261959130293892748296539142054799132969383392149271370026510894842769813484224178170825619156048752560166125648063612319749761740981048802120495757051818871182604123931915985769552807184058206119393774596156253357275217225816659469270202501612558814608691299565097859269246363282494741609961115386621978382872059154270604846459725505475057120255850378883985167912035188513104958095353350379081198682222762759810685516880100307418251709516578192425868868358099946011375485251200396434119995497300172428234115063984973577106465090561476318555345085558514587703000144931913459409310897301127903670863844894211170354765173370983904923670675326229121674962856185451691729627724000062044018337945260125111470262452076046999047867527653313539559963681501065714285650289756064601541819953103847223574086080491472442415294449090451201221375783891595985846388138873988325172992617079882796910946793577187585463310522032509459118610601987334695507239566007982360221214816959330990222721902720512060326016372190464188477993594942952506998765359050913025902952047870245979115736094090004894673144143964653724768780071364042095838308278867537660227811891019899358169850985446907763588884576585166595907224800326440961369992887531795771002252780405252628466294802311787573789332188691945979862882506767295439083196893905431521190404705825100815423851316605378214485727488640248861266847137607849990198705481537539653648981230838056305982517757567440630910144924884496130428530389973039418020931185136562613926624395388588210744730005998602834505672155043147378704682510067910577850760465453880815807802868397181872894229392695621339008608471006621222164912336687015276182922297269656666791945740004236276562582166855756247432302473523780940075938286900881291353416683659811489795069272501514174952305403120507477039418032997267692334127401902520183690939582796292511557813504472743996361325104297292854899889762092026116270540743834876347098675355425592923641853561912809959454962353973482529752010600590210550299536366671812060914431558276452296308639806757240912734735489563835710488436087131323301483974926955848299169019092947335781386782315108114901978208665491081436311076958478688304051332276346312411544259265077767023381094300085653679329700415784905748864631832272020830821130078527892277304910910315799822910724595054469545556564698534652881407179119630759659821394766437684650708886918719148102725963238156432827350381985705394235929054340776827657079673431079863034597002475136519479108531129546663300721073051010752445220596432222757284473600649606595540255420978030407333860933444892327287720967527746324238129262567323043550541644522883846865983303922478195303827573786873572572216140546693118545332257782564066572464747083258654835149131588508726505511095106574580931078809985520460420464794415289115418305329324152142260728115476816408689522467455781404388370535686302728569487362)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102286004737,3773395998924588214412358717954,37192671763905632932356,111950074373,4129922732009881355041239863814,102284038664,3773381483992414502928971338249,3783299521305122734857978089995,301056916859772481680839180,3525797111177821447951515521553,4169529558678970041954773570067,9817300338970708342938067867996695,114095002136,102820712986,2941500292524776632087035253277,102820975135,203122561411852428332896800,284125610047548079492993570,3723878399419406515654096589347,10385831768338971542009828030419493,1881880445346907620353327534630,101211345447,2139382855178826834700954800680,34536232493505190302252,297430878405763610013012525,3050428136091370625695795515950,3773381483992360453135567819311,24339961177118580650671964993720880,10304078169458791172989369094705713,1822452069906183584195434549810,1733320387077744297390018794035,114094805556,101209903669,3763492480381408740881655829046,3733781915305984538622387294775,555392668548685884668290331002590109766203,24339961175909654795021939850646078,23204007592449161808782309384983104,25475914766626949163754738743677506,101212262979,25151356598886822673028004585443908,3070237586602492414317411734086,29856974740725743986936139547644487,3793203039553154298817187156552,251485055297462513474933323,3723878398533908730519077163597,30830530399284500837764638853993038,5397395638355251557166957296275062692178432591,25151356598886822673028006196384336,2357267558304590876233798455889,308312391481982579375968851,4120019211105230444888229417556,301058836456188620449813078,70456386216624323759461067773664432730,30506011840789780536712606355067483,23041728506159402222755218484400732,111946928733,372358007887384040822149727,115170382437,461828554846790351815905895,3367340786149004507199608328808,3050356800613450062417428124265,3050356800613450082208637424234,59818018515166774244110451217749119598,24339961177118580614623374885818991,30992789678531565930422283925426800,23041411585044945912668983036088945,287752387290192786956325493,30992789678531565876414272769593975,30830530399284500837729454481379960,30830520495764186554687255288386169,116242420355,1938453072505124126963317885601132298506885,30506011840789780536677421177148039,479948568225676996370371209,3050483746679072892039956402828,70452816175774495827795735522111001231,24989077512599129068293976579412624,479958604479581744309408402,400169500385016218778800787,70457359891139638563532955323616924310,115168023195,3050424501049680358194627777273,696982703006230821012279327862065770959614,30830520495764186410572067213316864,116242682627,11463802741638542394140610784335156954091131652,85080734143412216007620653001469498118,3080135061992547499192057729799,3773381483992360453135567295241,1219709593801822064877498417581076025873172,3060338910847023991884305273621,25475914766627096899847914417197851,25475964356764217491943257934304028,1938453072505124126963317885607733932200733,696982703574227489305465605738508566008608,30830530399284500837764636974945058,461828407164757958756635431,301058836672297609680687912,30506011848043778176258149627237161,3783299521304960605267365434155,101209510700,25151445798269497118827035401425732,137590757386606298822949142617289691991,114097165144,29856974740725743986936139279012698,2297850061572911867856532837211,115168154460,253228318989209752806616308309103350627,4129879201086446822857483096933,233350430241601706659713912,1257898213499594034883698889676,195868859424670205243167693,27585315141253940271372237661836239,93911472059502939130540606716060242393944794239968,1704653166333768247505191552462526690144880396893059469114763466299039911642797040,5076170049203146976512262993225326321682979893875973985276,83569998716608833145590284179972268427887012722861522257875967]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 150007001232542624958708613756541801084982042081488325154740198208963400538112373305602069691944930979141892602513632169955066641192414507727652162124710547821198180309995698916113419300711420685457009520038737011458558816465892536935696367595176706726731916072358249624052527730183978437585373172234393250247247884156486359559517630837750142469340720818986958705077112617989839012271818486409331940858539825807504513891029958150331495349712842155657365324182245501902998617171032250445262822144701015128204028953846367349057990102766876947789025420998399478579115268145019336896407654419873945129456585046723440044004123328124341315929856502207599541769932067479881134311197668331435714509647961740161604697821587073862514662717249457689175618647640431235715448004124526853482429611874452011724744752551211034300687585003534435034382399160857435422173193174994812874389737947786474294881514716232339511883014227892305338975915084119333627615916899324972970860277105170743531106417006663015623151033916611122502346485776140591341907890735974924621512429622007251165871487889607234564680943022814153930580506992914430778414958392590189982956363376738738804297517611378861959623455948227551069021013761338583525335788404682312960137702078836713325464688594009175267965290466415222672294545774756003928688926354003370091466834553553627991366528758694151688366116468877409143663926457477746924933094907625017984042865443178928768413960843264912487696684949290910212992321560579617582464932507284121653196726366301636079363669709976499232172421311200685701978141853891494026067406936232776244235094509461700798344421818039982130424974758483980441038409395724425243375272969762006207860534870435477118197544381770494746492596384684704089804222905714636992874719186057931463440596425235427993122687985374389726657250686691082980234416308523078910883823003026321358735911194750664672943091339704583405746224579451103856006502260971802319786937305828582520727412478036458893864987917587798307906962132249915130587552927782272827956246183292334212623478707241602121649572858208099338985343171161079212123226244148776990953801193088607710491032422711416140428772594033940474191648782114935478359490869367725715663451836031771810488956695484301405094370652866807945915551687834861164212427370468760230000672332112246356014094371450710350217781863906394518289276903055634499246709946851985365628315532277477675024698234091711063262792694871363812173795413618048635401176128838523106201098625720752777835952665793109579837412634614749570126423757109744726974995595530830476028849826856703007467292144167815738060073195265463101047117931687535345601362938914505544711547896165217495548799182142292395817750880073844474117554457744387455235693406758941858703797392809799876001640140754735391009928138106121575078321465873903601490760422745825663077673507991165079538737484749269994661899930720943621194113557205044876484863030287728596493859593829870973400351524313606662874058496393214926303594950668001012407136442731545731012508420011509962442491576914995070230134188509221818566715354591490466653606297179980099892807432241414871510786687655911426218538441282312204831842658404027972620313524427493568480880653671406986303368744286740224896101310841912938672256418032322379278323630)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3723878398533908723922275439676,3723878398533908688737902826559,116242879552,459410555597551108461859919,3763492480676610742045980365910,3060299007143878265344639767647,82955506785,84566512739,3783299521305122734856098255973,28558900509164714133691705498047595,3783299521305122776637540635758,3783299521305122741453168022664,102283252873,3773352469772257303686535320714,3773352469772257303688145933451,460609887939227939716797627,115169989820,3773381488715303467134850045118,84567299264,3119749143249625618192473396417,379621450313938518376617154,1399389983110173623630924344892968859768003,696981374102783336583550534367036677166276,3733773447659456241663342318791,25475914764209097614608468057953481,24015403004544226548948421135439050,23041728506161468258095874416710859,85080734083956028483959120700346537168,3060318349957280364977865233617,3367345621852282965716307154130,28883270503974387380156560709915861,301058541308290038167606487,3763492480381408725488492254424,3763492480381300654490599134426,280497946928776285615527131,111947453660,162184964378319173067663356096038966493,113021064414,3763492480381408776077034001631,33650104151658132509922,2476177510334501825987165656291,3723878398533818651929728488678,114094019815,113020540136,110873253097,241814238730091270764696810,109799773419,24339961177119318538449306784011501,461828554846790343225611502,249922448552422044946299815446302037234,4169663750920776907672069608693,24015403004543193405155310282773750,3723878399419406482655862363383,372366714822651027402134776,4209129124560900398920001328377,3793181271361012626553895589114,29856974740725743914863152077509883,5397335743342004957008384139956039195459458301,356648170878889568489379073,571731539559820266956078559138598772413698,2387025268239722568324058223876,3819512132756870405,34831632655246777521415,3050424501049698372594478257418,696981373615926283982748220930853237167372,111949288717,2416744296976998197031158060302,454574557099129818909021457,3733767407458171298338078070034,680645824944624516937202231289189549872414,301057360662648111433389343,10385851611652834860714722671236390,489630011036498777707058473,3723878399124258614864468776236,3783299521305122770042350179629,70456386216624325530816945786311742769,9317956058027188911068416241286539404453251273538647954741,32470161148251430589751,454574999821002989960435002,379620269776376397172643132,33649959941898096776510,275668146031837441188992320,3783299521304906568672933287233,696981374102783361978372380764608531010883,116241962309,3763492480381354750475570648390,114096772423,696981374021574484519590694426090201552207,23909826915584906827089,29856974733472189105270564448539986,30507002266568192810809319411684692,33649779844097590302038,36601258895891119215960,26861378024972473800026,23909718829193849738588,34684040540910610683230,33059484033738884519264,20122527447360128641001240997893476,288967363785980987213878630,3773371812585659403318149387623,2476113429001218344082526770536,3793203041324257920268679124329,23909772878986988361066,32321614270791040505196,3783299521305050712447506158957,696981373615698460698393135481845781009775,3763492480381300700669818606960,696982703574187872805471228394173193688433,224887063754246604966532467,224887063195659512342091124,295009779797257605867541877,34240472037204135482745,102822352251,270826244341085788651361660,3773395996563116707419159270781,3763492480676610709047746139518,3070293210325411401241468671360,2139403409131531717223161402753,459410703171527897864082819,295012731564574974148908421,3723878398533872701722326570374,680637185043761743939122031412482794526087,30506011840789780536690616122512776,4129922732009881355036944897418,3723878399419406515654096590219,252571493783271832245303238704474363278,270826835159379685299525008,1911606726310358863196350616978,304684728561435138729612691,3783299521305122770040470345108,6302367043769831216138989515240085719414791338590570452373,208706970219438945517326738501703472534,28558900523671824005096054224491927,769326433623902865610824369348581599390193470452438424,769333741132116752019365033346653869070911586059326873,6302382013201020692849483063404792620382912833108265571738,769328625876309858645909068167261087507354197226591643,6302382013201020692845492864289698625093398461243744490908,6302340108660476702634239609515776756808886772183663809949,769331915280909800077944716200007473852230779956532638,769334107533365796432322021727256548276760263855347103,769324972122243753977967234032254891028873702088021408,769328625876309861304933076176152379397714466605536673,769322779825208054602607592780428244626758781535688098,6302343099623354460201323042736332717739498645385377387939,6302367044866180489714734891908631941320492688184161506724,769333741132116752021068864721098286170738446483232165,769322779200710956488963884104781604227230186860090790,6302310171625554707837431084486304652623714004765310096807,6302343099623131398290201242644253264992166796285894628778,6302367043769831216152282687881452593766146003938972439980,3763492480381408751883483223470,30108185147923100734895,32173968282603196323248,32174472685761461818801,34535655966782998517170,33945288098829181195699,26861594246142497985972,34535439789602838222261,34535655962384952006070,31584104809011551475127,29517529023204852635064,29517817253581004346809,25385530408289024742842,30107896891158669956539,31584104822205691008444,355432160788891122726409661,360275537912893099765470654,340930363831959589640279487,340930363327552033328272832,360275538129070279925765569,336094069753274360757032386,336094070185633119124133315,319167042423477278177629636,319167042423459685991585221,355439244338615427194230214,355439244482743809409619399,423138205676134613663028680,51628990873447925517289312187380908626283244197043405126800842,285340291935918021595534795,308303831273901293110203852,233350725623694065024931277,253902021312832249476519374,324003336069786156507731407,454574999821002981101966800,379621450313938522672109009,374785746963422407639733714,1257898213499540007081870235091,1198400920284492276967687263700,1257898213499503969488221246933,1267801729533547841065361479126,1257819624170995367112986006999,3763491271455336935668464653784,3723878398533908715125376587225,3763492480381408787059264886234,3763491271455481050856539723227,3723878398533872686328894494172,3723878398533908730530352502237,3109856503562975099229216085470,30911660032861337989466484223645151,35049271596843900279592537636476384,67796956609947007405797159546214553057,696981374102595161235098419262847787505122,10385831787687244639828752843970025,493256788495342665231177194,493257378863210619048629739,493255017607924786206938604,483583611051007752809289197,488421675800973269150012910,4120007120223468589941995541999,4278468282136083506145896502768,4090301392622498481251604567538,4090301396164705704361229620724,4209143638755366494641562392054,115167761911,115168220664,4248709354123799555275068380666,4248735956100614165207198209532,113023030781,475112864947218479671547391]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1658494318735736658135050001151873139756999499188851851928385216906000526955486269530085729921840094270235794515410607552212686625164855233668090820073501244643123155060950231196105662609014081136331345444156680269406815674489044082545775977844135866123036161051165034843156474337347671854567314014038710554048274669957355161541285468872701917379465716723304394530648824944897360205553180516047811847966709390087027529876589763177565687380333857238936949912270342226427639814447408254375025174667862702211911843434190786307225299111842614768464298241634928999804665456246762860294700118743569913450997162900496647641685270489905515723906833245885121013584804296224154603605418564053904447904126254149629183454220846089973827025235240983556440085893968228560191181436193559470058249092088701127787204436235841382020196799530701024206529340637814727481718059680004268887609413524885329926985175580061893389665445296291696910392882200824755547645321332154608602177514465968902958257000777101154524414703677229036707594134661685719250555339536283121439080885790752857923500285718368718370943559469835898136401105190924958459157195377475827452956282520548809338405957012558108944419686433237810305847759629400666943309567650821611086584991761349890404475029652463716643299449922905257694056934981148963424792002380812286653489395212923173876341766972617572682074775292027263945461143139316077045477038091507331950795836345358002823555023149912773310278247958713695438647975924818404030253519155784331642506278340123130750007179335581556573364628103796855394750047636695110940252201488946894115997125986964766535472762174572845091782057880584464222422878893624390888463395614624281066546901979099278303635962097714733570822175184323456248653271086571769330691652635080057906262336881978208709473469655558954895181504376746850110356175385774164934018316686717147261130734330601319514485847310798484047067544877056704315078282332461466640585345650242195119268789243058507417644694430481465569986941127112250691672584351630979555367243783260523680208140041448464181099433667643820275981733436276722792251337591218502561999935596898836026118193525752143813927845509547704251985268134911409099089996459469457610876367565192766216513741094295998405856109578391708860159909165410964381308442609179821152541066886375307719357856474727980426967571595311145930464598704292980252515478412196149315992743843473929505369364983200383231822502149342085710734939487552674792571899105031422618939866669227365513650292760959230245257137298892661252910188074533432098856528356854503031924794893726836856914353445004761183120771768405432602295894067492483081008116062909398280714401804547447912348294662039157832792845906926074130341029107501905613011490151615780603374845366785933158652699918881461485616389288489620731602473982982743698123442437803835604772257331656726562729783498194396014470775804287864905844257751065118075621734091902068926743378593084833498925943709869994851330581847496761976775126418001837211729662605637992420724265355018841936948314256815708330193853252060819696769105689121486157872539776360194217526292530097353890620732711176897850970950519243939438124693963116041246380403248245258919596661494833915690026471900502285873023625531861522005255160323767922633007605742161162197722718293862655085027088903484860125856352024243149574980445600937213708288961781935865159095339718639114651363883446486173674674649233990058560329140124542343034358082676640816235863239882021586473538553944723757063537308232861144718012742405063402443627052248723194465490289915678685864156397329416932838609601747395620374966096966141859968674965642387477889079929046462310555454314844827959369954063602641986212971201708148152299926827054193642786467660264550185782862159468)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [475123491568991181428037121,484794307758040261008233988,484794898125908214825686534,489630601404366731524511240,109799380489,109799183883,109800363532,769326433623902865610824369348584108147387494951458317,769326433623902865610824369348582927555766777540154894,769326433623902865610824369348580861520430522070373903,769326433623902865610824369357046736458642488850814480,769326433623902865610824369348582042112051239481677329,769326433623902865610824369348582337259956418834503186,769326433623902865610824369366718143015559522248463891,769326433623902865610824369348581156668335701423199764,769326433623902865610824369348579976040659782876173845,769326433623902865610824369348579976040659782606919194,30255578934535570724379,34682797512225863112220,93911471983272377131350589987894923611387408848415,93911471983272375833256553806449615018814844081698,93911471983272377131330768440156522151438926386725,454574852247070182097589799,51628990873450483368221996242544643794752293981203276607690282,1267804147680352996499180033580,499313224086035353103996462,6302292201365236231867175335838688512540105495121745090098,24795342688717003560503,166173459780896683451945461498086233656,3723878398533530386369204688441,3070237586602510439716138194490,2060145022143449308805405611580,2416735833167861145145346496061,2525695107773648276458404779582,2416739461273719756116578145856,34240472021809630516803,6302343101084856097534884416931595847928953538538974647877,37488252071820866033223,6302322144246387794324630114212825470659897344287185737288,20447046011897116604632826269275722,34240327906621554660940,3464738239794538258271178406630814492553507601201973331740497721955917,51628377776446855234688578663690911901453075985427153152546382,85080734133505068915752721102109677137,37192960029468036306515,3070293205454462146271476520532,167502525477800362327216208234809529943,422941679662473106912093659155384633603757550217357214930007922265,302267467019820483630143067,2357271183311054189456251098717,26861594155954623845983,664272391165903886098524722651838063973985,3070244848421623515705372251747,2416739461273719753907621893734,696978715322273227600782983254887592302184,27156778182317086840426,20852813059522141571217234651485803,268409573888093161519683181,208703562655783283247874723706804442737,422939670940791114129803633678348544264718122918499822558082930290,6302292211961613762476702397187101700070629075868257523318,287752387290192760381085303,80271873656,1049896470536797712518548264571,2525624985795799388758018594430,162184639830051325739460439622682809986,2129510768264001333967905724035,222468326869541567297984133,6302292201365236220978139594368657681712118057305162258054,1862074615562820714622403909255,308312391481982578569746057,295012141268764605508916875,162184964348604980624268238839980660365,264782796933714012697237135,303476393019605481078003344,2812787166336308824630218069649,308303831273901288814614162,2416739461273719729718365951635,3464772800011169785757754739148698449737252306739256796495719102584470,2238410805652363463629657446039,268409573888093128766494361,411048357058066173695497884,2198811229143595156785464645278,166173297343346817027320409715485775519,308312391481967185406957216,10385831803403871311258012858881715,277154422952952319775224271699651991223,250569863037254002317148130494045099704,85080734133502651064185549435918653137,3060342538067312729345789695700,84415389364680805606876328701983332054,253227345304788505297110627480798631641,3763492480676610673863373526752,102285612769,769322778486967304820042060578884106421131218293266151,27451565702741575243497,24339961177118137820708011818653420,10304702164988673919436088834692846,460609592719251970575701743,203120789155166516396070640,460619480228118677377423091,10385851615280202687426567234557685,3763492480381300674281539540728,3109856503120181183861853427449,29856974723800044570495395517994746,24989077562165678022353925388539643,4159633292952730481638818846461,244588337076039802588686110220977739518,299846662153940440689710847,23041728506159402222755218484008704,549962108708018707482251286044621739857665,3060299007143878265346250643203,277153449228916991009307096971806906119,34535493832798366832392,82955769609,33649959783549092665099,33649960036439988279054,769327530196178446164287859207200414457292929151702800,95841589009,3060328028448395935792596391698,3109858921414632362678089488147,27599608148458812938006,19148892559436573398894741836928791,3050424501049698372588841572121,4040787420632753455921579235110,1125473186273193690495435806302118689965776031868655402,2069121502376488532258625379062502541661998,6302319152918803731445886475268269208694889733831177967408,85080896432399607344587011642351163186,275661947511497510402856755,422942483131408424670494286478483090052332149678008552459897313078,422942483131408424670494281030642068277446612111864618039910242105,17039685887048791119097532441885587752400951100,696982703249649489134464017534816590239549,2238421686427551918456736683838,5397357526731373475494443725714463767805499199,29856974723800044570495395249559360,2047343430893508838378135556919698744547137,220047522958479643224250181,10385831803405641748329126239180615,696981374102783328122250460749541778822991,696981374102783328121069797064632454518609,75529227005228871135702049142757231277619619600500240580482899,3464754696045805461972258840601030744790711191768976677563835973539668,3464741531808479636785335809894622736234609946814680840244489006782299,297428516934256610371114844,3050356800613450062417428780893,2297893588806168727225953851230,85080734133499023252970383310096471908,51628377788416918529112712922734249940749249991466368843519846,422939670842744325319398699985659586362405533557410422500991080295,51628377713585842445314489150981779016291550622155210405615466,36455018197933184128881,696978714185903634628921937929201616295794,3464754697251131633725906469221615584434600394618752875686544879032180,277154422952952319775224271699652515702,35126023839124121130873,32764840562511371802491,51629137993022406493552385350686688089348861748675138899580796,24989077512599129068293971209983869,20447154954256206821151155791468416,417094461859621027224688513,85080409585228759254296400410623383430,295010370201167567220512647,34978918342278345529225,114321721037147482059984202967483029392,13955308070362652726132898336479121,3109856503562993133419739551634,10225193418219527299371861103900852836386578946086748231590,3783299521305176813237878626215,20122596786517113276116318117042091,28042438110221288937389,507767735956113064852330414,27156489905753658496945,631635856185367139739608831080037912549298,10385792179644418643879110057629620,696978715159984189434856885181354175928247,227305653569584767202826169,3464754698255467911387775391451682757568694183868559560941603884013498,51628696580425455763297601187363229365365377992934328754673596,51628377776446855234688582651537198147111165192408708775843773,14929656121781454110424799922886592,373576969978889226459944897,696981373615926269470915442552304879704004,10142403264407387126731452154550213,3464741532411228570856194005788873011679215673361974790110500590622662,696982703574168047623575859793126546118600,295009779833293012843763657,3763492480381156550297638574026,67797605706495997293460516603259197388,85080734143412216745436372754323118029,37192905966481298560975,5665069925587676673362733793092482113867028453,769322779200689176423638950365746138896643963274041318,3783299521305176784648696469479,285334978570979689565919209,85080734113695610434880810926968805356,85080734133492979066594167933251491826,51628696595393059674357770679850554989444667852791115249522675,30587141469531504705757496295856116,2357271185524969736273956116469,2416720116099134423836301367286,3060342538067312797528396535799,85080734113695610434880810926969329657,2297859734160186512993977931770,77049927675,461828554846816746537981949,30992789678531565876414268742539262,29856974740725743986936139279144959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 533984822725300400662618043293807304646272588792319061463295749903029027145600709320031184272138020226379644396898714903083681030223008643302985969312926058181967142747857664909412476546615629587880715672649154254549318929340692439849670854978983364494626651116906367711581691065583511257507914601921067755928098282570197226271005459174969385174409140403726410126679536130907943799018732896058718993185898386133997644219863622056038734755405214028034502485938953100780371267174114448740855710859195338501364160528189070556149325121182851513020568158210591479345856237314963918897095851219326426117517632807770532884516986503488922182674316796141376422713947017687416618090686244407984810686196753783594238488631157262011538159684706197237296021991973279316325013374235533234483704289011233220684036114668668651676275651156680295451769555331690611467095428019600446503335722630283565100147202883625491391053170898413910821491818197417529162966970752374835103143603103137377963283316337382507776097446699542624404713833265703736089491150710475941222258062849274887962213483015715119060461477538935246830638241140934254441551293211179574114776110241745087181342752075018351738143819860213592407681207093721852440974377743657737636749896862421647350427208144308342298965980801768856711865666896776526080166518115675002664727725924217585630593134094103107671730908633896613534290499947811341247852331619733553851556492365928281518089604244234336175017139786925616245366449545480047887185916213696069951093597863609207709288323434165878263874766654950092790471364355373367908884504160430186185219507395027213074821875399217014269935200282625569495096807664670138928575074966298815576411035934494814514620293244637970381937971900725041435003667094168658258456393535342237130480828337358831167084818006841857913238388255250315340518189148035031986585779629697455029175362800508676254369238557055040154074421390739421286497266930378337368921602886241831697830489583273678842104218041445010509499070097634359008730313376991070603328473174817041380282624316423920944952084636115315185476158076952513225506360890513689762348744584754929960447405582870847072048607538131158365901445813994928001461709463899621558613598291281290488486606889100168590853032008626125957800010230026341069457877512116607685468909584212113339808118633653013514373469132933795055763537283213463221972137608630428121652784941423509676539904006900375269432992340138147455952861031647137799062962953551014503715865581416640097464474665745172208135435873993265903365749911794094992775099545020654961459719969088649348618893742212469194775636772079887077490335734536737356183558199571596614804640644029767028493727791577990436345546265397312775928130997668555431046548483804230130576651810690717866060390765611033569685223506023488106440264841637273388245042370797819364474392292753929772190616109991449731953355894413332353893193950235438869316656402768312072682230017195912953598158757383030825433798794706350270909593767856973511832437620037161129296368417843385709592076937716850841523330953038636163445561121621271464830019227538347053100521734070924988085035545196427965529266506157331666616440558874636752692229307069243913752441309924746390831624817402896194308618718086558784612864225327435366577282775979646405510254585521314377220394667249226025361061659558345454591499501701009406775779622386643339480256585187718164276926585041978798108448690283603402987217810160469297664267284984999265439152036549227655040885321622599099407274153792706733794877058605441945376243686712542617911454419932710482784084764547120270155740120437916705149090374527930268766720634092038634063766019194909911886301931270193466)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2357324384901914691888170342401,3060338901991577922423774582786,3050424501049752422387882268675,502932032605588156948682756,696981373615817302942164531988236096935942,31288488311733822855176,2270449032992933821782380903406934020233233,461842574372319363671726098,2129514395926921905593511450643,2297896001934774965064701188116,2287990063768852693607158781973,1238086335986491268133580740631,34481304692310739782954165007095833,301058541308287839143499803,769333741132116754014910858398472095526449036903749660,84415389364675969903850071763343513630,3892234614885201898028365322272,85080734143402544010713867017989527589,461828407020607583086942246,273244834714925284021344295,3763492480676610735434146158632,3050424501049698372593137063978,24988522910625383073479552463050795,301057360770741099560048684,4050661917871631396599383660590,3050424501049698372587767830575,18243686561005654557808087485114705637470836788,24989077562165678022353925388408885,6302292201365236166528972391615922390115255982761039501366,10142403264407387126731452154419255,1238086335987229873867779774520,270824768565526694137337913,270822702530190434909460538,23041728536384761700718761183352891,3763488853161210035830299433021,20040902584573217726409714872490050,10323273131373531958878941419881065943535282471914682128457,17525824341162468728607610947967052,261155133526676654541412430,222466703393909317098969168,51628990831541923382371669639344936858576266856073140750686289,20365421138231644363140675460995155,422940675326183463286659540835450072905472765080923668388800796761,422940675326108632210308057432751372961839050352304211446350911579,6302382013201020692845492864289690162612661158839521548380,24340010752750362402902629859858526,3723869934872201397276067010656,3464731657776431573091010700733011041950911584931906267940777375733860,374785156793719442013100137,67798741600669224645452894423341996139,769332645005785291386795690145780349341706495542859885,27599554059083795339375,24989166711981803550128392893143154,295012141268764580006500467,152367255374054305724067777887879167391407429326966,696978714916545803743622939935099366971512,308304569143664240955299963,2227012519653604516969650643044061765900412,20284568800803837126079475362961535,2822654423304230979103673424000,30506011840789780536712614946052225,30506011840789780536712617361971330,224883226723241147033622660,36602447894566155884679,275659882106665202764093577,24989127097901136677734560738089098,28383162633512583462586792664686382498713671802064234603398621135162218638,301058836456188616423282831,3773352469772257303688146196624,85080896432393560500852723380489984229,85080896402679367025142574303210150154,769333741131953392555353949215426342122564444411828597,280504587756651618492455306,16771162301557028226274370497751247878927161748,21238995468215488263682059776301818614399036833141603692916251394657139921910861038640387445564603395656777329118932500978128,769334106507362727275817919812389454601687522554321383,16771211302217864841413109223604514104037513707,56670351441520417525326251098757554190346926549048045879597347840691734632774063703046371405347575892329577519615]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1824161093924760172081107107273669653337702342295886457048774756294929045660800304670664350348108475301161149996100599818860796778973366503318435379160753657689534920730211891064118917595850237300451436876811769554038294597182242997527033154517689530315543026106181115430497875631655496198712011323134552756525191899363685955912622971718644203618242016070558668034246243559266014751201470191052824345250920656274497488601918597205476302287715964772559177324648458256668739667268564277746570920406834670141357748534086187524473040623514771822718048385521627666151972550611499977092267157931079782343109401075351089624870249475111270590638253233244551434915877528239592251206925569494004031976514837159419356492721472586044444745472903990861277036368873936339656000868482588345486387778190948651051907325364212214881097986029846769619176848970149059781475723948798472984744205095233404075844396913990490265292165010291396598658905961365422350740566276810017506064299843670541361321406656862029191182252974707300528503503693873687736242441143475912069492288732949035544271927466790030459172457878725437526574710529619208606387573078589181736899739421459053653777850367349068547909214300067170184139197387734587854898446312566199380192826144683067513891876298197186262663714266871142470348351706448240041949543678953052405018691293032263509697501728613265862129507834785891629561812782140214029415375561678502507586317251986940712188593073021731463793184327894341964973699492095796619471426610433426108097773946342271950687650315897281114624959303447607447542010626770952496524694232835768524722017215129289308089302639310469637652822359706885698020806835694969658048092536246340428719324236634631435197194707467297878556798566145767592146091227424903422753701869541887807977417007032808264702775402696606711104114444536028307159270748834334473768183624845271239125785830516920579208511442970000280052299955995104224333274821035187090447147572600895297097823667055513974892937922448465380335084686287660549667939873775837757950475790881583152096604920729848667227228131590335493570341255744784684241581716054997081098409231697433710561975049384753957133013656722902302540376873608642723320916651118713613625201110993779011280472519988494997710230879845622633682857391530600947715064030183657705880164846843824423323197241219246594105873330034251458173406558639223077320318615449017557494716852468834086283037053607172149940093135256841481470208012208051402368680220200319266038422708925644872388288232282583457002477300196716818388831225138275118992899761379112064791506919448195684465211912003799579147858338750716602728317986212762685299876254230228293748694303624299523181236953982456481522741644535701287533065509673654828604831859559206263256440233581175734232284338845504584105510115667096968217005822450298394138563174506472905621301341773655244966885400263949275414499450831999595599396385479888334351250013663111482698742768934540540407005277080006730571484902338507611777362795677299710986569332246752064883196666293979616788083567073726969402412387502)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [454574557099165003281635979,93911471983272376887941866493339901204275421420307,3050435381382074904257051630356,3050435381382074908655903447829,1257898203758920411675060116249,10385851615279612319558610195356442,696981374102783336583550101968689448753947,3050464403865959064571037162268,769333741132116749360909041774404124050115617472813853,3070233959825051595825124317982,6302292201365236166528973121901512783936332798660538178336,769322778486967305484493700146009436592068800696687393,44214974365898902536844484252674918008472383724323,2476109802076023400422259137316,3050406367162404153156858977061,3464762926782958611970787719814023704059344070552496948903326116387622,3464762926782958611970787719814022373776662986246737183051008769170215,3464762926380880797955989121177588659750057413712478765318433375165224,2466258260994939182273264491307,3050387024349290319090063153965,295009779833292999956273966,3367345621852282959114673986351,297428369414349415783275313,3070244839271966386558696987442,23041778062448813709110373809429299,2416724952687964710671736806196,549962108707949380422198944963818795703099,2476149696628070683185024572222,79761955851730530245056306885221882688,391706724553847431879596865,51628524940924878605448401133312395678041182458039549103348546,232516304045719527811894442025776965723833485356400300384268717727379411868485,2099763938661282206735015779143,8600751901146032489903186796157769,2476144861367676229619079420746,31288416254140858669899,29856974740725743968868964479966029,362686601186334227162307407,6302367044865957427803613091816552488573160839084678749009,51628990804599505805976864685622080190231149187690600232295253,422944692965566190644345516661677541704647939310196302234586356569,299847696883178761663814490,302267762492004611255802715,35049241881443712377145271124761436,615300976753017211059428764651775691266910,3783298311641361266700229253985,17363565088512509717354553282829155,3351078359224916837,256318840042486368486103910,374785747035484401603124075,30830500685096632955841576960924524,36158464879360094444398,36601619197035313535859,51628377788416918529112712922734319267810039517809171330931573,3486308759976618446887509302134,3050435380791761079494198991735,550804898609266247932789832295062168526313796029455229,3723878398533872664338930375551,34805427028982903952681496392342400,459410703171492704633396098,10385792160306032874741118528527239,34978125583382422363016,27585225986602111447124855753579402,34387757689040325974923,1911583752734730963988171496332,4549842084271745955562990895324377148685491085,3464754695844987279223363152029664795618544520397467785247882592557966,205376111180557190199366586613709806487,33832327020619486815331351280917402,33059375901157869919132,270830671523630291931274141,33060384775652712029087,3464762926381027932495881755870605737004430470939297504474609378565024,226094366260204621716724642,1260165177169609706096111527340017896493736958324054948,18243947897864018181826231735253868529550826405,1388518230496991906639430156033233550908327,2297850062753611581562071129001,40641149253296855611444515388341057109246990179180520415847362124650257332,696981374021623979145520266242244528085946,2268149173217337386396398394299,2268149173217337386396398689212,243021246520722781740604350,2047364698541441415172483304642159219186624,4090301392622498481252409875393,30506011840789780536712614140746690,3109856503120181183866148920259,34481304688683962324103680413309892,253908023169185270478725872963636599752,233348511491954676949621706,10304702158946406833337084407159755,1911609144309572031850236910540,85080734004727865674042408792043953101,3783299521305122776650427079631,411053226980487224038824914,3763488852275532122114085493715,24339961177119318538453712347700180,93912542522481098544854801950972542262903761476607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23647811424047237269529141121187669194011157041983778028064129690875971652591731093999218149623998627944955246333727622420368711391568242482896275865637187681894774309128127582498141631848975208565566691518826399484328299553895319867590890563704379963633789330404211236012830711178129340098402386213940900367181413806354001146888572560002829064710883173471731440535152279316260854665195515637262245339824841095308198295014408885232077761166472175936535832532408245455391524550941615485136617646126580133340939837255689196785511601677623315978006476260716933512485961340467213306183930316293632869580220287364799199127198990319109558211967524112515784269759838827618930719232758291927890402567578402637765292055294285598312488782005535255438807587297044902812207155969306270402544001710956949747840736102029502373333666746845708056016631779343331429109837012851261836046270229974326947272299515775931482288370010280772783808307296168139087290450093428038297067675265133017971296447923405699109941810359016310489627236080108059094175075379826855615548153236689310808365439826653314011706554790673610634906905106367123044953162960789642115987783875656518694401348437981344133083976712761269645600386140556098304769257484457130139670489937344618677573461853737025732855601852736843315276781244792218717900448667957340144500274462779773948714191554606836295737022554450954404676399293718289163202840841078893221581025986216105187066882587539986369998602904456027542326467384484826067523363695424967522081717133605443665202545973592599418066039248381218460623184982507046029028262196558190109425496464037004079740680535741268371930875032443814675446309139753813692934160332273052436291330686860034493660458652987408821043020106322859538892629585973594951843090176285356995575187323372111643259901101874671715566713658724074589311368732327094831067976024555043194672531352100043859085193570968831974441088972666957729813056234522187724178273106824281854884220340387478077456206831539257682872106334752308393644314231941105483229629758376413043566506424310779040730292598966596441311772176380294949833768029989925683925936103593394094041387411554056178064474863597247789069278785005593950996939955396661553325659081165262271981639907356354513371203772782945971765060503137699049298262876730514929431058172134614187201852240645237609370134070071150887502618630213864175352584826388796157851573708186401493172811720035068644100761823086225951728206208835954293185809031115420605410014547704040460460133883601341369054291945389113499202160010705472330269481534685040700501769609433066022439203616568517660954824405603157688484846833163655217181737591689843408494752506775309375942822998253038552968408677081413177935140433085223919893972551040948439070897785955708982951705964135719254648677102996902371438641071582209215981214428587412858868797324321858306246350918042574079610373950549154419319780910509496932992870095856759889845079534395342735071584356020516612608945016517914638619253666035918004847728445384332947699059797885229074647658977622738140546987650782641917109427214154399693236191425744532277986403295112599815362340310401703274025599012)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723878398533818590357076352071,253907698650631610280138872415893888076,1399405934251662283881717739806117116681313,362693684952237913229597795,1911606725867474862646596967525,3882326258719940343936451812455,37192960029470452227177,3050406367162404153155515980907,3050432971794649077610860649580,3060255481682175350000681491570,680645826161727554313344410589044968660084,3927605124642086005,769326068516135151014668678820249615889661901904977015,29518339688731844582520,37635645810052944600185,93911873565483951687531518956131966678031578864763,6302292201365236166528972391685249450904782325563526913148,459410703171512495842434173,308303831273890294772243582,276876482798848542256012415,379621155166037737070304384,151133585935835589569191041,459410555597586292834475138,287752830210208947914611843,372357417537512892522470532,291385954105702490733386887,459410703171527889005485194,233347625940143951204359307,372367600176287969400626316,264782796915679820830973069,454574999820965605759786126,251485055405562098671164559,2971186666095715317053902724240,3525789856442185959491767671953,2486073775323033812326495165586,422942081519589799412272437731277189481763907309559090118934568083,1238086335987229865071686884500,4209143639198070324804252408981,51628500406019120142859871621960940724485370629472808467078297,1911606726310196707220949703838,51628500406028254795729359389381249713189358311901621546294431,3050430545678742395942117088416,3723869935610413561351290264737,1049896472307865294177635114146,4129922732009214690340228734115,3723878398533908750318340185253,2545494897356216012100217347240,3763488853161210071018967538857,8600633083084024112648552952437930,10304612958345950833597208045690027,19797969280835568923860868998012076,10142403270453049909069244167625901,10385831803404904617226887637540014,29856964834787577992600490628914351,10304702164991478743359784409111728,10385792185696870026159227760057521,33832327020622881016240913838644402,13955288212542417243650415401245875,33832128924828120053757393903426740,10385831800987052239343518724791477,10142205168611741242949953351457974,85080896363065285472934564519535353015,83086567492511346599498405828904492216,85080896432395979681468193672747457721,85080734143368688774363780433075674299,85080734083947566003203784101304638652,277154422972770233947747054236986678461,85080734004719403193737504735049456830,85080734083962073113039159651401112767,80427462463830570631743914838069910720,28383337896204390011217440855979765342318723332975313816474020974090165441,59819560017913150879960194246011722948,249922448552422045979533735536020298949,169496854308714830139764693340192054470,2080039781052617337283866620197561972006087,2227044420476902056935878351458190743510216,128617809089700860333219428829049656055407378111696,1137445807864647083870656279453923267145172274601893073,1248192555934793988723529972610682611881254232887860434,1017785366616355736772187849979763398216596598760807637,4961077789709088819756410569849516814822457746616255908024007530781910,23041728506159402204740819974921431,1881862311311949374133654461656,2466238922018766147526603742428,37045548195469024042206,20203577843105996864890802501655777,696982703574217560389443564147258583031018,211586961295173613380836587,6866412216730419910959883594036433905282833476157209451759,276871612173775768615230705,84416119897857997621231704807844486388,696981374102595161235098419262841076456698,696982703573979861394791368157268372233467,84416119897857997621231704809455361277,422940675399761215488206759416506380825473621265754608851574496512,28383270479881270294409837202511872826892997979150508550650244016348241153,28383337892912778221233676988984306772065633050602909023924432643355745538,28383405259866341059756845960765393869190663181582008784771711424439950597,2436534410725430145565474987270,2139417916241367092773257387272,3464771153100296461561454013100734808048885849292810416191438564531466,3783299521305122785448399150347,101210037516,372373504827760416759913742,232516303870446960365967336667283638518783299388559194408165157739407441829136,374789290035334453138758973,374791651651070986844609854,2060180080992452322434877005120,279289906552890390252821825,3109858921414614328486222699842,204718312676495767022139097171845881157,2080014525801965732132583763304575209905478,28383000857370302930545466014721200208950112748781397805985010399856729417,284121477454383237738667340,461828554846755163417288013,24340129601038615233457584094715215,577748412356550435810774641731773496124248493688954202,696982703574088819461061451322748981091675,1257898212318209692665838443871,10142403264408420504685349713517924,3464762922363143275649080916343269226341175657800241705719230782676325,3783433712218764044866278071654,3070244840157428127491186433383,6302382013201020709183036675609838866624893989833139723625,374784418923954293264588139,430393531643407235837730157,1862074615858022673997233528175,2337464144601003531920529038704,284125610029513888968285554,374785747035486605189782900,461828554846755158048349558,3464754696045805464966510944503583657317958438871464099680651816115577,691528875508913310793031386910261880495485,14929656121781454110374215408590207,422939670818191468668280079908344077886417536485988747227430559106,2525695107773648283055474548099,2525695110135119790055116447108,680641838234351290371258073467804696747397,10385851611655196043942966307626374,2831163636525122313425999403779822908119739007120039370463597732176200862928084361,1238086333625308026694462643604,3783299521305050719057461845398,3783298310312817347042902777240,51628377713584015166892527561561940339770648011444401712307610,3773388737547332177506926927259,422942884865952415223075190538154310695570474012063813993548651934,229721881895328943919570335,3763488852275622205095306239392,1101550599175946048341196394358428996023211274939145635,422939670622032039437446306040469906053035318567358182831628656038,23041778062448813961316353404706215,3050356800170584100455439965608,3763488851832612035582506212778,696981374102545613409348063619647491841452,3763488851832612105955277446574,10385792183276066169276841876659633,379621450331966117467987378,24502408684908899866776931010026932,422944692965572178783311891146492110269739536568341181389417913781,3367308141019678070733075488184,631635859755516942799583328910709858901433,696978715159865347191085488674963860004283,32322569069099636366780,34481364113432920647118142201961918,3464762923568592008129862165129957204152894283009074048684599690304959,275668146464145609403309505,19960089892662723320120210279308746,84416120086088964778120943507185507788,473913974660849086315437517,422944693210774458842582766061212137013772396530498883457818205647,275668146248036611582238161,85080896313483610685433767993596616146,33945288098829181296083,2297839181240535336186712071636,152367255374054305724067777887731593383842171526614,10385851605610567035968202602880472,252571818975269707451191236776211160539,391749422604104880373645372105552751419751694687417119932147119275719651925503]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 87570661326308965035007192822684179233443190572383368753964316013782569763372806271753224090647446070728754873714056899359846552424535156263429400888087887485726884676362047266736090017879905260027730698676357336709505837616134070592980576904241510487292747832670987153413039734668737136840145693797304615607645856859985594761536664934747957767556648711687893213271049286830090425366527878150886375210286605990638221400967069138986934049080927138188878138854338590975978275363663786130604546414169466085872921387120563707310340847698382252227068703288141094856952634537965457981050086903511813672595119450776985528666773797519038482989399566822315252877587065620129400253183663900741856785648536955173232492165762618252068518810662359438257186511031456571126345066949824863615823117984207267877939740289069751286790628153391683813994311675070556785164518825056887931921822985106652106671717789938375063618034630951597980566372400207402431397433672734295705073735929587875086678392830321824353956883187426843702170065978607400484850592454769008929518549647945559543580847217005518091567496672433625467556096917962549301995152438170684593856201353326665254616346292216860392672292245699299894595480192632869918572197273693882598104796618752931437987210275093698180549784881082132282982682314417146716962447546302270985199050807274637215307486359749450578906264756473303094821502638489096512189612118934625990964454794737483751620293489295841371221553698583635594713224632209790555280010866382635801835039604134884872380381615094493439982248355980895648900259196661624156028244866271413058636448615589424527016910246636626557637073944154266308399611378859422006278957720013793148041853283142000464985542041389507345633346563059832358184847510277644736627794564003627620406937663041314678755861349016639521039144885511697737238708316086785865752986027864272675418020679900146791720662802383685246926565936056531802253108062162762684409304151450267474224749134236810336932516125622094381555846336951426933359584012993133730240661105694631638802908416325291859284207070759494278639297080318657295311556201777241586658800243939859649855747614120048790264361078955278638091364867068371157847196212714480444782727511039088467200267975662954150782288941401521653366249951180175584289057976276051475717330411080476263637252323089864193001768468711605267082687591329062890393267374248149684531693129662673183882750913788394125331332305505904596676350214454880492176666864291277794389728652576846060219593141067990136372681350577046552228077155786581756857751517333548250378515630091345550047559740771572716119018247505087884572832233959009329845898228414237515008404796107373795406966687277627136918392223365409141659414568164739252280443051206863855055265928876734921366648069465791815905616889421896519206320108547123566309431914720873171111724046393077242467073414856177775581733882734271515027607573913155431974927164504194463302834942660924374260832275809719219132813035055309322462326307480320251752917089507590356212388881213321302350861153850841522392370200621867646738895295641308179814461860403157607735281299907872242754026952331839304720905636565041345403494349222196896886239051610442910357555208596246543699064206967737693002925915008257712253348147633863940124865596337403011944232339863630035012972131430228119310281367322686212475586241438256906376450085540325589566128306165145304895600845231314552482506002174303124918426718774200273839980645438829842377072557871786249925110932687247676718575309406239588462364331898035315936412)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1257898209957062497617000046161,28383337859998869714117270866684094171288626627670140109310774191152864859,6302367047423763753539460151008287384679720776140999794385,769331914433481477880590496806118832096342746659987154,280497946928776252061032147,3050424501049698372592063323861,25151445730569651220407800007073494,3080149578991026780494838079191,274510732585297806310147881850239229657,85080734143383198392956350007671037668,10304702135967960400221123665075942,36159095574647381860105,2525699947904541684425098731274,769333741132116754013207027021609088917629969748369166,1911609144309427916661892882204,1911609144309572040646329933597,151133585647605209121988417,990987333370165581451615012543236130840404,11463802732333053839135877620990518005420367713,30830500685095895032000235791359842,3763488853161210035821708484455,769322778486967301494537894740302312210262970891345775,10385831804610435497271240178376561,4278471909355921905637561999219,6302292201365593120026894296126336655832937016569264185240,1904778086533533914143593161170468787650150692658931337430920391402254505561399251,127827432643414331533092378860221844240697214249106413136592342015393756644635513001975807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 769955746818035998499677440481509927587467765665484415406595316100334706706060094476183765782911623807023359160207106110406967651647483057634665135691620308810448264047501863753960253406725553125854118303156266034198746279427032796672597909995859918876495814236756189286941093094062698118849397425339341221133307993911650156085668217703072809947235957700951270408183138992312391317822015581445332362307739490176253480684461165980087183445745628409933079981707108824567002460381212197457091217521394909999269579956482255749387882947651835536711054745427353880912280916249865735290931101843706097246604404452901886285474912641432937137288441914428298822410901088992270441227768581217470795982795916036763201649263178852545584333504925943150453698298962113974662353343057052422323087989847833644406328262163018496725013174216383298072850488992702216976868229944467703525708615980284295761887830403242328897278468463870946000399682239648419291070763688574227891221640977237436841630852981708118393287777873398360650773574485475788620868796469176909413727465833917789889467252644651484217916418728559201438198764113674392352390270107115985815389305433916767437435231241433147059283981508517203338156005752120596639052212324136750762265594024142060621947325952048869645659648363143754092318965053951979071071681189339552506546697295439623811468001084307770500438730988901956042915503512638237111091561323576385071538320501160618885929472737492581298340989936310793148886016879440123743787521142387150518605606225935069282816348597329700009884933922745538530331650336120090180168251893012748506630356136684120732826071438983903987519425064944837325019087516945129972880419977599640555078072660823684393337864963124033452876707905982307932302119734533282655320564670843366808217956414368509080919539684455315378958219412323019521355550648321700271373253644604240520356682896264369485336915279041256621810188447211076350914043092116670204810399942805165921079614516688099590074050452190613785417971234912111693564284747055715033215319060644659564699007720244591225430306972774234467344168638458619584036800897364640475017386781189781823074198887425789060473140093105796613631503824129555952685094258480185264500422138718069350580122409227160177082406942218800515709457538471921115446248968893095378218341624313728709436393100134723638784801750299372751523443899679668079623052953109263138044755718128295151458818333895505282833032194761041678479650642728214692482400943761166390283672769819173223719100111934616650175742688169832759956852303921485664444652958084266399074017441966888805642628538279578470929877734110173104269349342818816923333198521242751055802507126899098744396505763733352662598272090479354744474799917322870265267147982196887387970729742171735764775064592732543550873980620304551812886369792236203079145590799147876220784693748435390995753141891672769240500439627157049513526500914641347943900725311097481192038339373529231396717)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [459410260377623521054335150,158197117715687752731464747471428067503,232516303856975216162607092571357775806189156590259386992212589308334336286908,696982703574227486886433140666165929943267,28558900526089675518206931089727717,28383337896204791745728505602656572022909220933594438038838940872006607080,6302331125540216767980663882834094566497546804043712209129,696982702600533162111968560114199327711471,3070244840157428127488770416880,3050406367162404153156858847473,1279386418809927251469086006993847264101153812503460300780541297639139654302028125369065513207,29856974723800339592247008747102463,275661946304400851691806976,3050406367162458202950262366466,3723878398533872686337485447428,3464721778521540575509939377946658676493870683140088708206893509779727,3464754697251131627735575696520383231002214775621878818616965940814098,10304583310648117730904779124875540,139579116047406914187329197901857014482057622167829,3109815400085126236027799642391,3050387024349236269293706846489,374793864827864733374980379,2773169452988929417928004313375,422944692965566190645282316756022017024212559998292209981395214625,3783299521305122741461758976291,85080896402679366139698865363563618597,10304583293725074915864007892967719,3050356800613450073412544405800,2466238919954514436863683600681,153688483770334764478320501722382016878652813975402666989796641779500568174869304731443512,24988928990018150608837075683680569,295010370147117773816504635,2608796699880891890689759553054003404412932562724556025292248800209381910814859580,4209143639198070324807473799485,22828264234593563171720106688736035071856399712825618260344187819061382160696337375550,232514868239806956640753467876489288843305448685291515895496796021170846212418,3464762926983825879476513891266439778527325110294971107610173774668101,23204007592449162097017086804533574,2080014525801965701904715870424972638724425,4120007120223468589942800851274,28042221911050895466828,3464748115232779731292593701532235146085401668572092276350937762275663,206044457448848812735083049511713382737,30107896902154591838546,3783433712218764044851245457747,3464721778521540575509939377946656020715474127491819142639697950548308,3464721778521540575509939377946656020066377578501341057400086647152981,9637101283743196108658780563466424477706114495071580725590,9539021569127779221723846353728804689954515191251830186327,9833260712974029882528648982941664053209313102711081804120,10004900213551009434664783849982498689597040309925213544793,9710661069704758773859981220769639326342242398465961927002,9833260712974029882528648982941664061031741528240650101083,9931340427589446769463583192679283848783340832060400640348,9539021569127779221723846353728804697776943616781398483293,9637101283743196108658780563466424485528542920601149022558,10029420142204863656398517402416903628712511710350582882655,9735180998358612995593714773204044265457713798891331264864,377257298719253816363746930015886853159476594125697319979142411418443479982433,1221301295599488456379978497312316734623994405235368290,3120134565952880209680249022852369205849871887029896148593570266830064386748653924,5513815960464338483054402724242236609858696310430943400023099839816037,422939670229680246033928146727321713405784069932318635319619690854,9637101283743196108658780563466424485528596963790502666599,3464721778521540575509939377946658679495984255817694955495491230638440,10029420142204863656398517402416903635796403750011394007401,5513815960464338483054402724242236609858696359997492354113833632211307,12283033731942030804191597347057575385217392502216668400923823837609102189317295983870892874801518,38874100146902976791408054955722154006885115459366644004183868385077174639,3464721778521540575509939377946658680469658771129694834035880536252784,5513894944683089900944426162762999362439497102106480053153711161287025,22828264234593563171720106688736035071856488915807741935469971051470193792679028138357,3464721778521540575509939377946660674311652448503504117647093329502582,855666709243060983623768404494427875886163544854025096061241022706812037714724333887336947432381757923703,2727367799259903674803496241702899822054719138648403081388827035027618195069608313,14318835248061309348338307197567010743443730071483975613639881233506017543525416908584210449768830,28558900526089675608294316799992192,3464721778521540575509939377946662002566052948691138004113676562538882,56375556011562765328771,422941679662386292251461102118056527890497921931079003130619765124,24015492194255641885658020816920965,229719520423821942127829382,28383000809648460394577423384139006121701163864231589335417355455246311816,24015492194255642137883793501069705,3464764567867872236357892570989424992837286517365266542072049264402829,156864157588155366098155755073031643537,33102090922442304257551995165155730,3464772795389972269418922267472392843501580439244417966949494756647315,28383000809648460394577423384139027902431670950962308048801518119649681832,631625222361400860412625312357990850503081,3464721778521540575509939377990219475733514236929321430040292289094058,461842574390338143584493995,85080409585215458709097398054878618033,82161009804942243073216654560599274526415404886577372115182003,10385851610443909113157687534592436,224887063754246604967485877,2139417916241204947792704414134,3723877189608089100496201884087,1911606726310214734813867057592,3464771149886027961396099360444994368797688376656631620941142055100859,232516856225834277350009978830230600564069039689028809744641053223211188789699,2466271568626570575576516305348,2466234086612545340365535977925,232516856225834277952611745427351953892304824316964785690467175891758502027719,34015270759909475609041929758158555767116239821100643574418573507417416139,2466273990020326920764349260236,3464762924171193774726252187814707857654791721194452947267011590398416,769328625876353420771293464315423800333766539658043857,85079760340128170626998182576533316052,1236242590072362033366382571112953186400325769807602140,31732093114755835896285,2297859734160186512994514805214,411052931922660649335398879,3486308771930667064003430195688,5709649632595450639765904421608069172983701993,1822439979614915722181572043242,3464721778521540575509939377946654688809863516515252708527259525456364,4040782583748739252703300100590,10385792160306032874743317551555056,15603949488338973791253249413966740468514863671299503496375007955537615535875966018035,9735180998358612995593714773204044265457713823084613673461,23041778053986333115929757148324342,162184315222353895374032518914072781303,3549170796561998328,92968636536820897709875379405068201624294405323446038504521907603927663054032232099227253207235502591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 748676319043823295813550650162429364332124626177305460871268852078260181173326857227895780513270513982926097553347963657217850533136219404891956773976125628807912282095549257125671397644593774408890857493187580969841001717020840265418343345483019970302358407435101990668461461312220435195128720986255477067346422615504189711420758412095434777064859399907563294405297670792769427263824468825020640652073522239788489876763096989604207743174412403164179038466150771738990032843088945799865070922472422627508508423632059116171385938513699501185973454150476757883439354697259208846768619268312501520516245194628345499873620967351076967158142115142304016469544338045194566748390679401196102694218020574967853113710476532617231528325401644481462272108798985531898062478525034993927713994590564397419491749049592938773681977843339173690977082153247594132190795177590458668076194287886146051179681821091237019292495269239623708070607384976716278850948057341241549345981240475539112421090107531326461317170841373694817105432199212505655527238021032520332832046898260834669480301770820244852981637919477002260190296880594789151923154346964072616209021998440468149886529954816496191838827802934892359279505282949475592085290657626129721450810348933239824849791710190618732557383241286970196670285998685464824172176922363537789729471869543990714326814717807220201998698766847591129207636392916913149585406916499064625034181066934843080770059055587369425619344300799762853243531023702054034803975691887602178293928384915629335988220802981413117218066590405122519245966035925179149287240282751520791104638146324458659789363392911388198262326378865972470253730550697885169446825679384333918364985681596557014430796967626301946304713163596101203540928360600873098544035321240780168212635390999657253951633647153535766212745450134126694903895665636616240042461496389999957208712478006502123982347965737313131770534780651546345128593549171137976950448213642899687913407955031555651674841715572414206745887671356228639066576029840676296873998625506199016600927237518101097168231355635779253470153268273949662022102009204997715882172198427781261706295860824072765494722075002937662726212288786184492819865449415851218062953828280344470210950587799073806739658624691108617247193810150939062097359019137817692435954832343165484651350260695042597618821230800770067993331992563933837585291089286914311426415261353083648081574611156394085822440071125361518305393545028402731229130998372192773693293016525014868491948122302702605120373174187597485617650460122325650299960443157643190886442292204489100345205974621843117931324550767825481627895900645685153418991790479494046781452431180893113832860968281406728268479167798901284865040638460092741007669763122063437043161098767115719007772778527247524469294670512210121426121723139502377007428472343347470517919515664798322042219302275144939116646314072664633629873723368534753189774101354733480862308173813161953296830336525811726524042559346374184888010983114245896883630588356168451246560407308386818838889574774453268735498512804102166517475765156578023541651860736583528840216592301937885601018426867523473185456464188932112620046240504345284532271035191505521245711716811359114920846001526040893891445151408766644708039188312843833304278598499893613810292900920)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2085376634133427448864734889298414429512199,3070215825937757376390993781261,513810151120622790387409422,29856974723800339790458168908751376,31879288760580645822996,18700092838613888896016249935819726082214252961768940799702206049122108765830182543896,28383108710327235465107017047966469715732221210265718291273436336263701017,8631398053891992166236053348133725902372215066557149291042,85080734143412214383964900943617303076,36602375751213432480296,10385831793732464285973217432347181,1851221156783989188807646457891859437593136,14767139291761029870824087630946865,422942081519589799412272437733934996406492891668491333375555707442,45059722964655229255615319035783714992842451628084262526515654919589896762,8296868227771403019569471024805558698222690880,22888972637475617205186339873324270037688974926548656400893435283184636012510922875471,28383162630221574347926414340347321938428364446859818664018429365876073043,232516966478544401793036256043589993618892569934455607293277331194731671757397,31436620943808122167895,85080734133488140559410610212701119074,11062411080211254139451560693650012557232644716,2525631030572381333703854170733,3763492480381300654490329719409,1822452069906183584194627412594,1208826539343171935518875293334841816457843,3464721778521589693207191628786632072472165597889395074267688413602421,301057360662522765765616246,10385831759876343176705040727319161,631603954388920033909855359428586725712506,28558900509164714169729298610037372,10142324030199653918863712181592708,2297839180797813474023931683478,9991888190421782567911502359733920335821316781,1154341478521818521705506507707243936916143,61390027384495517265266219713986955872278896485047,10385831787687244820025515302494906,29856974723800044570495393638949563,17526131376889907790096122354639548,9024387426292149115675112204876121785485342576423749034690,1904750941246588416429283559687915884268498519845701297493419537572866588821103313,3464721778521540575509939377946644054985798187476098116702388839654101,3464762922362628324218621382508903874226054235872467342188849837810390,3464721778521540575509939377946654688809863520142472943272111607259864,85080734054256347578266549797810119389,153191160533924978278227432447418315205482109644184727593483927111422234277009270436405983,1221301295599488456379978497312318210435619677479281376,232516304045699779346333534752153346322874243357234346157593497415649653859041,422945897874752473928703568807557639746592067375773435132487017186,232513542632640187552378252362866515136079431929163781133539929662779455382243,229721881895335532666102501,29856945013239101721368796059968230,24795162348998169895656,26861486124537537536747,1822452069758609631605758141164,3763488853161210035821440049901,680645825918229661659851106907545137881840,85080734133499023252970383310095786738,1350391977565127657387536545228105565741813,232513542632640187552378252365790232138048719250936133316324141375635987768092,3763492480381408787072150283037,696981374102783361978372254567058719941408,377257298719253816363746930015886853203056001745737842074473678257065977652016,278653097728101743698362263094426056671755780428903299259623079375327453193022,232513542632640187552402778282216651365417540177182818155936840842859182760782,78947133716424262522132730375916949389078224648107362377179983,85080734133499023252970383310096311124,85080734054256347578266549795394036572,3464721778521736812773999096945737491725328764049378956890157616898913,28383000809648460394580417270778356260095581278749711633897043426731271010,13827463931362977752884127466519889262379869027,28485213949583127159653,3464721778521540575510304842624311065121089323319797744587560257266562,2079934112619932664508394110658281942754179,3464721778521687787889776332055953616140448662903388462234111720465284,4233221777752610015229958733271624130837318810259591473469585007846282,34678552803349984214332353719583419774348993851716333333360149155384927115,577743662342386524899040407168857942844937630720598926,15603719710692052469194445252388570777791558753715045294409039633984207745825140286362,1904750941246588444410896435456629096617649642612916987981119537902426424528577437,310730538305150195230221215,3464721778521663252992057020595119449284793554667212344977748124771233,128285755787734115651802037346469094308,89526610379139208924393833267252526167207373382573,28383000809648460394580417270778356245471963736635783123661295832919122928,28383337892913380823000273378694721192930913828587569200931640115205940210,1904773562079697052309732938214357468458789120385005066934413125260366310991111157,438393918735665724159179088566105652145071277718491034118994168688868302118726491993883176762364085454388970731545599]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22863745712570607622391156152883512725445017348853532031039103579634835048668922405515426931543530625118340148672904952640741672637806184224839581088183216257093652529537687660969650168681818259003076857382568332133515350390919940073503658198530684656168769240496679632803594288194778388384600961168690038483994219027781925947314002000687319601805968302167655754889148824855435740161443598236972786193541171252318300518757453658237652332282341174695759378616247511558529905884106063645472020129581216098279142720208657769731177801207144337138672313615312294125208853975496954043618351605816677418821039263207253564593354999859063931784786335453323799590886314625831266019826955049213249264900017494750209102720807944463163124064965352507239174604896628096245143958465702906287050360530455104021558564307256374561708813507334601826989096296770056147518177805262404167704854487053096887325969795756318979550076732231462603671968164810289662983930618587991325775704763540272370024226497381496655250828082303228750873925938520939857691309250486619974311626033044834084938091892402020946660906151947975367455388997509413333232753413021631673701110915721794718303917957472356883433132327664179789478694402756325551348731596110659618391492975068196524097881478114414355518465710589377961001564759696507371213385471350926285518013115024845694785613321042103809108898244170795140488485224590326019846791528538318021651759872871527765299406541292440227633105399640636344015816839513559162722983008199962884364148933499533356939589956823455019306485880857638032814052571596498186335449988412813969045307541981914811675403361413182686871404601864955144862907131988709647940992357076456494469384999184871332322745893049399210232032611373652947070610430333380661818644171262726406471829045009392236627413238423273549625809245143617935663770541734866755976776886415343414071445946618616817844518265657423961860995966582144381341200483203451124148195242158577614581209265970913514624907906605787286064251751993731075142540979408696301545808228822899501382088525740239898049729802874458260676372268334037155729124770627079878115856142645123568955422084375675277688894591831441648138199100308709194348409661330702889112538703317395999775901889662001768228700237250671792778258514942751930323547999100133120468153052578292375115176213461294599340286061200897928547450429920790044890068382498821467358225461603344110271347498380081067189173295017247439870447157647460700183887185113342714456418944905827249089251013906749721819515824818999937963108498587762592077079272760188753002547773989198800604645896527948747702457212432843050561581349348988364237943761985298867723148757170935943967481726046372698459289688857565262775332402595445999260290207905489940176365312176769305648558553027645736215078569706631292111815431127440435004501952915233459709440897097575656470302993803537920915068266664876235609709436893644427265070421863638556330146857814502383042578869981784593457762571811111268525406316556817523668136274839218326056228133678183287560251681711148589091422862942013471321565783486745204553222944300087725106053560830982190783532408)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51628990873446097257427650242996304787686685877866881867228180,422944692965551213540450893506269009598865133180194136192695575602,85080896402679373814301015759250826306,5709682307679341326540522897577921457736131677,9991681298742694667049577083093240199248749664,29856974723800339790414188443640938,1339498958034477301999706242413053505905771,3464721778521540575510304842624311066987071008064677243205336551072902,28559841361730819590242290989835435,579267022818873677852608026914205248301284359093688337123070485676,422942885160251422176390908792268336467861210596946190998831375765,680645826161727560357973508662190842193302,388384074525949895158404866996421959801507296818904670219875820964,270826244305052593585825189,14185845362076409388785969635724198568893447352097531795089623672415006969564435014821952801908152,25561261494821294781079159620871798665919998812712496751412625354660552470481386743240,6106039981030072827966547959504895030817239469267302360533,15603942082168391021398522250403083083621553705377498472213277835093300890308456392179,156176739168217882294010811847506048690176344393741295643529827733602860208290295524009471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 19919960241145566906632202729610511625556891951687452437770814717903775209290941755085234115271002054293567217067641837908034282022863169103393029479195087562106414027257518354294920571954655038040088857746902351863694904127025020869413838346406693048390787558039620053019933903991523357847141455727404118308585780470282973758249308715838992276238869558227291113725224249877570425077386691466233418347852663129876181020195685190904135253865371980461809451866639413297327597284203775358434590131753634432417587842729184730609769468948216375214792597479403758546485024526835851768373965413342184037334297195293202269702266015646809138058836447981814171042722650057669266489083713322666350601336255689711667286104100176580242706634719703766601118254431671797756214118148699365813498276690004837478876953647070887168781847070618605175824253084221311503499679683038782921653309629325342329499252102756466788484131030633853023893943226395716025573950276455383768999147468450104220935925791026038605119788186119744341049058179831428515615361325688104764855156014399576580036628302992782717069855705812030187813207432339365660727874913050945714381550766796027619752171924760302958493097885547884032004747256824715913619808194900286128694124003024092971468014344901672644428075017410689424498099142762128807924653725094022423510707897292059482513213280447966876611525346453171773957770988329652052415622164249384584344189949549204160324544849999630394812389938550100472530584398997566597386104393879715673214989753098504252881036020218487402961107673230639548062569458367824434136470543487109922727465709866403794745899032109718997575860327069566486869735238457952449114001372873334539108123461031877931581811887171514434041012437406027641286548457414606622011224555020087660533121628762166852894619757877490112053862275291024059958818716431421731858814982676284137554315605395700403005549698789469206690851998585713637382651472021074114285854002967139682766421100331510358580529702783042088290849762737693908546043802945414421637664080134785229338219577577931133631598732564331230699255478135180560814686317525365956162722657779406563843939506949975037185690991495057652489956172594084268257017083477760580041109533470057756464301946293950496850221626013202612789098246574663734501797137247986451213063241643418858661895221060651856812703462455464267990946661196476437548910382573183542427199208856921694465671017928169925093934991341972531881588411153059906385874013202328871160370560082490062632617096240457408685639339729275617683790641193472092584777627741477226222784001513937920129386940547928525199984708956861300577105268641687930614534266768506690060909098838904030739246373874748195502699730556567188806605868560829920666704148110979549280601304794067527206896995570098922082089110975464837248134916681963517057332649381468038376088128001147364)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [422942885160251422176390908792268336467861210596946210790040675977,18421450109367996951436727599666511014476195467,8609045998098420575199168276534307601166083743,51628377713584015166838076399056701953926750504415235736381133,927947588687232069459068608325215063041869210066986770,1047162827056026421785592418616023615090934988798708816632330924239244722644527447578149955419,422942885160251422176390908795591650123538522120359797730894850025,15603719710692936162372386091698179071019675862568477401548386482829265031726462019571,1881896165367383631412501227508,51628377713584015256117282439483108288868216688946580589029369,4715961796578863386997492041582140647238452688835952833967247430526902707749947120246183845671137146833774591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 448153172370373355717910147178502732553122885984405329617016512693290308461833044767133623232314763700112583542921378604344113928899178562769873313085962029305280260494408921482041741403205565259248711202806049198408079308465085466762884568803669297654708948784927565908394182989138075715751199618709542446889479293154794532403140159296970127275925592510190341986397323442297769202363428446589180663887681967200012796558723952789523598810895319044307957447874355119041766514720836661632021420615284120325772758924364709738322692221121707917981020913862482201970528906669464045000393414068383228594570520460479372257709268014208726647211485082811286255908633543635979786966149265432898993560261998960020510711710231992695691070819818828258525724295304251996852703682826783119151168435867200870606213865216618999266634039413514832049163093272078439425817367780049450955103366783648942224102623972233977938610069673355736242642842859972198290711929555375774539970324524798799197984024369892791720558157011905703105000320513675373115340997520042387821499148678718897107839137890096521122984088609888441468867558752649189464402555839029406270288371037404359159175597121571699239736028159451190857178972867155020599597928231344979811227455552594166507629275621170178262572806844900513641517321986432700127566831790997218067745305687109555613623757143142779803654269941278942985821967689696001006655840087820152571799449745870382034317694427122414059511793069815997033277006023133688584650596735000233529842939098197364633030984047754135140624505185752568750695396150019115461733672253243135646496021730694337081874887438186187554019418709008262274937396182433524584100060435171713221965678254950596245265495483079460868646775494948039926000647068056549013130332490917974488467043114756506723076189613682989366078351867664308748625588201724671332761449902887095223428398389635089242379325664287432368242735486130550003215395048574023206812053882580291182217016603918874228780705542728692407529974458992264719663304860160690038382752547176981808102269747852209108312144769995613062115648189195143946862583467495034441420888703680105015174525902628581004928965120931562717341309674389217984516909566187006661473185825793098674890679804522332701551544170148291936661108395595292223757240606764591042445261789208421577904098853329561649350904133283244293686861237291340523294632188705644623767557964447648908420910213917436039673366959956379244968819044388133169025492940086714230090985543547423592488963861796496184308557512959005325725331067243278065281676599708151692419784046557782972042760358682677665043603046940525923536546556682726964695933758518499467051962862937318738699650408875498249696008217937848989063705714615530431473124778219623964965033190924663509627195480714940390634427532108)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3644649027684030510063299110957,301053965813072863680899121,2466209908982101217058854053941,9220421119245622115292469123201756593450967826067097200788,127825671869989292502128156024532303128490853867239808346723610424377689345516360744249523,3464721778521540575509939377946648042669785544642158871249577792645301,85080734143402544896157597950016792758,10385831793732464303987615941830839,502931884887518183662233786,232513542632640187552378252362866738208872944385491687347161710630449956661435,30830530399284500387288126004832444,3464728366766924578892100923680672249186631059206421771086980587628755,28383135660400473022381028785841503081236094802629610375692936320416131285,3050424501049752415786249103574,10304702135968403554446448228346073,51628990840523216631389833576864934290118156527971506214054108,252571818856393613757007678943158773984,28558900523671824005078462306887905,28383000857370302930560439099084863736653188189294914556270833334054725858,85080734143368687593267697174912051429,259945322245334287285594342,30992789678531565876379096182630631,2069065681615862216261976568385794251565291,252571494337873805696042061568919087340,275659882106533243115153647,252573441607734292372735902988023769332,287133369458513521128449748148562962680,252573441568037999880189274513546815737,249913362488538367544040993772942076155,2292293569202285327882115509063844910475520,28383000809648460394577423384495877947202547164332264027841598858687817998,16994169738919204059825653825900745547901905178,15416374529937692332867158392154396,26861486056367816616235,374793864665728548914571565,769327164374585403492952367744094724127418379946076462,85080896402656396549126187409244203313,459410260377588336681724210,17038716781476992346203997556203276986624026940,1260185640645902907242815131148271986925610843676158270,16949965752166200929184173693838190888387225920,2248733440337309546491374829143192973846858,1125473186451626883978036085197965059662990455236405588,153688483770334764478320503368288603021917795228717313001348006288997918614040829136939351,5068980105551163916710958584445893808728258145215434567505510863677784,232513542632640187552402778282216696010470061730478445319339883794061464906073,5621571819771138077434106618402702408425161154950967622274276397361498,36750166096499361032540,51628672060496801686068412808993718312368389906174845445122397,227303882646116099047172446,372356974671531139325012319,308310325320560923475388768,301054999191141123334383969,454574852247034997724981602,422943688482153987422669793030222614418696098347369726598545320291,1822467788303400159957789878628,1267796893239991584389442709861,422944693235306360848823888569419511585779356797060350829668247910,3644649025912980940604503009639,1257893374253856096694876154216,422944692671219277858718430482043929959235136214774693416201267561,15416433952269241792575318232869227,10385831804610435641393031767042412,10385831759876785952599403114965357,10385851615280202633383372511422830,10385831787685473950608843332299119,3464762924773991808521544821892308034509302936582060836385370314287472,7302192384999163925776390898788721,3464762922363143275648349897910216874481601845262375868767274412976498,10385831803404314033122381105375603,3464741532009469524893361125530678947562056206892067581904871342385524,10142413177598518121249085675252085,3464762924773918233766151846786523761400808514309176561164238127278454,10142403264407387126731452154259831,85080409446521439331226377345578445176,85080896432375420562882314982115387769,85080734143377149040987331453011143034,253908023169185266345754480522927450491,85080896313541645765621162123046726012,658861771611115532760543810088627452717437,2248712171553710565360928662068665895332222,1050908269402537828443061185261500811159935,3464721778521540575510304842624311066906198886565831706479720364157313,340173277405335086476624822450214873124726644299126856600434615557189875739011,18700092838613888949978934624928993555356702837424893505063955946218534457642733152644,6302385008913555742493996205990243331940986660087827966343,6302367045962395947922941696707973039818467050221272213897,26861305925578472139146,1257883704913064277951489747339,1257898212762012445133373876621,422941679662461129174934281007278512545459059060092066832836110735,1238057313207405113260661680528,10304583244158525925768669290604946,10304702135972683325216325318257044,27585344862694772468870785960683926,38874100146902976791408055321186831659271308224269092459861171248694995352,5675491713105439357023440603964359578513955383344474528469625841330586,1904773561196273519921545330400684213549052459258646039831729839148800482179983774,2466237717670549623838492699040,28383337892913380896575028770777748167271272373701506543459943869090277793,6302364049883727013108619813964274598441783469409021110696,380881433777829061430223996867331715729391873283141117395556422434971835378089,18821509644378770106862055073413966000878754247524492693202636653128235648931738495408,10884026937243897532069148304969246812118624693,275661948358044484017236406,56521017164112826375348326248680768495532109058644098297572749774015491761796435303157696708723858522297765865913,422940474458853098008486684244975316418473847725580704388122061246,422942282264152889373305117538905174796695876002963125280574187970,422941679662419220980725378656869012701839285315006537903655004613,310730538016706513285458374,2268149173217337386396398954951,252571494040733136975717697053198559688,206048514109082485163356035747419859402,3763491271455427031849999444427,422942884865952415223075190548123764161814937113459762391313721805,28383405286198231214878028396763783431222691134684016493351860752287967701,9024387426292149115675112204876121785485342506050709400022,153831165747787574605029044177310976208221215730136,51628377713584015479124740406558996886322825351201700110313980,148888302667234980678174928523070614015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 88322661655032037807534000853648832268526747017747553677332635409777797260366255712052622930749231313230838644226926899270309655035149984500169947035910845763108512624176022853806130771987162670256371969754301170255782646732394548255379060497133293246818144921872628697961463699640851240523147642346651390427242515581229607905445636944240434552409617644973854372967296570069606824839258928610314811967739731682549120223518008570122754295630155957168351479479700652125044775991523541968361252597835498347561191787960482450726667964847279046902428111019980889809971151687705010598502605056988770969634937296479742241593436759470885395715752518999624238409537323688822032446364977791784679196495064405546500307173466694708397551840170192527032993587740704952282271418678668120585140987865133466651031655931948721549996876812420298244527187408353417930087989695737515464711088003184112657192800589590122762057503645976509029985444818468099317557539097636264514988463213239027030227354929631229627309143331320502696718446027659718996983774339635818906834206162969137070491389347099613487518819447219807077893190159961410475181913473445570801149291205414378715806501747310827175371421120846350304692288163792447181312073705065541206644036454280169958582362147864807850850981663048022991329616769312721230103622938423569286242078244059160764405723228001384972283160717024686215086189787940071079485446418035118637670439582801886009451171478046052074058590721375919952786105613333942765144501719630477859475243148678062577734066574429866659199487164944170551790107171973258229614850683956407412519724107798177996475042116720122751893637555051080928235771028719676309221578202676242894019001120982545904650429355353858447228576229976919491911592699073694397367801922502659338793303471733303020379569647712175402688072144146187946980007061853127117881616011950500802799322349373285819555459928060030258136983472214670035728303530690590639864071240522015592621913066348536051483900464972867958640124804579691971058191375573694362600877329240103639338682606384861118967330821060020507116050280348058199646993320579354563409016238046221473569885433024669710199349608209279484567812521924605338669164189386427285393034904527462712488431838870846717588335429982183158515754799564470672149933675734596602980696819730360100169802627706078448156605265567873118694151050053806070889513398302094763634395883756409563749864234964985315683751355896411447628566935020585634790690628055321272327618860398321843865426709898313581238679821478541717432943332143082167731904960687011214868866638588274123512402981525212611127871705888648989745000388240473982413450782926809993495888663207931000139384327653938425386075595055082661455804729767397627142777546226448048122568146032338946924310413666362900640365198179653767393060833129748859854963051741434392133170342989959313745299875836619927506871586211950850426456590801935958588503539040000256459730758471051862673040958470094046482125453705708473938638055315054221644246983003593202111741318245822898889495293404643847855043849370334404991568480002423985126254290768378819530216400819346118334184816920407372039275066063535970841545206986548169332114714944107069671669022280503372250739546216299189752672320190190987233803926259633455037078534344796004026748813341549655157114173)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37192960029470453770754,31288488529444641352196,3464762926380880797955988987280553351900436255611804880680543352171014,9991888190422431793196585959753855418384656905,1219712915979296354785216292076574547290637,253896665257492922307265286623592196639,29856974723800339790458168640317984,29856974740725743986920746115443233,1499433551965117715083667028609340928433029969033812324385920421505890931250778124878644194007,2003731464733331161547426011440470208228118,3773396000990839734438347647818,85080896402679373814427116549086620501,422939670229680246033928146722002935213149675980412901573108378461,769328626456210907557860292549601946651873140832643934,3464748115433646953895873292336667318692280633329671855386332466162527,4468072241212074849,6899538228041116500897012481528414122989759398343033529942822470211017017797073055011533471944514250475711330,286550102550648480237824867,308312391463996776758848356,122303742949633672072599960972804926309,2060145019782139935793348881254,299846662153944840078633832,36602375751213969746793,1267801731894731082500184091499,299836627053095747364760438,769322778486967317448924994838078911665460447620541382,11062411092177551316768992651129548853883874251,422944492220895324436116014399235794869398349516934771048235838427,422943086052026892338905504666830150044964667944028383253265820641,20122408600276521462921492126411768,232516193375105540428853511823678814167489673081257689252037388744540152212473,377270550422761749662392070875360151802427736533515132607960614392734688259071]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 224185773192721163089540299394910466708860574447362585760894543487849582835854058029840074214478965497045895179890391651429849561510037423084827680269766842545086127504860371265364499782836598755273651472573940993632161901319598399769443471885119034078432240412760869997583459099273164473650052543638453486207963830787510089556280874604829699449604242764705288797326068444708592511551167920158741216886507865344914124077433065384778795207507478362954734274020336803644690274487088846237636820601365461376717653276875256596265641835241723907574789391942069631130760203135972231762008180300238106523977997045463341735578011389828981547756762024793637649314194513210894863866778091552723615894580565282904077960134753278315191274301737350054402331243026371368561465869337334896116525149375096254072440911360640353851346378100229050918157306872789882937919842154942177970509664800517545168994836029954257845984769848454392721632844337770634349194921047014806394225930747518149397309473025410388566344546067301838552120190125961098044460585074907564513398226075341902185948117085017145987239326247568637145722373111260496171636451868173868490980861016865064069476196410283207303749748951158203919405736196950005710047522763716133599212475147913178875561817447396631491944835484807364904225552571193953484115778446709269540324453975670423808961598213257837801397798932879339381605436290011541153138025159086240606674971869986343896294123162285633780927622375339897320803456366372536217208233596921614208211069866619327580736785008101501576656226480851000169769653456618215389142042496895668449183760647804547060614645021350365820364476903013215650380072223641920278558311732920764494358291004312443435172052887689915287676155179550010617345491330698963471812917906558403895610456694123178307204174684382360617807700721773727416061371440169180393485561597942736954529763177323176320185930131706670222083728055720618852944300776199790867294836150815800421166430537918944966558004917985936267123520209999306747139561552267130373365126821087040730598872180023552029948698203846815522528634082173677083248691914711280221996514866080550638298811563197201274504502517530286932687997206456445849348085975155145474916868303176434298481688715318382048305514174360162592297678146330926533961325090176154753515860234881812482842024132815796999814465584833790296374501300971815359393447295796834922909165612468255956557296652866917733882252195957021083734816720671726860339253038396603377117188905542280352345800028612593007461676691869537671599539393871917071266260034297561498743287092365047668105683322207587686628774810521613373527637964364033451891314316190620844757859684550919274823469950310272157716127920985573119353330811451518397062213640340072199715021600911120596609975729896538129523756501384173783898618789727649334752727198506579437022131585341805075736548858490071048871281908251019093786)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [232513542632640187552402778282216651365420198633362576634909129228421421018259,422941679662461129174934281011268387260831968878015055256960543892,422942282386845333612933970708939877960974533620454308349136776343,233350282631620319964343449,299838397850316281193606306,20122061932339103531847696441322662,3464748115433646926957475113053464730361961794284701302048566778965214,81852210109229971085737941377556954122212900515113,220047523444780431311777161,210377886063922217584373130,769333741131953392556084284325841947401006831642521014,85080896402679366139698871960633388471,3464743176307940484715180935489103290065983362828669080863495964765626,51628966284663543328471325485465937597698092771533494146477503,575684125634463571276784211402316216857788712564975379799465637210560083390547827100100655082037559700991]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 769031186229049933362998128360719910362969356889488669427478179395285040727136967270887901554032669994999394684175635674917418221187972576036673262791734990805419690480157185069817634693146402952494141983249171336912920618290102325406981401883885769057478794011696631659346689820472107426716507030621575364078382567219256723892991650530485051352106960052348801991569974859157168971224359271963332348457491482426792191011771551904506576697264842584284637132659294712574467259815150923778330079344972404879321692532269488766058958210430575523484685840649302886275162288800342061814363792214963411534404181796461628610568606966569600560015427519614402279869949607232718821645070739599793976959518505030827501815138908693971992753493654269481962958651101264543699766524298012196340610508448307391305324085305441411028895004889565517590352263835315191072042981870212691467482853489376697045521738559829302178651674965747148475748001632910101331936939520128388471631315557972305219529853279865299371339299376409339728259680657281519467142184578053279487923625825150969822428683372089057217541682329199940752592783776740070464071552196059875112971765430525273021758637683209733922651054694608103729954724146309283412719084543144410083098154782503446222239152369992772676815032164158126161937948732111912664165326315589318240164623432020384080025617452214600095193419234236368931598327221316136078520397580967521768512767034138331575950094069553658879723964942848192741918597683729942684163444500809945148353158710507658103673613140392685708473750491514187303072083454314465460155149799984334490858644354310112009303226958796920141355483940234876379415780169351647702624212978917571251647637839826460659540353032420568393193378367181297888172163978374524379601431034672597384618643435743097431208608509806453279188884340891221580665547242429538955853639104252441003752477399698913649441084329807323206507297335907893359131698994198589751936670593153172220074344397098182953159437256671124170286595656864982881798569905969497479436306618852128011492245748745682942818899005246268572295437496899814047512123318643053173412324955511410193294982266957863701407257935912114332810032248845084590875905672914029905774880334654893894617686998780883487870987079069487715563240617839885080534938084524929275707594282260717694364829160451580330941718324391108048856551400221371340015576730185748063018005066490291585811071045651318418136702124371796444127535643751300315404248526196372667879921159946235476453962185848408705218029758739276966682436221831658331665664465123017906078671452152077139732763779416567329935741308771597607623025146030599886932123393653981715682464206798374939534792833791567269300939306986412789701176497861887032714143321515759305346549067739792863673724025643359782637109229884740811751789)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [36602375751213432483390,93911471983272377618276976908945179646662652112693,29856974740725743986942751649836854,422941679662419220980725411341922681254600007349488046114594271032,33060384707474399080250,10520321574518044160742742027072053963873802529840810209084,769331914433481477880590368025295602283863349698768701,10304672444757948457363901308776254,1219692976910480930055593120125320938401602,2003734126596846772955166462402733783953222,36601619232219685629770,96249379332599753674515117314423499974633129127032882145881918783094056405360302298065886125010825037,3464721778521540575510304842624311065121089323319797744587557572915022,3723878398533872721526152507216,422939670229680246033928146722003908778737144117342369546286280530,276868955662447781113245524,1911609144309572031849968480085,769327529750130863788013022130342680227824264197877590,19311151792740029461037665420947289,51628696565448350753615389834129227435368890115739846910324590,1101550599175946048341196533011340173444645951165181807,422942885184771350830245146860220115273582843157246658404698206064,26861486087154142195570,220050180064157421639511923,220049884916252242286620533,13381438125062315066534915663522604092308631420,60266846750839288628359912811319301046635810881440403557920642,51628696565448350753615395815898884587241694371222378839191456,3464767858876300311786741133673788475217576398725015856760111507353507,1904773562079872342975920651024956880762962088626562714823432177076313669313671100,12283180405992964931629128112204846510818753667705143840947008680627910987130843677683960398655440,9367552709828086495359515588845646444318397357885910331351,6752731923272526749697061114230571747120871357825089455108938122599304435680421144806721711911738528825028568,220050179775927045487800282,8118418699406287098013836232790984803275419611,6752731923272526749697061114230571747120871357825089626784363140619902991823549506509786032020442917692977117,28383000809648862766753313823020089937691980607634993829287034140327849950,24989077562165677968304131447336927,422944491803963745485246198166238502372277844766154347745365372907,70273907746768346352623859448480797649679036154570127795726208791645692131175458213966320179671740414,11240626495641619165619884694833391901434851327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 41324262255808434196396263513764300073612646471404690403645408301027209784743747583690299536961025459080825013369897210165091753444877920561630478826285124573692772380648125695398220476301586630072877293451831577805765184612628971088901454028844000662669502334918062163639316792637658536230619353341726616685740008804263576730238698424986126449157897480107941192084663182860502266678910104934083413112853077092409959059844093051851472776914518085274735129028297080219747823001391411316940848715815757535166402349159457821684144475460625987989141637038574511040376600038904478859956487693813087787292122313611034214947047243281711337456994896303580129251547391464294219585667387792187229312325568128357497905558851380252940143076925593785306494325188547281893475257211108072584635219139193918617302590545011816380286238764133342538798950967896712048425812572387572190029560426967199951645347691353433310091876737628638069013160910372177443571826065243368422200180462148882732422065673472106364280885733522675765555510355669419983389855445023186310258078313923374403984815524089121563808616129453189223088254581537299120010541640842001680753159173291693534672835325037410275440864333235815778866647926865037823255590656055792319242591733646884970424213962245197154738153845291731360782339409392296672362867272329352242509641896944023079855704599523821127366245135930889873583386684900105739447340379539982821680453320643643800008734280935202634408380159380757219830708592619602075662316499763718221236669592080412176368951591916245750684616785834126375402625213382240228651740158192436159993090625641266463104190397078545347800270627927137124035108175507755069743610262729423231173747372834625117311271195723476618508004611051190674095616821273436422220199213397794587689819828835384865704681964571150269541820261770452476402140981781279015032076662808786575944865472181998399251581983345318784398092503754363573994406041025502731016951594493691234903810523861910113358023565483746503353341264839354353918882469061916420826068977926687283723296978426776372455615495601016995514463559554458744292843854790177581346094018474510450654514607008110771168027568694510076319186370846261303830691221201539642975580125731613402725672818140357889444122821654166600391945192770971959873197688865287236906025237016796274459185241632470099659706942648205136156167785481662746257096728383298663907622962417041761032069672741368675247898124189939691456766420242207637272809529813748680888365017843865426576838255705031559725637922361580945031790925346574340859487899328103778767531125728754017587957526446829348144649429433044101414757949238433141488160072750367532632136056947971930038286027948339939032683925467576073023522771350960173050394352501940629425581932867550552537537169787846734823388257170699078667775787048729162986628896057927555953602367440988462598396546409878818278234602141236571301022380545411421781218508210657693727850158427611467124)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302331123711956879103441141861477958418909735270655635620,308310325320560923475488933,232516304045709653981007917896962638011678320468701701457050008328387423809704,232516635369984093960353261760472920937511508703125957172043744885362828947628,180784176036588914836150370941794529454,3464767862091255378935330909004758015942687395859521429751188690743476,120973865441315638252961799672289472695,422945295272985876441974869359313170703528499508706448041867653304,232516304045694842832661571134026881415326571305640164953254793405846129389762,6302382013201020709179046476494744871335379617968618647747,28383405305945692365977788301817069139479249246050812595742727991149113543,304684285605361614123315400,1350356085163768719940957568315592927523018,20447016290455841378974566117945558,28383337892912577231345568232115030657803918186968298441345204859858235612,139218647145058385238069830888149735989216531951844,299846662640329200445075685,36602375751213969748198,680645826161727560357973454610199220728039,2367221859996695764190116360425,28383270488108994070909964307382829526891932028045137972544144549439254762,251482546468226288100487404,1350389319433654664185875243488006183399665,1904778084545615270241737821690697467216192416705722727281025947864332829575524595,166173459780896683451999504693614686452,422945295665436447623941761353119874983096683787003358882576380149,1219692975449909734762021542517753649115384,232516635302577645676300671536146392643437981126405665221001434009616953028860,85080896432393562272676918573605040382,224887063934238855846867200,1140483179039874647282862383534287843208089793624322308,1047162827238336940297132617261025114927345611132237581905546971885428676262168437407170081065,37549652368104649794177462521911941926271873287947046692814718014292144436,203122561267596486662566197,2139420334092844190245998309740,28383337874811424498985838251523960874975353146331078501891568084230779246,28383337886331563338278538806044352586991673087235576807545329713067766189,44999464008943471166658976252645661064545793800564914437042617,44999464008943471166658976252645661064545793746512920668090810,44999464008943471166658983564697722002157477222792980558426555,8578349731100034769870622223077274028410532845155928423327571357604596404805779121128267316900327,8578349731100034769875148774910171249004433845550707141565753228699788446251292737865253872382463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5637724630492051615084517759608672998203083508294789919580837775029036132428272909027037169458594163295183291746167739879596823581592059675233830202006963024336767516280429770406843281623357755524777274664267400084968845447780451968704867411272907213312037439764353661916546492134145134628671669823704936669979760689660034550178100136558499199851492586550682397512350737405408240899316005643274547461419233341777013441197936025074636047057097184998610723721304315620611332005321831603688369591222956521072755924592051415751923194388023691839961846809632959704496906900121077794359212478526770562725797773446761554275104827160700997593249891597594152574951053023605058987147732502628439257454629342684532553280043462852395783591615686970038891263252389740831368143549077630118567922179972983584224960291507570679649763112399858028604407068092381232309351034385197057947975669355174195513522496309980601688454071714822705324563890873982178191783170315429043494472044964405564792730038036633770118762034341135447635202296768089852800885599818683336061106995047851987252664385022968831783330786153954471220583147824491014910553832975763726338691600241575014930785357702775088188882675729539130457093865749852233389560469379085105072932054842762686713398600247339516164946504203676687502920053680907906524810054099027622912643543491364060643647758738699855391190183386318488283942635609142995698868146397634234188233396928468751888157905070053162427137963627795057057948205319703289355112711856020469724308625796153090549561594128816331856592053851101645872732128057276926889755031085027148586166875983102569707597443699468814795639758817834946582638551988780077598927765695045648111199503541732568431131464978884360215377578015651592775632701875031715904628727052093465975554177155946964790567129912173959615670002229492976533565740234744740185150463616853445917297053301294361229121864812472219395986221980124423725402435567852460554268200725762244435140618923962025960041093845154845168917804345643703341645560894862541261065585584855655602579419019386023715930685876125645149726945064919351486202566979657704276063855871582906497361077983839564423880677188620873591598120698190339061165428002246043343487537043764993904501400788846256535983905067904540301191126770254904236207723140791400203104989092557548434973293320190524679082385823106812539695260922135912250812577894719521946032154569611674532386787395959624158934958269384003115973591243023053544625620409312465201226087174068230355291011446558510158409755707196229707926482077009868011300383682671704173397096225764092349716005844940823645324219777422226585109760712958808234780177197587204263863791240018776917622484451832659869144138449039088579083119193139483736035651910269743616994156672936491122907934833008165070463751460673435883244519342312407879310464876078766469148507471489341769503770275218472)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [24339961226686310106265242282013350,3070244839124356398572515308201,6302331123711956879103441872057969309966027144924069802768,34978215690567396078353,8296824645043796133727131505009199097336017682,3367308141019678094922330583843,1904773560975485087706980128402183085595874057052722451081486514603826424940507950,28383337886331563338278539536884396011972945941691994877487762720503280545,224887063646008479695156131,5493098633904232254811927907278777561581928880013649294255,147561671156641343425593460808686711730,670533305214833706524058223086845359566300059298083763,9991561511372791258709845510002636317695390646,1047161832409716679996552708839186456396054471826336490952567640409266857659335804764435428351]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 635846796548837523074679960812499171278456141703688446784654297370019180605101782211538574930610352512072650379602247212310386679388812087548867440442695113579543148517311050663610356141676958258973179899577871796655212541929841798209791541618394561985720449861664333227082821198782257566871877953699009559847553289138235720101367780677960843835429366883194865271480186486200401774803287103313925695650993232130684334920448735299008166622901754960933153653170668144250605449884239695963437872419977072659960759967182144733584480387752249790541943225899248058330980142072406584875664943702158892042350496123453809523925245381938688101522957621181699206866365383581444507949994852679458980183304051454756539820340954958069410839217298887094422293590009149700821925036866897369549113725249378786559996161150504810776093876937491440993825388502515860264993314862281364943646492762380072010187858859630710561789535656905326960791240869733035237401526592329002142682704243625721193522682344004629570409714535253768102977700024246897564910564717087746934066197095935746387652072223854647338309520795417027196955075265028417725139994832128695890142474544504636222924808600423386842656524040338338167878983294588763827687121539766787210262575752838131467852849771033892995211374681079080084431822644021696191473142227965403659663242317832932008581074895902223576002953036094395975713843893084345099634820189493441559980286232860908613192486669093770753037671583338270948210185750765274633784015388844778611019404581787917205693222637762996977909446555400022751361975994559960601479761280526292301180817735837429302543799078413090421123661882123809155293195037735381961872984704042111903374485860854615987805502083797271019839446896763969845227188254581820811700611615221195078655870436550718344052028513050425939116710239046961455541705728911603257296511405853619780673640468254177509700151083264097389639552284934075790176883823596248938035654800088228294625353662500677269952285789311648436295299889477236205616651049173025361063322921288547148996024749851008396515244915627550367348792010129883896746722646350081980097723073207828660226567300767281177513498785868745262980641833004933418462681359682567045049602252911856019700539385462504375629217296642971331212699626206267542607738949653131719197406235372953480190903516020607384089501796471980836829639814438242997424379176977655977087892622733388167524012245737813066667242320577418369492828700865908098277988861759597523397595897026911183393030980622766272471675878988605781197415021733468780614465978255340362795739193483152625965263572319344733268307505408692210813429133546549820497987081435983943900577766891330592096201375304612339524221700285447752011847796019759670468570003886255241426788726872278276804808751630005)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [26861197856777990485003,299841055298357802517050456,2297893584083135722607916266595,36601619159651918197862,742384379817013259361124600756309485499441136452580459,696982703574227486887171208517129172661364,33797804220431612359797,11463955215391910327831614854789730917100762231,1350389322679097706807932246681581998748855,25385530366486105470173,3464738239794808010415100067346424374115097401819000749297778210551075,28383068260532198207719324196533223974981890256225914703585963155050378533,90623093402717037508906492828180246835268823987504,742384381155112427086467019800443235008784228450743609,2456293086350975039905994552635,769327529749994736218681780012387446096058316756792729,3464764572889749876893053957823851066993177974578580156423267103192476,1047160339407801523857131735021114018947206616786384185617180345219811633345916314261271524772,2003734126596846801971747586622256053958056,3464748112821882185507431960970238516239058426799280410698387543471532,28383405259865537590734716465716831315450490011471313578423964563683325359,6302382007352962235376913596387906083587667153803798033844,379621155166037741365802421,270824768637654675441989046,232515310059419526151337356728007861006987038104761306636264890032394377803191,253897314512530878958672875987639088571,28383405259861319304784798104257443868524918355527288902971555477479667133,769333741132116751354751035451777933405826207893337534,9342835189075511598289870244658963349856389806325164258753,1140461618768244000989230022403691457320455747999086019,568766023293514711791027405674259026436994902733010382,1633476334599445428892840872563091457881553,210376116743724018434487763,17038716781478371579774864499971863653250414037,164839363392725754119138160574958319065,123632970925555930530426732605666145754,17282465160658403144902193561941467,3464734948785668815146364281867165751463789938528652895244524558398940,3464734948785668815146364281867165751220401023284832850157157542966749,21614096199573978448336037603843944727788870618584542087434574381477131231592002500066,1822459324789465032247671535076,85080734054267234994841383487504135653,1677076346956568516946492280118068441134568,921982472073781580200293771307044787971426919417263598,16994518233262443478779366997350288432764990964,921982472074010305783065250465918921154780337158927871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 811967964302690382841378388380166626685739171263740885864956824292231112663363153428419936753367141719689400245366464031915682215983671570263404835139835494788876246914122291853619216291178926898882882208937304239727666007011866367131901462575260183502264842443652803075249977804880832399824525401456953113469123670041048912641133097955936253277040460883029053136693018481771479565324040282299403131444432242138354274722273760684486827752508634230717102691227551189941229015016431160399878530694884849471004483578164646523086936341547087169755683499550874364540902341724822310799336349327730470836682150622257523922547240617040316695538830747971397422689642164304635626585616198664122921809322649726243007193674421703016151089338560581738258137843337566249574986297429913034793374185627577690152713265103111259248776965822461597157632193757575272195557034547826369342825905366711206400485081533505303973431452492147038869058318709230638767372637654056722450232662697400862891710867878708626203820983491878226166666396811074715321101705751890686400199101040969986903760911054968257380826075631460919424931463391448599904600798451362578963110648130377291040210880328495878264433767180440451692764181016693977992264204024653630399700894890898706530953049656280847426459406243779422436299336053826061223922789292279092097924340431705290780399909888789953532064313883553237641442610106319236362432855891391831979519824421042484765942300466816036074686767057247696478459587618748405499942317927113153104270439382107688851462444942343621551520620074826981914178557378228323689400706351252724442911510115588913874455586669193826229046044934372168893640308867967749081893286018705236906144925191717069307479984554413029569236808270202494690179250380990299965958807377725634220665817839422482705060743769317868676830272468007967782344031722659475156555816063686383166056339552954620935417594430680306494604588768658296986312784791749206454509413882657815041299114820520662601845279517643783055895997047483980320412420586715078639800769429877329894430245587836695931020211315300082113796656040529585916462031532318975681593881378553471659926685283235292964620701911128881107508254458616032612044688973170797463135260862240683250421754565267251668745640727766656178864525675306280754175206905742654520236480338762640181979853318340145206474565478036156987689016806702793763326140491444568666863207076277804724933706724597948515961890155363131166883209937833568787671068539227375449964578492573561261381653987719596481519317560300212923187853390770606063407763059091071626554701087837563114643531475784215077111049908715968785875820430858343952801277400773588669106263721963089354111858736787392537909309189158816956091510589012310295630484887336337718805283267629871229337916868182147842781871860168639403444000830110365381869760627021044680015671268921405278724928039657641807592324191345998809858338399003048304589806283870256452737347990910002327210584207781)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2109692848188682590625582429699,24340010752750362258767647353648645,270826244863569326593750577,1176156773175952826207306257931134449104434,1904766323307124375562867262137002437726947919715104363700397794564923363954439830,3464749758326684706000743676589808767374945867907623552375927680448152,2129514395926921918788456298137,15603897610768234891114829197563851481961123818504331866710089876032765842927226631932,299847253404458927903127294,81756933848534357692519516704634189574,28383337873164915360187683801904647747707404747043538092509503255985436424,2080050419339258450841224575544875944490856,109620741185852677763040854760580628747980794935149,1904778085208182884974621228445904929264796779879337206793149898633013209043744640,769331914433481477880590368025295602283863350772938631,24795018356953785481098,3464754694839841733157476243226381351248194376689883765917791970310079,127827250696104855822763267195893008900836356436074562241307787078727479171375212856522705,90623093239370866589175630108885906717354083825622,1633471016713787748533596533802160083843033,1904778988066615097682042864882318529090451939591327162731824381926542158222505958,1633476333625770888197088149050193219827688,109623684960442133995585753285137944288245161539564,742369032890030069445776925571130896139096886040442877,3464754697251131633725906469221615584434521139859723005874519815141374,6081612839460258931495131233141108769283637215888946935807]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 32860914934240137281797889753621866029854788946038429494438383962526440840655805848802803140684431611268649789641556093384662414763166091424985210470631479033245637593503178525126281877216382419987659880362711135418709794529729561212887197527165719879819731864624159548568880151233723520234812048388877911813675633839998394042106496485622620836560472217498393748547380941714080626942013445477244880268852749541709904046593179060963827368391483091748677354744692341929061657814085882829494751324374829134169832657712137936213401201540959806175502393180167729803495933547795418062827377823005835865383010356349529222763758613961457268085316991181520100213370527809421626834500552909768810336301495450395031864292548689585887487744342630539932226062499788903064667831524773881929393098076921249983667430196764154031257221475994543869666396038614385742827879185133449848872007110439156603985685992421551879766981881670021456266103071851441898389817227315174401652773023846330489092392315675129392315970508874170037913954497238016944722405160756395148361774923021416712806052062122466275256549664290165497423767279420485888159038411052900452358546921437319600386757591824794642581535957644308571493670568870152443874776888207132828636205127446987431826187997655274590594465380200522554050080364569654259598613083352747181832494284710325478115076436194315668176569055685780281194901106910024029736904580305814223585897138257931993259329334753546463597509405600477732920554748188558787908841851745074889197866402662137323445472132037033967853355318721673737467367349681706996433754157931592519353823812606483836685657652782845762415977643846097007451146112702820271845887351200547077249038523763931751202797125387635874362371929409671142286012733918179186890161984433735466017749525259514408330204607773255925670504087211115673403513040527155413043674296076474145780088174141439382410824026443438594046707116554148992208650683451889411131513983825085534515425518031256050259574751923163988919331073059652828321361869204830860848186312961767486618655386676109006975667268988228962733277599035132357219381037313356448373460179821621039299914471113285813112994968910641045660951989902459405704449459224052327347292574996628825416821567946055105198423730977304941741817245447721212770134822661728545240551116446604835545478202154850679998126968705117809498360813166560878959398543201023808426955020013250461572887264895853878526266786638187810901975599950407910396526723493446709647276846177265509889380564880616722897667460745358511824087315277746491478172232375389180051437210809581028463092978201124999701564776928149184009068776102995429027661590496036811042485010307158743405366820741725155891490303584379785478737403230368059085233522967816455071935940698719063524505918824737330601554218526199873633797568401106135474878169664192936)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [90623093239370866589145905039800258599072443054081,8578361952817901651578588623884828624850499508014039594793755322914831267162534666241257252501531,575683852228139269688104370375526389779021513973761287835438623707395309502998684748034517111374817704027,232516193550345193765455294086296277605756397389990410584094575125213740447901,51628990840523216631389833576864855058325913325738231617730806,256317954436414716794026238,28383337873164914845242242941768275084362532602231521213820905843288881410,232516855888783927744919725577184111789899725096115872077981571637675959171358,422945697007496941554919066170605433603806093970320344178696567073,127827372120324933912233866818084115696430514709254528077999135082525380200055261808474435,46773628212527709188357971511901787840576546814356,3464721778521589693208653398060127947354940690078520755522641430493589,153193771239852462306639750129277466949076796039200304353205652063003545336268320914454966,422943688334941617817074736719311680380812283747900817342721341937,189996540651794405614732050948315250257957187898894741369073979574420416024572096731068927]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7428567051998177167062561818606078859543411609649932424721306252430677179728205097724310325865194846952897882894930179718687315243234468627109597469689601168683298059248972258393348285691570940076880270244427904405346975996785726220652950721352043765840073256441272780981030597892692809434182728253977536376434843401347848670677543784891145246493149871559386758133941859960731801564269993073755580445643554556375348097431737844156088612182815549843381391595353802236846232474882554686282467183949132225171148000781914351438823492818918124350588423169603075904027266244925791531250293113411009087746367930562370274138080751904361330324521007082197755484941620447959468279784005904341868035856927143247188233407913984096976642353165654754358008785147696685680895239055811952915776208028881002666735859798269410110673494856640303979765452554086465726719492488807227142663052128976822797740322221030562892266889224123210365884887456471709198772331342302025278471755929712276191707617291823095886778272195121183113060242842803761822605112564754654364176182347256571623991529001379942984360440241254851226035226902346296703140703220304262460938258961291638925317412940225389070547570822420733143981859067767518149750364698969171138672133841720423072937965215629377276620239247177306963925661770469645638486164648355553822377579484982838173347495170352602470711722060016896082826874559388810281222581159193699518316981798208747840573410621000681348416217094748025509630440154691439300942156348789247796218671342850714666466126934423886753253953898265028693430939065554360372890914291337381520846688945473202904954378146543179685062569486226398513393832384102220655389677950336679193526101698954790968815593869150914592099556742918537064029540439760576868651567781744085377583695373216769502140360290819413417470088483781876995315226831930993319789555775818368006913275440468897831862048123005534399561294621773568333847056957687404568951183127306873240598762902889023295676258665624084288484269396839911727451347178064018686445453515985655183186254678727852936468937615592612731704944816791323564968285229952287428030326185834328282390584568314398108643058935119822449218808241552195851069143213821064573534196096268936596931303547943207213856625049640580779078154082885979393837745896453188324759538830773183453615366574234876793334452085356548662590084672855479159525926917696274614034810626785605855045369968080041103503233256851502342372114861634009749401379218205829569579344695035747038258120588451948329087204241121775205884709247957740433102110526027847965553497395544871273670221540976200181442036496278457384979769586912524945666537223507761590000325408240958209616610692002702017396109840050355274308082891338610221116335791881569325616612425387840509279533577872767663561937631182848356)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383000840915257259253695362214915598589177641086593545863406922588928518,51628990840521388371637069301703692864163675396978507643009550,373576822404947621430344270,83085918475215905487503445102160296576,696981373615975810048128034555024592485074,2387025268239992790898501237529,270824769124043429829294990,769322778486967317447789150186086697813748915908557769,1101563022207466846916147663705661839958233189015272395,85080896432400815826639827832340397005,28383337866582896615975377705446321006262310581972017910383938478959672308,23139551551083913962795698568767741626995867870475192416679489078227268348425722414752956766944423142185751284081986594028543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5265919450951593542769470501544733867455597917364956596767999803580062646027411462203764624403123991020394900536958958217019172472180494100335717556722256220293239431390158111144521070608531452093644764684061584860743437848817293613189570505282828237170515482924426191281069223739862042589986062942181282037006709894706898671025984427665829809801003932937210781736666499700216590849762714341873171822463900947987406693187056359060316449795803839579394087056819582145552439444769497374682133005725719344449610720024747089798630783365742022558313490171440257908659169334932529235648580594424125318308999671142064158406569729896674292464168666575835962913426044195538913641580565801223291911842342734315545463343697628940890516822714702943516837684683326679332560197282159718358382132883415542621335524051567634549388870152130277392291287261977488860093290758957328765003285466173759043770231615043276108922228647017101948796273493054652606195153908015910372286339696476879349339050683140305711665231215037023231856552568662163715445930713565941485145237767312993777701692241407441487260719680127297137794270451146118510448220154659309044426905554906334662071970041467424456685492772682813376939017648642421607591830305717671917996289242912907403662559954824877532541375274223322543510949855338189913512135791753269112543615387937354894910801637380933845378066883644999057658905958809789053229884417868517939140703778971905505536174748278210752957071044091701265836795786798605839964134739788940619921467356012459135688526060788499940204005665844994859133418195694047745738702856052117644581503560644244264075833035841758528241210466497949761992686306964955276977263414198792415576326883358947505721595693653114598450684273129798704306399783809293301433937569227420836785112759170783091798440887285039717685516083281940290273201994504586614316246250917489851640493739932456311276216953048690486348352760571747892312829423920172731583753530688626592809479399495944235646879083737897607257235469836220418299834851038832307956743674375274812318174273870248231112250091790588962774798205170389871420690977341366293895789338781175145354246832979827144654469156662411982221535354894857371756751283538393759959553902790256196847751670316593762977634600899951668292532115927238367522831197307513853091945428020967018815821865278848576663424004204621142042713753248442437359193260397782007739381959725281742483887421574761351832755163465118769711835957469995553388683354771549715169902373343797568014143347537751086831996363119385168279118856381840468248646827820678976723987520697519075723392937587559488904481902181320163202353467332317761012886956807170749383985196673023667907041087107944274636242506706569272502529584074376759042179024644881318878877142164658780149700510237957198534090283311215133037325605358840159127108725039588693743332838315020544)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [147561914545556587245638548175702146294,1881894954818214500703236734204,93911471983272377618138323993488077531685479693569,2416739461273719729719708138756,991017908940453151090696271043806633409801,3783299521305122776650426039563,299846663108639773104454925,6302292201365236166528972391714957593258086404752969055502,28383000857370302930560439099084863736653188219005475499119959931633712403,1350391978700665299042853771311819269782805,1911601888835922733437440802070,422945295665397525277221146788612536739662513902155691475053493632,51628990873447925517289312187380958152350542976513778195807618,28383054780558462897882366302848512040258297520010423932572812208785243562,15983806569411477528863550913559980,422941278050567669917134666750230369833621798821186827858577374641,232513542632640192374001644568410226901240845233270890707412533579074803744184,28383230020207982629460721612025422398986463595104472897584182128337665484,15603845725056306347414985454042685493468032299325099070578327374878605443894957751764,30830530399280811110594751418252757,28383054780554646150302056275981325515251558944483347512226228346414710241,137389361503567804388663238689552427340642559704546,15603845725056306077797416223487960752826012952763680187963338081223105009618846924281,208891363137838160661910780231979554975765114209978740632129603409563078709403833679396351]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 563053078092288143625415189107034022459388523886485473672693745719866126939733763468941992835141595375913352154679650307498260357002073674456147694604838039203389202369765643743549979078226557487906978959843163414143064025320634402927567399395220770890646788294865418524299173275559128869384781683660516202974296307910816837748253886873651893133928591209981704132799480149925709365666364461467791245912789171432282176540940889049250134685138426724599887684776840827866164930654105142653089738773869286084723318372555463617616890636981101431065728735288676466735903749515957213487302734807980216771477022601157803304864461147574174266172165448451982173804165347743289259730192411190166252496605238047738463410711096908311223045571325890987626838119723282920394788168958812745420675458834609464658509516370955720234621417974181437471860062542586002046504624267377935926857897208003446072709492340822375999130330325794497418360888072578173286535598351744787922821120814901779886876377823444743316997316371353665981939305679838814257061259625897022373358600766955897829247320225148053429035017282160688053226745613222158294489136692108557166892280881989402071344721423173261210946822246947183559727730959424314053924754120739042308209935929421765878033044875513230545829767003718041989144857519585309289865213946047810071828440971547486533270719140855073929340261134739815385635043852460172045381466099765262339869566090993119131044576838738769075116620813683177225116186712933094591525633759218590741556122408420318607708902432737206039852488987605392189184295640310917181375053946947649770261861952992967847549614110738967634350364264002628412385593276015337159369736989031802807315415328744766425747640628877409383439529660220169696074691576561783728493117122327714104735332019970525897915887915946082892505252691301221623440818004557328336309692805901438480928516107315306098673283742445304540637984562792923950845804145691920983873172978955460310012215437884527500134274180369931257032260790455082001750831509469238951322909347209186655214863656446644669665327564757331409566417617561522104202012232804548903571318760708107527225823910898006056431945793305973242479397160545410946061516050074014492056273328068096760096420595860952703410962581324412729195363969035488325428542187746377913646532715695571150471672816231838175460227974412656933980324821429683143329216653024125994979941095936155129294765094200691810991133890513099779519083675923831168029941631421455009849916940541235909862857595693379374019679040658139603258401728295600780026553467014730750870452551046899798060573665554245673656898093849108941337623695050125315237238994292541154605695315736472347377128007206033157340890095101128409767896799719846998946629537777735666683231820912602093679246442739193885071389611404719037063721719940057104759399201109603469589538159210482987785736281580301456640594653920610980399536911483479793344)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6302292201365236264538935101722004044984318549854088773329,577740738759210812852592736577330068018700266103193307,301058836564314606005337820,28383337892911974629587957884731063560295331917129274605177127871297797855,10421538441719040612388050029858603770456521618486660841235,769322778486967317447789150186086697813748914834554711,3723878398533872699523302997848,23041728506160583048569716004274009,167502525319324692124102191981284441948,6302373027886902457975832163336015923292778293423658155910,19797890041791246993900453969018759,2971186667128732985183248465801,2466271569954772120498770591626,1822467786679834455706182008719,39315811913097572873803879330907927196637737116392182551122463792637886365,31584104822205691117470,10304702155317857622291826936692639,3464730012271481915066843695730198312660912965015531479220560997007264,85080896432393559910628975008767983523,696981373615817339209939120385329359110053,1328605934365413116476380148098969326763948,1267801728500530170732697534382,34015270718762419885053986828679171649154392910602617037643173696637190073,41524370744070553408460482959148356046238339695384681603929857327876816881,31569134927394821630174162041519946347350486916040127394797441182294679806920063632585654324007057075821049723752896746635263]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 18086638922819696938960472737546629271255828004757746390172926761022674092680618825906856521737793205809511252539362181400524224446815678256734601794912624013988407242432997682284826949892789383570930880168929581129810308337884928336045246279418082311897447497287654822808746377572712740367805401171131833025863993848460702981753997694936738101608958932019942806858962649438350559172370213383841790295063055807144026224385112495614343290519042731716237100192130796775513050974715349631884779705507374035171473095694679798510198579506449139158383328392647676996612688033827455310034721322860803629369555258197519830821673661465709549490947391253506702690087685255748179340114326190254618306858594235889167697253078171365233872869549482174629399193678351414915852034939509108094997940872800374032052929452437386576637480982875288008962828672208694505101789554385780441341116443277491535171350089648863127723948716696111859283598338898382175504377831118018260996959499894985587250161170034791666091872796203866651979964901527285131480477752446999452832263677006669574725391231425973785462580375559389427709331298211685995845280279610271184064551612188341760416512362714789227525492563696937286514127698946175205170576130749132961367670492297930981056348918903879833259530724930480840930751788134344352653540476936349748299083091346204131328554354732662531031462029534147352630765403279481528685508082106725605334949699136275206419573447674794717262425229216263510844366946793898050739847089986751871856133778063921006520055385843489063904559325438498234761297661160087847642148750894964696648574722832966117259372395440784577058104845395366324521279083430206291236552793114384946496791123503097347849857872738268125674825132356126929215857878383390608506747580717252350611593774718522471065720484800054732668749851082668712385361153256068626256177814075289938286150340043112706193599717905146714381960946729149626617292043405521325912957034980761579322610240281468055327894336858709512140505963813576922599168151874691398198711032900672488901539888264264048818672462720122696604798249556937167330471947155894308473744605370193850645796992731141633610921440739911297034640653300053774413647603149643529587668648074126926206044537636106684383769863359783658897872710627512470256215374909649462638564166074019195053704897372758643416488156345748319598232229334815118395505274258600094094676660145094361224439278805652812754488389346292034881194979826693716732301577285461285059892462279658541108288212108015420644006560527266343481946664922239935430348186885787090559409621247481146686301982377591981098740098696035786077243385772955271226266004076906603813205029558084716317709828772984827008201523968049793575835541191383590049142968172814564838903655872766588914989191295047152137096807946341412784173230906738169846397892260060751167772365)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3464721778521540575509939377990219475652463835139709786055081659154574,1257898209957062497617536925913,671442195246446568602551803526039644969136207996102315152428941531,33832327020622881016240913838129372,93911471983272377618267069757573757080273914577138,3464738240799365015334474740834846817654528187950721786796604584018165,3050435389646198234879079268598,769322778486967317448600476284424321897499822980251898,10304702155311069094347716556538107,1911606726310358865399400907004,93911471983272377618138323997325036354217396846846,93911471983272377618138323993488077531684405657855,10385831774383895787981550281212184,459410260233473144847778091,3050435389646270299072333758764,11463802732333053908460519820971813399771201837,3486193911581033170746695663935,3050406367162404157555710804397,93911471983272377618108578373401095428112502931950,422942081396897359192174604101244642657214341738450380066282422767,422941880529641827549408627079430517158925957423936449600850117104,30107896884559181431281,422939670229698214468172468207275446131482394431274058386423300594,37192960029470448075251,275661653156333624854233588,34535655960183509008885,304677201370999989695070710,6302292201365236264538935588569162801601848863869994680823,6302307178469130849590030104074729622877413051108374757880,769322778486967317449249671848062366920918789118116345,6302331123711956879103442115417155858955928886254811628026,422945897874752474294302034604894105757457392037649180254633607675,769322778487005433727048499912850424863965799129694716,769322778486967317449249612426940481222665593960153597,6302292201365459282887268201623038335494615019616774537726,6302292201365459282887267877025256514553623898867210011135]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1105735037984820696390545478688653829741700161853221392106441187438044179338844023684217042024536055439657733024306667501181166087959702100184324788577853409531951044242215814730210112302556084361522788248267183649269083216563479606672167475177131467606764848263082071974246055432622066863356138763111578685153108229067557180910784259276680681598347036574495602229102007622848203814403910152298471993786725327677193059724379994810497518714769316970126554396786532924165377451410164939184084917999859183088561492337406799812487157935850175598095771700694383438156426787939252580285074404793991177193867612115764956612681990783463176518515940850799121803154905188847838457493618100995750291541865966541810153514573107470436517450050439730802493658228943356970815553106882133539178679794332061068978315467405128800592148834256957630267983491165292831963800417808771867363074176633464889828323073312138182580354247182469092704082698619923574547612305087110762572530350452602052178670775935487970008638154396949604464871020944217029968005634752510375502309391433113533321149955847205003250227831259303822980144086535069046559242821475440226768594777879482386230196725469798600762860773486039141919925008943072990886063353159273152981925738882707119705805270696577074756846844130689216335939896083648731999501693140060429115646550729523053678272691287184947067000418270955296389086517116254408117818496994943750655048981722614293246369288130314279876220499291397150499352699604292099343560135470559320709952155434622818859116272136247539824674898571413590694698020573307976416822183615072582502295150664744393014911477997867137620988163489219171984308089886397809064413125138479313324594801033778449565829468650835789514999406438689037513707138161514787208810477585418932130747984412811292247937631585096334681841264381710522851110111955384518261387443746912093202781459105335823426149536037240890353750425940627210850021290982148513097724221991315450469332045327191496863044946384980544444648686371906801044526620726016919519917137913739998963066700206908956684336342886453824332517526497762279391364847664814679836163393383179157599706265883550086360263395520829129081351501501716998329095924942892566975946426254223114026427514797997815663909162057909480356889286811425334223993929864683438823816778306461486021946685847414066714753985838372544880420210800209049754564029622902927618849775412105628503161445897163839574115745082996463142409371330918101922024785442395062268811643503679342569961763124422751175794100703218705226828144558519143073718585637475815780198671436148902302917626283407647148591267090565763222946611584682355750957729961135965701172717812991126500060318414005202694341802466068866373555853066188892825841534391906698994188900525414335980915914806011524063726153856324332149340774161516389544708291608401381431368436542092702843486973041674048651496631115000026846888037350880432775084426133840666501868664)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6302292201365236264542923759334348036860650459784866578944,6302292201365236264530293983785887304086262137344805454337,6302292201365236264538935588499810354108016432004625482242,28383270479881270343482618122756871435774347164432898269743512510707155460,9637101283743196108674733652195179048367910281764434756104,10029420142204863656414470491145658199374307497043436913161,51628672045519697122412011080060279815833369912651388567306762,51628721085377004830855478547165069380639769973360896452739595,10029420142204863656414470491145658199375172229958434636303,422940675326183463286614912121134429899186342186720992935896564240,51629137924164120352624952017799981846190895752685094555763217,422939670229698214468172462762092880268936106474146740158986600982,422942081396897359192174604096591857814889143215818708960931103255,3464721778521540647356263832174167623367602457215774407291685702877720,3464721778521540647356263832174167622880824624309692273990943560057369,9735180998358612995609667861932798836119509585587138642458,28383351339973609360243855941545369542652684794233252418966513579225137691,3464734948785153869705504323867793563893094548193779629288914605720092,422939670229680254804231424825948196053447895958633950327559864861,3464743177313036972957155088047635480256372704060961675291522730705438,3763492480381300654498920677945,15659694097567212688447393966244415,422939670229680254804231424825948196172291351460097452916259045952,3464721778521540647356263832174167623043272081324979438279101696328257,10004900213551009434680736938711253252437290490979170304578,9612581355089341886941000099760774101430893275700168147523,10004900213551009434680736938711253252437362557370374996548,9710661069704758773875934309498393889182564645911123378757,686227028780656503594101181283430760708241244441535104132429791815,51628377713584015479032156350823833657026853840708328411021897,9637101283743196108674733652195179048368865174637205439050,422939670229680254804231424825948196211910269010803890588435497547,422939670229680254804231424825948845318356737093112014048758252109,422939670229680254804231424825948196211924778187269169918288511566,422939670229680254804231424825948196241635339130118287714673934927,422939670229680254804231424825948845318350691873267770580099711571,3464721778521540647356263876786555032106666462120172470303258705838676,422939670229680254804231430271796268567658738126012026706917081686,3464721778521540647356263832174172940848008097196216426714484952941144,4799293446423043563705532916914320208752730071204640818769343084577369,422939670229680254804231424825948845318355529348010125329708270171,671442195246446568602551934213077815699951336163329370569364390492,2416734624242149630103517413982,85080896402656396549126194006313976415,51628377713584015479032156350823833657026853804668535738188384,3464721778521540647356263832174167623043410751161118550511163987280485,28383405286197628613111431275321219547536472897230671028274203153317675622,3464721778521540647356263832174167623043083903556757312640576938721895,5675491713105439357032211041204822409409881927021995489233015080272489,340167645135425972517722910976699364777808915977311547751183204970559378178671,93911471983272377618138323997325036354217396847216,23042055367062242984571076682072690,3050356800613450082207563694709,233347625940132938098590326,224887063934238855846871673,10304702158944044785323150825931386,270826244899602522196099707,3783299521305050683868794798716,3070215825937757376390993592958,148888627443287424520563496304080765570,120972567644429796786834375879060046469,422939670229680254804365387189487832976136555491773030752150241930,51628377713585842445412498448022706693812302391886246442910358,36750202129710532739735,280504588657459513487671961,3644649025913052998198540944026,2812710998254018736017188766363,41525058277018443173416124792013416416865880343773934587819603454145118878,51628377713584015479032157015600130440393637312531167978242751,769322778486967317448032539092868775027352027413529423,301058541290275639657808721,83083646369913287367029703097401131863,422944692965566190644345516668988701329657048611521996682014638936,14929656102436279525083733486224219,422939670229680254804231424825948845318365195588884228773179474785,343786147924092103624709504258220861898224267612110663104654316490721513849702,3783299521305122719464814527336,20284737160649179937807856760144746,232516856104530974804572504970871447098202823400693444778219896351784942879602,51628377713585477070003155752109641630699734252821747219219317,85080734004733910303086432145050846071,769324972122243753977967234061272357326581775162065786,270826244863569326593753979,769331915280909800077944716229024940149938853030577022,3464721778521540647356263832174167622069528228072891359215886054605697,23041778044314926414897535674631042,1677075682668208464557948565369922405450632,51629113473089366528536326221755872273396293482645561172313076,6302382015757979312565469509491683623434186111824941564918,93911471983272377618138323993488077531686553437175,6302292201365236264532288718066928281139067305140233225213,1219692975449741371288130168350422590079999]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 91909704570872544970473677290948651312726565611405679113025342997986769376583423668899470208202818335400653390678893789342482066458396112251860716400591861177094642036888364966417948539782152213037524697829105541977739805579558240799379046012589869959668859947044533646882664272300557034247592950682119019001578903516903103106350492687613018815355593458612238712223044038822191239660279901774051714027107538683519678928668928860871131148647413374209057752869481557368306476551578183421173991382497577550069866843888522278290203452398327754526052170006875550629021684657783625771940086512408213261882615067733668357730636217176016528615959110007518291374785927690926637659321659260409801556568878542384090780286324054372883231363484695491940172601844783253251464663321806809581947965569526893713087327315832951083794471866277507478316233909219123401548974780105156814603486102039158264680094065799679448159675986209622845097433073466637887245093382910440952474650682718180048388608187323249906375520293072635705025223490344302166327928235918126781485898628763439709439919144626525766016812833722100595866200838870950208116223547198205184186166181189312983613927574984777239904605818874175680749628693169406467607812882522396037115771107326198594699446714617845177753293650168934649285747124251960799829099311611682115159755080907607253326498279258942037094875241496087222399244976748574220322125569609812489483079712079018832154912580724815878204221142342472584571737341456208472656143224880060911846410457287017002565935168976782755753817509170406143899040661234070615686075763537390564125152993613801370575298210747857585998880842678045856256164034093571120951771806468319883682391837088414729482444152945612772419677177919929173622862603208211967040158452437762292928974094832466354998252258430920281079740442608804263920605872858125342976667960858418548162922731574454164340402582863221986717989963744554024339919052971255814631291371274138754232783844511286597651994903926718038075036738599485733795289842363520496780145056247366926070092477544532579547254087185407281834269275492389299086168854322873866664357521755586106903373946187714470168354492188346671758752172839465781173611817873791845129751019448804176370284161801135334010822007184880694131911925649741595199701466492327756263452029856183602474776616405387249341905970353244553369692109279852425984830441868109769316878483213007855399907470723095281599834601888021157264229461064557409587473994884044706164676030075150909777526807833004766712570629582603360693350274096961789338336512208900575627085091856815982348904802002699853907766138318181539287102143251680392505349062588710937430621905118425550281656317734746586247625244048887294376063916313125249761807435559253015157176851346208399102983521147860615641410075684447053110924291093250609732124407040045785059334782146510066142710762180136084057393677370476936380319085401107980249509198582047100788288126098222014967136210154279181709308087502972018174462118213436655163762464253040211656468687784958430205051255456868431621331019865256165114425294529944962998684855487083173449498105773331541660271065013372490455277079445263710717485963177596807919745831866701918068802089310329847355425452539715027096255690528175694234043013583155546129676758548345679485195108600054730)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3050435381382128947448821466163,27452034149688306287670,769322778486967317447789150184877771994134285659161755,34805427035030336991898036299482270,422939670229686241846581009373367848360929637644549822495460082854,696981374102783342633197795423546388792487,3464762923367724812463883913767766142787385230590270433976548561962157,84571416871330728486660287398171758791951565847121951171724464,6302382016489756134297418286487585984838092473221366072497,769324241371310741685168393449435483399291777968260274,232516303816527067233023738122529987252308829612526791355603059166318027261107,6302367043769831216138989515477773836538948294462578279604,6302367044865957427803613091925506931312556250427953956022,17526121473371511968435389931472061,143573987278221692486536657732689773758,143573987278232572819075323381236417728,422942081519589792104541243632088451856917779958662165082045564097,28558900526093807769041019041924290,372367600176287973696128195,1399324178291636826100267143379974135661769,85080734143406167983456963770077594826,6302292208673235078484164105285305109563398388276308657356,15416493386689754228425211498808525,28383000809648460983142513313170824731426882480824106005041628731153663185,37635519740046482916562,301058541308287835116979427,301058836402145420894848228,28383337873165919941664632209369100594074910100090730500087627634628543723,85080734083962072817891212690069275888,83767947849201233348889304355887544031767729926267489991181581,46383200172211110192208915658378397595503802477128681895381408558200309006,2297896008576269410524477965584,10304702158945668765415752420279571,10304702158945668765400359257490708,148888302687046860699404471107735995669,1238086333625290016694536684823,769322778486967317447545721625329253962302483468141848,26566248156187234845977,422944692671219277859030640909505959635010541379038042516140475676,139218022702418741039889079759904995301412819682613,17039479059177434318258731881480347349974762808,139587412920971526744002568364074438639161967625532,3464721778521589693208653398060129940953515731973504292900418279064893,3070196483124643542324197967166,5621571819771138077442876877073864791722001467803248494731334234588481,380881433777829061430224068713290749891630520760210332942229473313866883843395,84416120056309486946716135049552250180,769322778486967317447708020516239724457862861203391884,10304702158946406833266715662992785,51628451366161812434416407476709087055040956828017636152395188,3464762922765122985999636187386331902708510424859276874985522653513144,3464721778521540647359553593673153823963088145852152610959998711711165,991007271790141972905713090936153438111171,1904752753921397273168633485829204966374348541044381914730672830776979679928600040,127827554075069527012328102752879692270999675196465063690887118774597618102175764564624895]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 9132584287079245687134741831796171334716404994509064064212366899610993666518250289336849970939405567013561626167981183852011367280994471522643370155994607815013562187894105977355940801330988685645709233181825434268314634149691262039057863919962653265942362554508493260583184958773012682232848926876864711623122538194001600847761521470458770351476131544234502611554478521397978086694759028331690484775382916739275970359086576336860212437729683060052801037922749735966947156841379899619898937932124743603843073052118721332715030979546205536011144848391841676483913689593259074310249196988303942505393626638976119833456342903916503530878951039966918477588509469521541482357107245853016188080490431035153484204831617247402839751002341037750943635636725363425239310645306388969185948165757602787694264429953314648929929730747904437413727400895954955224849118339069644610420559763054786319056451760463294029769283494315544960125689233832064430858740788631301312753452494123723010221577943410554925756486439485597379031936436056288502975436209996324443763625266792389682392686810751085357000421178288989035383287260939984826614837696462440131100549693137181782313501571722010972582742652225474927500610966710123625246887943974852980722901657781350682102790028967164565919277367656266116069096407445217810816774042679760749921364256908759721320061564513288543518072249363495341155232469733367918263584618158178749191216084383896785159682645659745815690249689354976547741820143078513132596878111347253330560276877605614311046347652202720988379640217837209241961447198756270307824575251992897520008294916114784596055567213523031485768934469082307598675042808048260037644697344442685902441083066345758808178723111160575379402328005969693975718684439937636869097197463732875048862871362650861427453695889596453270651755531116795739745318331395152433062822041155005207869875646966170951788005454659168856280957008684750475025783034613055148618887054617829527505351668489430263366976188401114376991797684885089855028029539694340825270084938613800807588680678375312584476529275768660261087290971297631200781310635844473447400975696766421720634956382864493756766403008247435221096747264073118388150138301061633349588547000261364050045834995875701436163749634925604165947927525605151910289401727806614531306691633006162439441050804866360412697110308945066050049034532930831799597466434856798989174875656276778318251674202163806474898060661165676730730374321857909782836218565160490146921745203418280566401870208449015425705820388283329909968016729227445809139077924631078607121062665416040665635627969810848877491029383394839682952065808314376076653372023242671740847836992375647935891839345201407265162728252793371924140064196686849837086646106262418033362005025618088231155669309698271555764793917252275003008253099076000174698070091702519135935483573570532558186483943977432576295811200412114023918767821049487859801701816220419371471211064329745509750697134384862102214318147461637943055424049022964323501930107528258653567950857672395731368467178414863131761628715551497957344155580695549)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [422939670229680254804231424825948845318320464448006661368363927285,3464762923367724752597488380796115593603139810300863320110117733189401,28383337868228401663704137021585540241714746616543798270898693075896026909,422939670229686241846581009368050692909639312492820050442614130684,93911471983272377618128420473173794489485212207101,310731423965091317998471166,769333741801199005649744915230380692520897534601381887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3053578081743860901998051208316410360474854380154236712282459679238914643928516539609483433764097943485806088102553104227110221628861480013454557683808304586991992863244790784890916408239627369144549151106956112273624270143021752382189977961599567064163784609913117919962385348228247660166327245243756281407807780810649377868424303398694397340249317362684212968596806515814539822932263473128251724512019999149079686753852238831273693147151641602710988366364958007433253966499759754832179961435428346618499137073602914981850437887258532169139288284894205276069293478800632111506868903804151759228113454896205001111403931962199818150778262088657919460149389703767068813381851528412036514254025189766713631867372130514714409218756395107098191383066523660703752334870497245049876158862446170209561872764522390537630526435649444801566212023284857524145298354636998561575248830958902719619157299123520696137090404230647657256200422167351204865777920544002046473647001140845069591991813938402533094677040410376946266092350806042952832505600318673528530127842614242815919158690149304036758880526361165928157680798431534057172283405371577644324402031946320180249406325764884537990414832121408522432660109225011264410573856125020193731440254988450953231703941027747094356743285044947177406455438052241342254625526718015908974429223619250741762437079839798871182392217487756589373023209025712174040921922441637729388755744418028235518877546702199564944876305751792873679527995616446976722527472448801947185619794718690873370893131095698689509248233477707269083457486035505781890799245905575124466095413944237595728615846564085345055125258044221233056075854914288418534361098600247370120852132456747437134023914651483767800687569743314342629280618535268563116659011062087485430819237225192262762275811496977944480381732881699979456189199951321959380405948470795095238967047789701371718238533855286311429066681236625646193082958130868691449728494744384749223146587460322664067049575506138717392155351091893773754361652817099557394809333026030032217928982862973138114762647686632990680898787537192887602783712969884915622716393858936738732238462382447094996818114235896268857757854218506762262922613376812226187269109399529956020347496214019079947474611619481551970429949819752351444096396504103510759376573357661427486835242124557464684642792220420406264798864643284816655931132512681494249216608790621299220492200581901270491395300180981525146875443640306699873203974665626412911092908953958886821287128246406972295886477413483289087770387722177045589741022376846355412592719080360462396243624142790925853817321410809630384261119914547014270360997494832449468205783053606573467469633906634818558439389481060551007328102675276022544089318633658672602291488827493882240301905043479358674)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [37192905966452840253440,3793201830627298631186435852296,29856974740725743968921741038110729,51628377713586208043840178177867690460357477505482662218188815,16994387536916350224595834931628900198841829399,372367600248352166950619163,51628377713584015479102960341477452055277625148015066880559139,3464741530803383166504121323068822594990792027888806166976306137679911,28383337859994651232019901011104252530521692271469329422876470272635357237,585851250784062935022648061146767603607510993986791787320234821800,93911471983272377618286876800563542461308527626412,93911471983272377618108598927796612326172957264046,93911471983272377618108578373401095463297143720111,11463802732333053908460519820971813399771957426,51628377773454065256844229523855522668566682822229733112727731,769322778486967317447951409462918272396437129071872180,36750039964923468761269,6302292201365236264530292523293915333192554881449131034806,51628647525591043402027420297782045547999926328257729858816183,422944692793911712963471379486411941386095296509797224038518147256,51628990873446097257427657554074829888287792852028020244531386,769322778486989096850203808438162041188428549556193467,3464721778521540647356263832174172940848008115334973877568557926140092,6302292201365236204640598054777450012975293496124985755838,769322778486967317447545474034902954951212290809448639,83767947849201233348889304355887544031767730034367078141184192,10385851611652392138856957937502401,10385831804610435425213651778193602,51628377713584015479032156350823833657027001414658719064180932,686227028780656503594101181283430760708252132300129168072679278789,62275151507237238413515561370743344763062508067954889608349896,76737593905568150893393220201894957645734421020987140475635913,93911472146631840899026024317234881073258912467147,310731128745075742011345102,6302292201365236204645915210228740339012503038917294606546,769322778486967317447545474034901773458880444017133780,93911471983272377618108578373401095392928667977941,769322778486967317447545474034901773458880444554201302,769322778486967317447545474034901773314752053747763415,769322778486967317447545474034901773386809649396566232,93911471983272377618108578373401095392929741719770,93911471983272377618108578373401095467706196084955,939944692393641673792698121322898955111563984313960668,769322778486967317447545474034901774071356793830688989,769322778486967317447545474034901773963270401699989728,769322778486967317447545474034901773278670481244408034,422939670229680254804231424825948196172274423989865654084656318691,76737593905568150893393220201894957645734421020958553173313764,76737593905568150893393220201894957645734421020951956103547109,927972070980626917086773535173287164614533788828748006,76737593905568150893393220201894957645733830725176782843726055,51628377713584015479032156350823784139418051139638068177946856,7700026920088712591709783009877188240273932163904302926058,1143479256414892537793416085866299393561011336863271148,9367382068550799669603664575416724632051804884780053088494,6302292201365236264530292523293915333192662989836863326447,6302292201365236264530292523293925006961087704244536920304,769322778486967317447545474034901774071361197245778161,51628377713584015479032157015600130440391866533208479593580786,51628377713584015479032156350823784139423659075979053332613363,467374922656936099987490280002638367169506500282795434958937278710,422939670229680254804231424825948196003902490126835688132632824055,3855695313072771170892187388868633134526204686596109565806963249957113,769322778486967317447545474034901773314752055358572794,9367382068550799669603664575426630571988902901252747872507,3464721778521540647356263876786555032350184137635778434218111890245884,51628377713584015479032156350823833657025230473175650788100349,510158041147287457083519478749129480299045543826166231502568376575,51628377713584015479032156350823784139425283056071649022101760,70711576239596937360110862355615597886274831340449605054548225,705973083468510976099960811473454190391988692951851237475976071428,51628377713584015479032156350823784139425283056056255859312901,510158041147287457083519478749129480378305138411740549454653671686,422944693210750507753259461932152447993195290993027948543125145863,1556451664237289687292726258958897256383030490802396496627000726639884661721507650049930447114,9342862139896945447869931022992225625051003075297810237707,422939670229680254804231430271796268646952186914270251369058191698,422943688457634058403350866418854491338204519617337990247733709144,3464721778521540647356263876786555032755832284977966149087827929778538,82964478827071738211118323309635813281424616353319740312045933,127825671869989295152776194091355418999139747544501071322951097513842386566859086222674289,28383000809648460983142513678635458829000392393349442094823152063483529587,4179214673078578848428191569912868703259075686615276053456769013107062,4179214673078578848428191569912868703259075686615276053456769013303673,422944692793911720271470193426988403496002118584986646368682166651,3464721778521589693207191851821306647132072086697755754217495464692094,232514647329952954764532281357047203940966445282024060758062277737099356948866,3464721781534819223513635001568580210422291868553138389160277155957125,422941679662386294079230309277996233384589488566300715997126347143,51629064403301968171899391229166179914341939177983135494883730,51628377713586208043840178176325940093329920243689961256962465,769322778486967317447545474034901774053342394247334306,422939670229698214468172430090332789896787147657248735996320598515,34977837337613913475572,51628377713585477070003155750811557510126089617243469400427004,1904750941246669345645671646314016610165297047365736164314824860331777574879775230,28383000835980953298746423159004914526086823654120620957954856474193054207]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 39137161595077077973223738213350982024495241261255689894240665129808472596675448187241020003150257990459766280571311570058966877743960202671290615407908708675068986685422232710744063657447752698573168011632481134321626968055856682516489149115098322459424750959468958812839986826900460022230179638680381359054121263223769033114925530953814440366518177232831739515520163608348079377625015463799208682112457687430073853372887653850955787133329044893877668219819574513182203501758210973023018955030576386171291566095740363430443153764542082365002692133114463104806943932273205364829440263965312066691845177101190349961982210905023864975337084045281588332186065699848800228467600380982164034322586065818034529461505301228715746970028235826751353383635703674855458461150050557043299247680669170025817142384521726486045474962224953877278577578610606426797789390606841460617218309054933216374838420914166013748160713430668128604430687267187120727118034570876851139188121398408707553406501396358178159779568396477176767798895484427797724668706433577822619549565329221230087570330170578591039335638787457464320924282207561424816201796662110917832533967060460308788174199687648651809234801299035078113232318421617378051817947212453226019442467974359730176533206495162476671196397497698925380740121219336132499474164120299204174715064144848088632329221668651095149134011819014445227600390698849247803939027827463849235534178801957641052631529341363910930750005043845918053422049600310335912060158027334450037423374699059309890701594215566188492674514820420283474843919419200182832483484740113554071313531582644875380058522359513411646821484615044980400979075140211087790635104963616860542471939124050397453754794893459516002443915448001599069867143369569294647215473112298522388191339021043489710644946934637688999426659583065394347938913196933568366724890494642363666060832891966875224105316816277683779324700160953927148238922231078658099254504958388908169828028960288880677786334089169170596886021077209159238957989637896645915739244266035657541201048260355824403045292590148302313698100488358180140912782538470255316701255873503294255786016452223250568856539106396204833210806543516353964964936639557023033655304263037664110778913453763676388850260061393614891810090551573682537412127299137132903385242236096156546692797675556763087051455065113697789082583683819451097972386634515620270118911938230463823707628532088200622132140679234524234081273519600126277653846744747240695946296472628714814807953631659143965640819845287761177796993707546386943213567735247917783299924144760244185766010383542871126951362253399720765160858373726000261294681986693425842499547736961637393164693759720055695094176519970404753639593217891438732916004646195170493585625455699777706982196961400316058453539748961292371812669220803912196439429957233352870954865409013671053763882163341689018191858504535468148152513735839652528211968315186702010219639875657465219546491903645617172361419997375639750450492464054524552077382655423905344753080111239797271568667341863179394012320433945952566806378238504363382170969098381285911619148237865147589606545193384300707706711115867000072152861379421069924186009480428606503791900360672858815041451114061716244683188103057004647082563622072266468692501316317660297193123892346428501082569064527822460013454592993921045715350273043620175363125552042681979570126)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [769322778486967317447545721625329253962302483199707833,6302292201365236264538935588499826070143671422183896664765,3763491271455481086051918695165,422944692793911712963471379486411941306863503381115220024458889982,769322778486967317448600446538800397956516541065251689,51628377713584015479130176947844525381291723026302360859102059,10304702155311807000157058976107388,769322778487010874921686877250423486121311287586507773,626988864717093087538113261710101353955932491634799686269772680191]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 12224115481201243214991254192565155497365362911512909800171957412786415071421956919640982084201918642583103699866500258210852988570824720587946553832694792658209917677998001035042210339244378345175401194210550651399730747219867316114524387464030543836489060333045827267748674583451858731374590959593924665174251946492788753738238461677768135566230384741747614541552828888558443120696637024454878448892180911155987939059817857810221685746612619063944448944870337877647582297133309068771144347757516271348206836781316574294339194209012621994059384036947974823596487488589226545084978838753621171109332990928422439493353050380555936567942834080466142728850287770438968660357918916185992886997759650314080501312743259159988583036033358737740889286868415117409794455589666377447498947360366554357534832440852903854219441254315147998786183503723292825053113888163590862511367628918404227884137791245034287368121969741722065710458660956367586214824247012471071285404875325006848224405660035367507003018706369549136985549242654414541679285087520077740232614437201306600203068290416052509931189355634586830031221015387950285158370336342365761167256308598923351064257815476079017287681209687775327839747728477934196289466538702057764285206075941215146043624917733599122178223187233377064589671115547408453542497399538926667342575949317390246630962332382572228110947819203980727415385406147262471924715454236066362995606987306300368544735395051516069549500384208483741011742416645143829201385286176513104203144033650385177202074852086708780084149455934897204617372611286474867736587462437874710636560510939089353090905266822497302869065832619005627364122604653104008522535356908258223692481197619524143212581867915932444643494011971723499282079065674403516194869354492978397709572966477635093025870572097806561350663184320968800271887177849677698116293706316668823728463510462853650276596811378722527026131040401141524561593617570098416112589899986159529521708185576450326448217033007900991126434612917847441433750621662805794946607118613254616391288280173664264447017029027984076599942325660731708017968201083923114930153634680548055143321842996918406207581311042051162033259699119849387591874968742155056933812241544506819183003275920050079170478518894743717321582639210891689853154379563355419193533771029976945969095483808362659044549551187105273020820119550303125343798275757980347744305244668683655206576078820467094128223973772209949381438962179168558634076292248453377767085285684996659552377159256077753156718708303997034574751470320779056938796415386904702093963817186590568008397303462080238171847285811621723814083794406893391028528041296796567651784513801873717070997177024304921655042440462042991126761048393746680312282818821248316703043781040049308889200474698015653755112496026248914688386776706726741925213930768456852545078539820318702942245037589)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1399389981974249744685122048458473315421518]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 335 s30 19456 (Replay.Compact.unpack 335 19456 67075086509711384278167902543839693063938521299507528595246844181648690539728158434573039939820393228488676014204149161704369153427820094325173696756208779788201958844263761774761724831123016449441542480324902312540575881783732533537793587871847396702823001166778606204365663580006037482021569523698949003999961068720278196865820244986523881369430216941783462507771143164634659970604363010670124511269199208012663396083240338327358222454374589853510714836917575444372426327634109245012523174183673489033862583817705348058467950399646436333753916108753254158433723957749025461139758689535027513640852570759440553320198885080062498280890921989721816166006503782885041080853240119015476898184043454583682554135672002136660908918635058880628888348874455105719736148081856792790874490207352399639298335647417192078590658382246263551483965409179930200986855305173473510378385882757112617646225731895152446599697848652420848894688544510042078716470983302750664068557983422991265147396631192551898228403113187299648843618154653850099890619587749536878592436730237993588154105110150895561824214861482167546231771273781875957231615356538064163073134336502034331668253581821656709845154091304989412537805851466407522422472284177997934267820527322438867715804876572380616257421121121977041520091839509023104708118071050960474788912662707872095289794245945226565888445697020001856646670059307896274075900261032439206630978114069572981705609290586071173820441843468408467389055834668618844808146620597402809605683457490623257129636353010037017775868641078366341772873450112885509436534554351917756134913087681099033500663115997265559450080487328503825632429786603982437290140683954278395506408843676436611998395431667581547172904221848001789723011083794981542538948847382710212136658121926249189185114102445498962727479562950896673878207391664680823253568944814576814493546434460883217527385020320208121530352018225441880437257)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526854475760611865618068838882776390790943187968034120663040 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19790
  rw [show get s31 19790 = 231584178501592337526854475760611865618068838882776390790943187968034120663040 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526854475760611865618068838882776390790943187968034120663040 : Nat).testBit i → i=53 ∨ i=113 ∨ i=125 ∨ i=127 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526854475760611865618068838882776390790943187968034120663040 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526854475760611865618068838882776390790943187968034120663040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526854475760611865618068838882776390790943187968034120663040 : Nat).testBit i.val → i.val=53 ∨ i.val=113 ∨ i.val=125 ∨ i.val=127 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
