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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 81923079708803) (leaf 90719172731011)))))) (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 41232692764675) (leaf 41233498071043)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (leaf 42334217805837) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))) (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 15944596496389)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (leaf 118208171548823) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48930482233367)) (.fork (leaf 48929945346057) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 101715094462601))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 50031738724379)))) (.fork (.fork (leaf 32437673615379) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))) (.fork (leaf 85232590957989897410068490) (.fork (leaf 102815008776339) (leaf 120407194820755)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (.fork (leaf 18143888236565) (leaf 85835946946058649289785356)))) (.fork (.fork (leaf 85837127537679366701088780) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))) (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (leaf 23642117529603) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (leaf 55528894275619) (.fork (leaf 29140078370853) (leaf 29139809902597)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 95119098552483) (.fork (leaf 125905424130211) (leaf 125905692565667))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538393350181)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 62125695688745)) (.fork (leaf 62125695688721) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 62125695639569) (leaf 97318524526761))) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751733905) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 133603213598883)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 1515577))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 33539064438813) (.fork (leaf 33538661785629) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 9298010295745849426076) (leaf 1564735))) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (leaf 106115691307167) (.fork (leaf 105015911243935) (leaf 9371806279240076607646))))) (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912925767)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 69521130762156212991049862)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906183) (leaf 128106595147913)))) (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 43435743043599)) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 63228026200147) (leaf 102157552558725185994768402))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 119311441649815)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 52232909905995) (leaf 52232909840411))) (.fork (leaf 104576584825608357357961242) (.fork (leaf 121510733373595) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 51133398294557) (leaf 53332555702301)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 1826911) (leaf 69825498701915)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 1843297))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 8302034753247350751392))) (.fork (leaf 63229100073059) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 130307497681093) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (leaf 1892455) (.fork (leaf 56631493189671) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 65427854647335) (leaf 128108608643271)) (.fork (leaf 128108608413863) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 128108608659625)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 9150666052579048063176) (leaf 1925227))) (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 130307900350637)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298240007367613317292) (leaf 1957999)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762365821102) (leaf 1974385))) (.fork (leaf 70926084202605) (.fork (leaf 70926084202577) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 66528306159717) (leaf 66528306159701)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148571733)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 134706483732693)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 66528440377399) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 2056315) (leaf 69827243696235))) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))) (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 139105067229371)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808625)) (.fork (leaf 70927023743073) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3408145) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3277079) (leaf 3375385))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3195163)))))) (.fork (.fork (.fork (.fork (leaf 3244315) (leaf 3326235)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (leaf 3490079) (.fork (leaf 3178789) (leaf 3211559))) (.fork (leaf 3227943) (.fork (leaf 3326247) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789))) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3440943)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))) (.fork (leaf 3440955) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3490121)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667))) (.fork (leaf 3342675) (.fork (leaf 3391829) (leaf 3178841)))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3342687) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3424627))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3416479) (leaf 3359103)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 11274616839) (.fork (leaf 16643981319) (leaf 16912449543))) (.fork (leaf 16912539772) (.fork (leaf 11274616843) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 92368640737296)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 100065759117336)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 102265050841116))) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 100066161770526)))))) (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 138549069316126)) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 102265856147496)))) (.fork (.fork (leaf 11274936360) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (.fork (leaf 102266795671606) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 136351925076026) (leaf 138550948364346)))) (.fork (.fork (leaf 16643981391) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (leaf 138552693194836) (.fork (leaf 138553766936676) (leaf 138555109113976)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 3, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨(m.upC 55 0 [54, 53, 63] (by decide)),⟨(m.upC 55 0 [54, 63, 39] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 40 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395867649,36243148802,39464374276,43759341573,39464439814,43759407111,43759800330,81366276542476,81367350284301,151738241945615,327692318838800,362876690927633,433245435105298,433247582588947,50583172648982,59379265671191,59379802542104,332092513292313,340888606314522,340889143185435,393666775060508,85771840229406,94567933251615,94568470122528,376077273894945,376077810765858,27651706915,512430675628070,512426378563623,58794086442,63089053739,55033827372,63089512493,63086891054,239714206650417,239718501879858,521223547293747,450852653797428,521227842523189,486039173369910,521223545458743,25503961145,21206896699,208931102887997,195736424386622,208930563919935,477245765029952,472846644777025,490439904563266,543216462696515,208932176760900,204533591281733,208931639627846,208931637792839,486042931925064,490440978436169,481642737930314,226525971714123,244119231500364,261711417544781,512434434576462,512434432610383,543222907768912,543220758188114,244120305373267,525630184984660,521231599505493,33021399127,31410196568,31409672281,31408623706,33021464667,33020809309,33019236446,26576785503,66311589985,67385331810,65774129251,65773604964,65772556389,67385397350,66311000167,66310475880,67384741993,67384217706,67383169131,60941766764,60940718189,56645750894,302267762492004626020765807,266113224183920,266113222611058,257312835670131,257312834621556,257308539654261,538822176313462,279308438048887,266113761120376,266113760596089,266113759547514,279307899080827,261711418069116,261707123101821,279308974526590,279308974002303,279308972953728,270508584964225,270504289996930,556420267085955,552017925607556,552013630640261,379611858025047785011482759,23909610725211147210890,4026765452,6174249101,36780085392,38390698130,40538181780,44833149078,4026896536,11543089308,38390829216,45907021988,120960507809957,129756600832166,116561923903655,116561923379368,129757137703081,120959970414762,120959969890475,411265404080300,411265403556013,200133935993008,472847183614129,481643276636338,468448598134963,235322603573428,508035851194549,516831944216758,503637265715383,516831405248696,101210296506,110874169531,379619974628471217820340413,111947714752,111947911362,102821105859,110876397764,3733767402735228284338795843781,295012141304800008190693574,114094936263,473913975381508598435877067,494455678061052546466844877,2367220645020199975997378334926,295012731600610359648587984,2060145022143449308805405741265,2139382855178826834701491671252,113021456597,2337464144601039569515252420827,24989077512599129068293972283920607,696978715322273208257674721511243397075172,85080409585223917500413821525277937894,2228553225847193157073919119594,102823137516,233350577779496902615503085,84567363823,116242747632,113023684849,110874038514,101210362099,113021522164,1862087914042038434918423728375,484784271504135513069195513,3723878398533872666537954611450,3070237586602510439716137668859,2198811231504886504404969623805,3783299521305122794240196153599,470277161668759962972721409,67797605706495997883648211980384342277,3070244840157428127491185905926,111948763399,3050424501049752422387882791178,25151356591633120091278263918104844,3783299521305122734857978089741,4169529558678970041954773569812,114095001881,102820974875,3080149578991026791500423827740,284125610047548079492993310,3723878399419406515654096589087,1881880445346907620353327534368,1881881656486534708601947722017,1733320387077744279796490440995,1822452069906183584195434549541,16815420743458435572145318164672261282710884653,101212262702,3070237586602492414317411733809,25151356598886822673028006196384052,2357267558304590876233798455605,24989077542822864908519858592583990,70456386216624323759461067773664432442,111946928443,372358007887384040822149437,115170382142,461828554846790351815905600,3050356800613450062417428123969,24177890131257704209623073411109188,30992789678531565876414272769593669,30992789678531565930457468298039622,70452816175774495827795735522111000907,479958604479581744309408078,70457359891139638563532955323616923985,115168022866,37930559510461097578836,3050424501049680358194627776854,696982703006230821012279327862065770959191,5397411943328352264340736648421506170493899098,1938453072505124126963317885607733932200284,461828407164757958756634979,24502240263406274219370601326874980,30506011848043778176258149627236709,3783299521304960605267365433703,25151445798269497118827035401425257,114097164650,4209150892753042071183292895595,115168153964,233350430241601706659713389,83492639087,261155133526676654000935280,3723878398533908723922275438962,3723878398533908688737902825844,3060299007143878265344639766911,82955506049,22068380834827200363113491885986178,3783299521305122776637540635013,84567298438,379621450313938518376616327,25475914764209097614608468057952649,28883270503974387380156560709915019,2337507665930509660763399033228,3109780340941191465814249509262,22717170333585490824875045145940367,111947452816,3723985993964926174641589588369,33650104151658132509079,2476177510334501825987165655448,3723878398533818651929728487835,114094018972,109799772573,4549820300882864046527025410208304708802711966,461828554846790343225610655,4209129124560900398920001327520,3000909317625070300434263118241,116241764770,34831632655246777520548,3050424501049698372594478256550,111949287847,2416744296976998197031158059432,3070233959382329738058779627945,84413117695186279659306161701256827306,3466348180898822679940456747436,3783299521305122770042350178733,32470161148251430588847,454574999821002989960434097,379620269776376397172642227,29856974733472189105270564448539060,127895220419994674564521869248765150071068923040181,499305255254843856231797174,2476113429001218344082526769591,23909772878986988360120,32321614270791040504250,224887063754246604966531516,224887063195659512342090173,304676167290359179633463742,37191554706249824997824,470287197922664710911758786,304684728561435151883964867,2416724951802412891149093474756,374785156793719442012574150,3783299521305122770040470344135,20852634768347943638010243720286664,170826406763652843000556674305910247881,170826406763652843000466531939518386634,20852595154266096137973493130990027,170824459503751488258199125066480751052,30108185147923100733901,32173968282603196322254,32174472685761461817807,33945288098829181194704,34535439789602838221265,34535655962384952005074,31584104809011551474131,30107896891158669955540,30108185147923906335189,31584104822205691007446,360275537912893099765469655,340930363831955191593767384,340930363831959589640278489,340930363327552033328271834,336094069753274360757031387,355439244338615427194229212,423138205676134613663027677,285340291935918021595533790,233350725623694065024930271,272040779628476411782599136,253902021312832249476518369,454574999821002981101965794,379621450313938522672108003,374785746963422407639732708,1198400920284492276967687262693,3070244848864345375677988147686,1257819624170995367112986005991,3723878398533908715125376586216,493256788495342665231176169,493257378863210619048628714,493255017607924786206937579,4090301392622498481251604566509,115168219630,4248735956100614165207198208496,105504412145,475112864947218479671546355,475123491568991181428036085,106578547190,109799379447,109798986232,109799903737,20852634768347943638010248283689466,20852634768347943638010246136205819,20852634768347943638010242378109436,20852634768347943638010250431173117,20852634768347943638010244525593086,20852634768347943638010245062463999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2014293515919180065116200687353762394106888263202706161473180426446960845426137819643709773223727093505645730353800001836128357662479695030826399656153822399710707576805617024867404927434653306578021651166561168453067115412542557868481498468709264652563108665593014385098747571645809301713122249922422987382083729753369464997065709288204207522866713020129170926845960458742053195018633632044948901766988021916695024965507865314844249116965828425099433485531761304968481019312795134860735970028158399049721879942105808089885180577332491596473565688253131009592730673546599595890403141225713923105091119787418521135127753637719273449111027635918910898682207746515007968955191613832539241832502943278842359299475786433464206543211688658283236427086851559542595458968290770147775212995569392559795980086694624423666311301213267743031957503008687462359359180585517771729737613893876340999475591428255529103455179627900787564436306415878095939882272447676111979497132612504756497528526883222512299697115110509873223690803738464945034504839247223602847823027489383874082544225077043635821369062601629451611157375315746001596218441298509573477392399493196946217808498031944981881311848334713728588137258275251094933331529680711130579003636396007864044073025727504259562314073987518364097846598175047921051011563391466428881199367989079059566846715912226695682399673278051081282037188871281288358569855895940930609653373644846052697224229657142914102058295399685816169107671396673235319655492066703284952300235384300056155491022353198255998360357910823539685542221339898912010958071533809122356861911290774677698090323289783993796046082961014370790268770741747351419228925100927649026316965770850480430903573055989951401731374365036357389815618043270715207622304346885659774932657324320761548257280158958163129023750512871393153346569053516603398595842479165240361849686560856208527478948060603702761022988760782424199723385376139555733139320754828216233788006259393350504265683951602261831345279009260695330616779351960925963220707088898830851752209573435322056742499522314050887035355312199074205889165703583440495214943103725004155587006637907706444081856806841029733617000249572327028628355797429203486620347250009896384870491059225614030567960893870664228396331131780204014557625251857561805170475306961527373980606425204179080692374620565172478362173149398562599382938798831782406870517634687694628558747049431251976041029491760783795386699535521874766299875627656111284641699242880939300570032197727433692778493381978669797399361747475619991629537694563459720709841772568227367585518791114220832799639316060849559119041509084015674642997847583189712183607405957082027289627916200960646715073167046956102643255862588972803853099127433889364192414301920914709273605063275143665335741018309184209575502202856152089839219668319478089033123862608608580844063364296471325810111762993720776872423686995349525950955081689144541652205485589640310082919585961655963843957512608793473079037153457413508129848457955783521174956060766470855225212849029310248865274314861208812724170603984092455084858459450578572165934889763993288898601688139151465414854986069734856975316353686102215972940362051619091220234031680518269066308475669024388009231991055396724501971342802291759772516191322118344633792704970566612089538537188260374646881496230275996717122190696023319314836145698786674387122242706209165560294906979975872665426277805654751151023333481985040049752463244585429375108919471024242468632067827958812961481066078489192613660838285632909722124243231209078470689136323208570355804021769552960510968748326984520190168200086204189339865378635446757024037581952974048504756619608873690669487168865144813183932974631405818665501121288944074489908903704770355262315869141296632294564340207228905952327752207169562929861787926189051955646120417177022119292916554139768318614904282627646891138617548113661948542619324846800597060351937605141258307757946930013034866141196620984453244135164008544690635820079190627623336778330966793678118422035538457027603052029291150941745415228826392755356181682103313704150772869854227915308071505335433429568307312252773841271042276943937766757324992306734046703180859172070804139234843764439419234685004922305172525759895087403231927795732492849056062914003873208391021439732079745192511153028624006776949169650988457456964589652340101309034520969286984400898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20852634768347943638010252578656768,20852813042594966379195402653929985,30255578934535570723330,4863988760683450886,4863988756925354505,2545476757564774578226693280268,2545476757565062808602844992015,454574852247070182097588753,20852595154266096137973501989360146,3070237586602510439716138193427,170824784022289427697683793058421674519,3070293205454462146271476519448,167502525477800362327216208234809528859,11463857198782654753101722317786762981406544413,302267467019816075650634271,94230647330,11463868093800165593079918393850419727891829284,1049896470536797712518548263468,222468326869541567297983022,264782796933714012697236019,2416739461273719729718365950516,268409573888093128766493238,304672330313410111369286205,10304612958346393861710747389563456,24339961177118137820708011818652233,3842681951956134581177951195722,29856974723800044570495395517993547,37192005138780329480782,32173968282603196486223,82955899472,20852664489790252187581410831110742,2228553227175809090344280789591,3109858921414632362678089486936,3050424501049698372588841570906,170824702932290484889507286037714309726,295011108088942715088802400,1399408594736409866053928817871722788033121,2357267558304572857436169507427,295012731672674566862410341,2436538037945628872629344211558,2297893588806168727225953849968,276876482852898336196399729,1399390646588297132984408388790397882471029,36455018197933184127607,3733780701214464021227248095865,28042438110221288936061,227305653569584767202824831,14929656121781454110424799922885250,31879811277092125315716,9817300338970560732908300782047879,93912007413525244759664144819682274040513512215176,33208084954392925541002,285334978570979689565917836,22067737067318784428360186361942669,2228553227175538874366101295759,2436561009897618968197820125841,276876482852898333780480658,30992789678531565876414268742537875,2357324384901914691888170341012,3050424501049752422387882267285,380830377250577804051321495,4120019211105230376705622577816,2287990063768852693607158780570,454574999820996384031806108,3050424501049698372593137062559,24988522910625383073479552463049376,3050424501049698372587767829153,30992779768966032109407788947411624,3070244848864273304883368333993,20852595154266538733642511663633066,31288920883831541240492,20365421138231644363140675460993710,24340010752750362402902629859857080,23909772878988867474125,374785156793719442013098703,20852803128191220216219797592871636,11463808184162571125581179951189836106624275157,2227012519653604516969650643044061765898966,20284568800803837126079475362960089,4090296552196204942345491911387,37930559479659202745052,3070233959825051595825124315869,170824053538580265687518522429514060511,2416735833167915194939288621792,3050406367162404153156858974945,3050387024349290319090063020770,3050387024349290319090063151844,3070244839271966386558696985317,7601558050696443016214319091137970288889610540590601212651,302264220284781517201019628,238184952586128548187149037,272040631477986096472167155,302267762492004611255800564,285334240503053958726718198,3351078359224914682,36601619197035313533695,550804898609266247932789832295062168526313796029453063,3723878398533872664338930373385,2327604145616478826740408554253,3070196483124643542324197757711,93912364209112208856810279167686342935422129017619,33832128924828120125821589575045908,13630789516704225927292148277973782,10304058361208794047365393947497242,2268149173217337386396398392091,243021246520722781740602141,4090301392622498481252409873182,233348511491954676949619492,1911609144309572031850236908325,22717170333585490806856248589947687,3723878398533818590357076349751,253907698650631610280138872415893885754,251485055405562098671293244,1399408595628617954340352031239314840654653,3050430544645670673623737471807,37192960029470452224833,2545508194359279811550267708227,20852624870873291704896502248641349,170824053538580264359262877129878934342,276876482798848542256010055,284131661318247369256571727,272040041236183747312161616,233347625940143951204356945,251485055405562098671162194,2951402603913293970901254083411,3525789856442185959491767669588,3109852876490368361153159926613,11463868090477095554086725413952678455056143190,3050430545678850488933465330519,1257893376615922043660958733148,1399393307640496583430960706844275244929888,3050430545678742395942117086049,3783298311641415384663353430882,3050424504739029172934121657187,10304335654941447557899518831367012,19797969280835568923860868998009701,7789386226204146541703005213365094,33832128924828120053757393903424359,10304672454430092956103678298133352,10385792185695836269885367168308074,85080896363065285472934564519535350635,85080409565416877166995646704291877740,2052663664323876836022251746954880496636781,150908519295942633622635095421118501153317639132014,128617809089700860333219428829049656055407378109299,1017711554404873293105251045721857102048736365873599348,11463808176851330222359087712470486375758435190,276871612173775768615228280,284125167091472341098664827,2139417916241367092773257384829,2228535090779325331316591235967,18256347677705395673207877080126338,272039746358481350119822211,1399390646588297148702215003315426796901253,17083421740314368055436590083911391997027128230,1143454774121497694153476592961520997231281315300217777,310727143257405572244050866,279289906552890390252819396,51628402233515592604240969357979939421383099802535740267434949,3109858921414614328486222697428,10385792179645156549684050672260056,3109858921414632362678088963033,11463808176851573749930870372839563449488774122,284121477454383237738664940,422942483156015155926075959565532001484339265239473768733924529141,93911516584768091267007669953250839888856289776631,6302376026522886867992106818370647172094288318753674171391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 39863726202251945332824838041776798316081937219681014290225564249296267910524069399003235105748206111904719837236219411063477581853319309900686508919002623454975702940252687258583650994721551584218024759065251111873382471545599597338117578888793869213794329750445448654344857701155619961026936458810733287443681891528918447965821110608062080203670758284707439949182858670649222684217825087070085178142602927799213066927973491510556729864984438383735121356066572026757747631293578119276174808172970992099643337689116382636976242775281375349700540387166356520353551580554893401125099338617268023240314401137883661231445915208179384922194468845013618549215541963573812014171553906111787839794703640179021601913045327096994287228911105600513846693378697396679513485500744513809323183437478085985479453816342759308015876768031501944216871483564587324736445418620995857826092390713660438976398334499028300916721851599318679170300632269084421036478200750940462025320803789043821971794483239345727972817830891325113693809728676543201741680714600050552140069901716586279371876113941244863284251161500325498408304971269019439797067240813758979373317005862341400748788095968310850193167019441128873530564031316094260637672988146437067294328799321662829994696068839814776706107523939339772516078421523374555143095978351879132549963145203589621282266244144154591148545674094954059354421554634835205913182407669244402275660073106696820948283572038416636337610890619860016696059633958604468867981159360994237752617318343467227360561021804291272371984441799090530485771540708414065500603260290243251661676969585208411138949842388416141773248136538158908017248404099416501877581163756468410883542695137662454341706663355193523276676823225060739812795065429279377792481538424398835074570974025894446975422068379775338674099571499149083424371098837878362020581426699646526677047645917786822710477009229298893077385920432826539025544710514962852280096351562477280149387539518217161600331961732904687969681855806832257978815476010745503564598445229226491930941321427272866332254555261575407910601986409474802648968507926674689556520393940475232242292300578926581227171775082346173957504961464964880188015420175204607882040675972536761028418198186060315480026816309594320370841277130665491412202853200516962014841883038211179717316470441465574528854573877210856638579265906784939429634132119131472128352705330579406438895580249286829215779848871774115948071032025138717186457337147473791727067720538692286795207698583916393311036379408016312669029891266097998115824119312145872414178725530568631786573317732646805815237974853978958772821082343744491193804672903740453671136104231922956602928261294177543853444501627615316818147785038058480807015094716145007894158851815629125709615878189981213433197305871123893175276516875394865758464168898816279800724901522674318928273532251800709822330744132383096587412034454771220589040636511876353705938467441063273441648448051371342820407045918545840531310846981111199425567613212486106240798890365963462155080090216134453629866937887366250586015209619009329702483473125606524613253471856177481120734577608950262962153039845086894680256805695363623948640651112418782267689467994144639609277792729819806788131340820224862395679957039312370559370236897518994887625409788783503944151206011902716604459743646429578198627590868164722154516465009610797678055775122818767159742744288506403417333392026368275851745255123472412802993857966674156144877568598204578411649022378588298101027071851157152893605598207167705499436862291566661782255346034314581603867388335059252748506655951392297006144617732249264360802082)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [577748412356550435810774641731773496124248493688951824,1128483882054815427291976250097356114758292156196820028,170824378393929785834340572049432253501,93911516584762774679543067021010615291358219080766,3070244840157428127491186431039,430393531643407235837727810,1862074615858022673997233525828,3060342538362442620125559166022,372367009952535204732900427,374785747035486605189780557,10385851610443466391306522017338449,461828554846755158048347219,691528875508913310793031386910261880493143,11463808192802553058555752355642985984196219994,3783299521305050719057461843036,696978714916476429529413804364936370361442,1399390646588158492163374607243940277916772,3050356800170584100455439963238,10385792183276066169276841876657258,379621450331966117467985003,3050483746679000834445918475373,2052668318163444066229437635533237417284722,33832128924828120053757395245601907,150905753736704127701821282953430936052896224908412,23041411559657060924858603296429181,769327164419186897877373082841555455476791082485683328,473913974660849086315435137,154868611426354835881235007183481541766,83492836490,61151384419650298246720488980674385037,36159095574647381857424,3050387024349290323488914838676,4209054166732307195291261736085,22067737067318341706502417332704406,3050406366572054293003138372760,3070244840157428127488770413721,3070237586159788581946303747226,3476289180570295207458482754715,93911516584724221062794368616112334791579522962588,10304583310648117730904779124872350,139579116047406914187329197901857014482057622164639,3109815400085126236027799639201,3793151047920518484029537686691,3119711666549271614484414108836,3050356800613450073412544402598,84415795567535306647334745246839346349,1257893376614985299336512181428,30107896902154591835317,3783433712218764044851245454518,93911516584724220738671996878014441218883778122935,261214153717333934639446673621778568376,271847977683613261622677130104021324988,1224313086570641529551709108036445307694583099269780669,93911516584724221063230164618288595981195276326078,510158041171807365639228209684177071617993850204015107497871414464,93911516584724221063349021370646360150127935689922,559523177891443545806948224897702619828677625545136014152203113667,5082372886628992375432154960096553809113334013380593279080292979774683,29856974723800339718409384119145693,769323143862077164468349516924555540600530428577912036,3525799527258447132141183702245,61151384419650298246720495578549458152,3109849250008075445639590810857,461842574390338143584490730,224887063754246604967482604,1911606726310214734813867054344,372361697218184384223155474,1236242590072362033366382571112953186400325769807598874,93911516584724219440082741152441726507013202122012,2085376634133427448864734889298414429508902,3070215825937757376390993777964,13827638161251022980858019092080544924147717421,31436620943808122164531,302264663042668083249222964,754336538868821091458530592853514318263034937271555384,1822452069906183584194627409210,93911516709993996784933900840794521628458457371963,93911516584764103582960883201790632106942688793917,29856974723800044570495393638946111,93911516584724220575996729878475191103244430611776,213370489929443752106537190489805773521064751139725543971699195884236934879226895809058113,304682955638128525574444355,13827463931362977752884127466519889262379865425,51628966320593099892824670953391545705827726678859782607771096,10304662541230549940045854631138799,51628402233512669021108812789559384956535001143674244391671283,84217731253870593192448088186772000161306791694884432535837189088732568060607630119923611213510088191]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9095987742454960146414873648008236130440269202187748955474328652569850709731924781324516807267312575683471917645024039543683266888612475308315138680552930978454970200215038829510022462702841291491170536203311089707570067901168316232986382900288977398843788710878991183981178383632951763434461703246396034885959010691596565071625353781529038589664968436270567918025439357730475498627048766128991637240282510302780446694211224327188513001848651694466015006545571399652615105982669742561048293535647437807298450489721228063783244524449016858899749399515031282703237274782697802533987552740849844686925342241761684033094955361179140604872065346759823903791826054169934793699076334897088996994497711873390358127228540599266872178883018259161493378201013494863997023723679206613379423740972637347339561651473663546389960299701862638812205503419438212078486822040894805621023224744358703820914743774013553577449445496314640393841056470209473567584450373351249358553748310164471220087225846433905996581090241507197083453709304955873821776784475739268697897736631778995237250135820084801470083981949845216938551316838883535473301261221674611443900101245047026259050421257158139914867837719190659005916521384623566954406048204633107434727681797323618172047865334619054834375195298081053452470097975391804425340983324882289015216820248088075100647536486821683099197932382143470328096943084900116701199366368518082776680038475635102790035750441198553837370869042885379742381698467141149102533747065261411945447420246637665062185056467899687941440568992563729991768328086538839959744957264917133241125194351562072817227326104026983292772112275019492877577042848477692687668470757751005135534646311087487077558114496710399262284198423761707348747819322215105008412357092503111034546161079119536664913156612585360723271890600308581057801655291293300091383750291900212684976421046465970069685940528838180988995881444806477809934272733675655811300722008893265635896191974813700847077450304612960619726019252699174877696061240250060134285979110928765767925984538008515877284115963657674815006693846577549825539121702818467247627619719051777801455837342016431481851966899867671721296575295937695526978568944766040264714773613098597003991270073706811710007916168278860552805542419602722808525962407489652233479471055404524369160551913701496838336293045573764852131443024000351849882910998296418363516689085373266723389784284304922890209120476337344477858937834575024395256171611283995943585538254457798769806271034827222208337363893821460865772132253421435112331900330703392214534918937868340876209906787820777397988788752165329913661504155276182307170907767155674848914398014306495889969918121277121622889443240149154576708073236741974386942009706969211780033465726572161286094829279532329980607739310894270581355298201186699452012923706385716877299073986035704891179799505312631531186378064563502802844696327779690314102299475969416771037209812229439791579422435107455964737664393792873709508006516907498833485091253345076159947710394507898755886918639529841877913562549335360560566441328275895327232058470673127238991280535923475561902835746506997005400164526980693787868034716692062370963788510589788114971766853110426465168694206730785008518352)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11463868092471262185185395357419941496543385139,4090307432528581474008064792119,162183666145628870042725544627421124156,1399390648941116101982024486821515562456640,1260185640645902907242815131148271986925610843676153410,2248733440337309546491374829143192973841990,11463835420710603657958967023390695684768142919,1399397960263317328379727223358700694410824,227303882646116099047167561,372356974671531139325007434,153551437575069246501983819,1267796893239991584389442704973,2248712171553710565360928662068665895327310,1050908269402537828443061185261500811155023,62275151510230391313382349814963021436534168841827734293452368,26861305925578472134226,10304583244158525925768669290600021,10385792179651207171816620146726487,31584104809011551573597,37192960029470453765727,93911516584762774679523259980381724941186640811975,3723878398533872721526152501193,769323143862387536551615555189068858274144093588035530,170826406763652843443188389708547626955,1633520199447943741531267661533531899828177,147561671156641343425593460808686704597,1372178030095919432084833139194510875662301,33797804220431612352478,11463911646620061444117199359509271943386634207,769324606791435906996270718003034003834188420066711521,93911516710008619023212755107838745249272811100132,1822459324789465032247671527398,24795018356953785473000,2297888753102674166295080212457,1881894954818214500703236724715,2416739461273719729719708129261,157529420613245574764016620398859950064,991017908940453151090696271043806633400306,2287990063768834666013166671859,304685908162022014688335861,2545476757565206879787367962615,19797741476890780271250157168891896,11240588376036612261103023741475488868477605882,769323145155879768033284596715713531542022008904488958,30587141479203649240532665494837247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1822405550062649427057104303670373798150455205073502319714259382224259576749803615246511609118542489895685794183591234767896639651164457108697150227483413417020874761064795973538777738086464277036885307923314452949226336782315436122491820650525656774506769918149649816328245204386285338275854055557174601052850237782351527223308839986489067787988516333142683770535814623786752192204949638637370233666624516334354787763742420544893457473475698475819864645525258029139240062894134389772589146844932821982339039771502246562164602004464756672391843791890694862381046330615261083246652545289552094188814985514553869917588793936148400428919019548268852175869955748280083554186621628548340318788590783826290358387421283080005649195560379719951419415889353283228238031704223982526913183201193829280742189757769612887649813407591871221400190437726518441047191959440137587864441323479225503057739930168051451688522199400846565248553023247805451790854291194958224163683516946396594090237899719993671010015078779977135375024564059880805107652229457684306722952305776867936062233877569158437358957395871747334595563345181240220924060063973991823476076438219548941571562063956540544543673828088774025999507382918815931197918964547297499273398840390282841004496488943967763015104735550327276507179245285515947706165044093566268905673138580282815201753077694447172180263912383471891956131816668722715797551394596336538514703010400164730104981790895443930317662925818573760666795517428652893762148632807566990614922674656448576150460052805822561350307043229235780714555621255236140299873010271795329162071226149161251315286213825597778700725357576577618820511300009497918920577657787852092088480364426155678519308434008580207838210084570696053711955333329370192823003225119396488497561852068987653156266785023119171332971735882652076165847850389767878732475940746175734358306446812244976239050084236070203099029115563076658591851843204314810693614097253965272029776127986055902011151055764803356263888343234290749873253787356407364050799743062621916927256756732547813655437868927370134227523613864812355261901294314240189159721643459700857255489276482228048528384367120900036296745715661034982015267960026340394741155578080009187956187920281715576202659367943632879149314267643613677311775194765680393632676762081846093578115657316671827542021811651854818469889253696215517815588717169613075116421246749679450198938376688511900904074825842526383289116154359689807207065669491286206287959644239988608298591210731373485497338370343983682354800953938810921551741657765399301875016061247965805460349694063173317128433122111595224376229168040612133828594280946126335626338573036468240090401271533941817177435571372820261523755566884211382120686778351372754120524114284177804775334135102843837932073230460027193850042475423215244163658227286189133344520840886384850343123640226346594353625437327255332661405460009583488192489023104717766050706791027759008106863806477817725545471633546971623223315133924717266669529721174003347185230711051129155383804463716784725546763760)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10385792179644418643874712011053377,276877220794718876200474947,20852813042594966433258389391677768,2971186667128732985183248456010,31584104822205691107659,2228525421439308221873092335948,17083372730348448375021613381320270106566728020,11463955200101974292810940407158963315262232920,304682955638128525574445401,1257893376615039338133457246555,769323143862376650174330027205632500968252537940121949,1911606726310358865399400896863,93911516584762774679384607068761581648741385541985,93911516584762774679384607064924604814008908126562,3050387023758976494331505842532,3050430544940872621998618745190,20852664483745622801277880481749351,1399397959938481831845589209704001978112360,1399397959938481831845589209651225419979113,1399390646588307053431307622058670536661354,34535439787401395214699,20852545597972257036657906920331628,20852585250742682171291018819148141,20852585250742682243418981601253742,2545476757565116919962991466863,20852664490999768375063984425277808,2545476757565333119133384317297,2545476757565116906768851933554,20852545597974913547966098376628595,20852545597974913475890912152656244,20852545597973142588459836035701109,20852545597968714829384219761187190,20852545597972257036591936222665079,31886493373697990068291830276036989,33184567588331696975424454358342014,11463878976851784656330237332106380866091358591,11463862645959224620994861741098799484095568258,1399408595628617954337990775878694269786499,1399390646588307052222234210477053176060293,20852743707067711096375332092385670,11463808176846218391454390700209025243112675719,19797741476888418943878138688870792,167502525477800362327216087286110656905,3723878398533818651929459988884,2228553227175538874366638561685,1399390646587673138658284986300042645215638,33103437949917090293878217190414743,31805363735283383386745593108109720,32211011927356416795224538133830041,1399390646587673143494578632626512087619995,7601947205838670814621868873837411528782037165609087801756,1399390646587673143496349772373532118096285,11463808176846461958711587144800353726454274463,11463808176846218351900762375660183542081264033,11463808176846218351888670607986170519574616485,310727143599769303879653798,11463808176846218351840308852708988493597120936,5675491713306306612564584825647567670952517348816956580413664991680938,276877220668611490638076331,3050356800613450082207563684271,37191987010030463195568,769323143862398429575933389074770703345588910442584501,276876482852898336198138294,4300346259356952653089405051279800,6302295194520589490998874953122271985688783359960195701177,1372178029771351357195844559624349263763899,9220415159609506092877052888332061143857903687566847941052,3070244840157428127490381027774,1257849847316485728441354590657,10103132591148258075291460775970639233622297421944602794434,2545476757564846640215824931267,70524992486200782791893515200403143206188139223492,93911962795697969718010472366301250369237349702090,20284737160649179937807856760134092,2416739461273719756107987196366,51628573980782551956926487895950444641824621493895149238753746,304685907207265508742699475,2545482806917248063717467101654,2104892146807074419883663336815659387402243748879552535064854436988184505249602018,2545487642620598588624296876515,27452034149688306276837,93911516584724220738671989621655618456098160843238,20852595154266539112076837595781607,310727143257405572244052456,85080896392775852466333774888106891757,170824784061928900086845141744103594479,11463808176851086863154404687592471235378682354,10304662541230402149902887970314739,85080896402675740247773828800002202102,3783299521304600310704133347831,1399390648941116098355247027977628038339064,170824378374084052938088380867685521913,32174923050122514110973,25070226953218513409582474912963071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1426381186165340372442797451280857697577924675511620196945351488361450832656955459945963782355672156860707399870067265392168246708646279370360736859351884263193215071973821299686421874093867090174824936831856174968513601770415636063984358873490503995354625713315543200889264560096365056615753005988952510096187729293298313203245355494081977712484966266965301615968213897479388727062860461312653091567625914086537074615241507287740762744653087495733634613297773754098624516313668388271234151753493021981333022446496142879953759737150539511523749897896675390222007386212520271498182878772846691379755021095258074321055163990525598138812852014173843156859460527570377058929379083735509184582387868341135669733138083912840294753434225296002761528333106819018692717223084556402177430240463008885994145581294990946977458707800960417570499026696585532499601219581167619923166232982624397969808614246397605937696974581602897383613270397826672575168972676203617801162954594816118722642175667704647568354666819192627937112639639271747827465404135237347490224946328142825914281414159760315179888076009858542173748332825975670894164976012634676595274940563276406362879120789112776500835148635081540423396157340429190903260684215341856687022264409988281324349307810128569467201933022421440687890275982140549289123624283234445833789322507097668309526133606443897185566249300160238640765863355378337824081106125459012239493725146675943544494993786826359684646780694113234641007662224883737461719425655555929519754727208239575431833069131951048440689508026224829110050540085835247938750119889293536988008519813830774837969588202476912066900138147478356578498228986159588676298479179161791446625796603739991751305766471224581810112860280348934932954174780856090268213079754356580815708788450541702754273410181136094671864112653412953107111818393636329768944847996507479640792571389632975568189676344450551664912076438940828877666142284005627755496470249943765046195364970047711470404996279358305450790901924394602047660235287926995183377488241438755267621663991099563509829813618349617079830567396744122633580048096230416146466827372386477721725656676061977384297723188231403537203627412255331138454065309731639462809622888630774120840144413173422123495579005285293492654078335150406901193875451064089031414008369499342258052407026567256189467320889667745299242438981834951040989927701496555323287851441667210865455620477956910607554800061641786160377493246462831247286418038801770996185301352096047573412121504579163324980642354283327685721634110281800083900369384238709434766998882797014345397552173965972833822996115891043303816527099978525579265999310178312306911551280881362619614207567571150026756169582929328023533314480034954216671187588858129071302079258416887507003311280215915478049774181584302881405221934921529114362252282427944795216217911089316773971029479729422823909307181921661378691733255986841042188454713869612526254077373354448882470802688935722683616491256264691068626701484490634989438221807650335140424345801317340299678816861890199396711403658391179334373999966427852806371993729008391981908976133596311631483510455907031628342047338240687444222104299598633708303734936998802046987365115795992177463368084230756642051575110507932552846933279141041622409287663483695896698001222397255235085082371998610953274356966639213)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5263476818994392836648084941240071403140946435,642526221317092234733374724950148107409925,17526121473371511968435389931461127,1399397960506745872215604377526660157544974,2545482806917302135500297869839,1399393972254702457070084965930103260191248,20852545622154315149747463600871954,15416493386689754228425211498797587,2693815559385141724338364520981,4120010739916512912830595537430,1399390646588307053430421457556064122083865,2297896008576269410524477954590,310727143257405572244052512,26566248156187234834978,1372142136396149440614856825883098195860010,3070196483124643542324197956140,2476107384224384171161225370158,25477202340339000702928648800999984,249915310332793356762895686434809453107,20852565443702054001615746618497600,93911695175866552176990010585330022304952788851278,20852634768348386522021803354626639,170826406753743277466789606222324079184,37192905966481296628306,167502525398566152379191990199242332758,2476175090269055149502213364311,180784175798904427588505267738562009690,499305107032317927720131166,76737593908561303837877847221460481460368403587572802349111903,170824053538611702481717447192791620193,422944491902139245091275149894660017681285013898054942034206726764,170824053538588729644283607492781808239,14006555826428095419675884380261888324557970035,93911516584764103501831231486933755163601620310645,61873416999165643610648831956267619865578047690570797788240504,11463868087816043166492365875444818439554079353,754365770730522849671651775991596269868765192304368254,6302376021407631093773814899906844356731587312536446737135,93911516584762774679354861444690066715070160083699,310727143257414368337206026,380889605445505306960981477874039709683204563813360333288541172720984538618645,769323143862403874093804124090184936747687101322664895,76737593908561303837877847220892375901714991753455603165928384,10385792149422011059318317009116097,24831641530605972040714994789143406299209518486219365599985221639087168744815586253823]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 43760738796737497703353767157204177840722053276484867053503849748253428695991314524987362380183154212832134591663791800559627649579220274237684987735159315095430368072482055372747856071880249566666760314907561783779846724827431100215531720057146625410106904647936183724963213611940284773299190042296328974641702051275805038004673432941894916929800827215790382356277888938630481640975198750030264590368020834832210594800790819379051311602854025555922984751452461365226046410687675997024479274965814746098128724911964316647843571300514894351203563755439934057609584715527157400799301658266419201907027790606292197721940441767393013526449792041168703402642661517956090573961614979241105532881948367970397318486087139729102843088825199323585346085456072257524610886200523365876454428340207454067951881563046950949226117848988289247367666653452871320274284989747425750892289515742938987721618698123358268890899659126294160747910665173663134998934303776831834262485260773835344008138472508983391685738282431886994191334450089207222054239572378455875885695831601445419411493467178064559364543723887376603244718419246199326242118329665945405646520286263375399129245798869213466705098694559488676922171923674033211513585979495070881430821048480381754905242836317268294090407298927409316965484577148193289704957502426098288012936227845553320882469830735419256912210702132073037807036097587998618102890729284924463282927474043442207239729192087817348384535677573983825324837020647387137959042486601396233246097335399230844286410617415813809982953342588823558165581824232079353779801645903264747924630397616035246446619278206683882742950358410184901336826883327412656087441394538341321824502139613092588424068561792373557536218305576708267301963362143527461865920493338639618060495080844952185445563368521439529466647485768019446449191648286613700457648800294531167752812587895994237091332566541855224041521476672005755826684698378484542232972559166908707833284750395065777891497426058445689587722496316087338420638300575124223812200368794413238549409128873882867304558368767215805807205190256796402748385311244103430147314768860866870555945786514119891722999115893171055924580613252340516784934726807393761049662644986055881219674768902636344701909638773203062075032822772133257547614780217724480480645619492085013628858644880575388721339660671791094086448414128470569181190944115519157743488019321900462443008083177971885831113707401625457901890650832069241491227498914088835266088451681900842392257989337254613463200996729999790685469793364893017673944311446043764553856156398211047612997373214911774137992983438509925041411074044874631023593579438303399133221476764342092280036225446653083656686245868583353294108247860032403512285936232184134009431064913110757523391021849915965682684953944841530215530862973891057249457621207923111484319375038444455835198696667703242276836373870064904618161304590999614543585341288273973535263897381566967604122446083830456765742140708962069782876389275789239313276716876493902753)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93911516584762774679354881999233157620696945958031,422944893563069571790076268648311652085553978772696855673359211664,93911516584765433297843427652483719705893216623761,6302310171990796203801297299490723865365983650416739130515,769323144977473801127559661547694351117392937674775703,769333010425736217501686260367961334146578606397365405,93911516682771407269058952339622894710862588320933,51628647528584198755281109474263192085402873952510880683564199,76737593908561306246646909378376104181928442825627861148933289,170825189759644620353424131038362770603,170824053538588729496547529720206335151,1050904281231772643206916975981043654499505,93911516584762774679354861444690066737062003514546,769323143862376650173275024954901027142357496959311027,769323143862376650173275024954901026710020729362619573,769323143862376650173275024954901026637949934204984503,470665931796098440725654440101486539484234877862861653570971180217,769323143862376650173275024954901026529819562682653882,769323143862376650173275024954901026529850345786940603,470665931796098440725654440101486539484196190908090096567454211261,93911516584762774679354861444690066807439337626814,9367382068916175078936390304977551780020399696979447749823,422939871096935787178015867570545773965741233119064691143491755204,51628402233512669333253890084295138423551953773003423626468553,4071374886610843544781897294007534776844107731157916062862771067854027,510158041171807385737373700482862951603812076157384361668500856012,3666975686603583947861892067702240316739184123687108738742845249428686,510158041171807385737373700482862951683071670742958679620586151120,422939871096953748669012396251508138460350775768938613385492569308,1399403277175300468045875602114312375508194,127825732578392177206809660324539982711184867350579782475431027824606901794391339681357042,422939871096935787178015867570545368317545532717901557952236068086,2327190338966166844973105438802609419679436022175868759320492349548680190753905915,1399396631035321547093583996125625311960317,232513653060581741022924071011475430552643538204173420606132464188617480871188,422939871096953748668923182378354717601711633882372497261121117461,304685907207265508742700310,51629064436225579548755880656618024770928619951064649690815770,6302295194520589518228111339410270129397668279589073231299,3855695313273638426424561173311377731454535195921287788464619282537924,6302295194520589518228111339439980690340517406186652212728,20852545597972257036620523524988409,370277296921915056976947034235181606404454255056130905443228851711]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2794168868327815247445102072081812284044058414842581603125606001253063244429130040281430389651811816523715644954537019178193840659859708262564743727382203708166978902541195382122695753426768065095750035436894982101307037566867240686230491635683002843919212904294783630970820892352888385379049281438095270363961362111104536462570668026821591261299036909053470967679569181069582219997714033422965663087551060937566877055223794580888766869354877353134603785325706048910426382201199562774843169377237307138776547283992100486371698256700928993046692740023483721891454275711077551767637233092015825360627095039701424898543747208215643025808314235825972081616107984776220981383125383966263952466759529229637452944579910686950034452932285459209233457725698523556382865065144398596902162986328807975947840499563842810505002082778310087861373965191629710355225340035158187002416125343071265977641512375587937253269139005484952650675163728902201618476182982710708460757838313838055570809167965122791032807330577211509192753370819563626045546889014791120064485115797034817543862430845573505492908865158247124023551215131219995412763847108725940423303131720052250838363656872423564568668052443040707339232854859879621045404326191295641638845120169486193343914328578840960364255432463969918316539847213055295028156687161233796189027903629582361291680643794232087500201783264955316005176059482890027838029526090190111202544189310835617682593597391665289181214614096748790949257311281178875588959065537558154697831506251338252864026280565266081599189089971149156272064375871805514152057065096930365662925927787848040554708423401565931667862797234305600861140375854830572866004466688931174889008632343536662982090221452793313995661851537378386075756488611019278534429781683532577399559479779983354959747574846778897089439331125030948185456299063766619607572763988716655667891751491300963690041233468909548371517575734068015639158166563669594947948787300049805701938978484046826763553298839187291533342988686995141075741187855601377299398117710552532934383224336641336152549400701609694324346370684002414912977841936062912198280414286886238221286281247153384771711742846380429114206708747363520356840004002845392335304829000860283525548344203376713612761095991732028805998748741674507701031509230304452529234549517027492987202365206658669367509729084112617173610315508366682995576446436981121531937572126019724922847689727314042795927079809670770747145765752327177843537356749429357989554324710092212869211389101910314899798476904428609623064515241084115231664080360332461039143546416227840256950928184006953862987493026284652235944366726114966502872348307222111537308866292311600695098269374089963803701072391010670647368193550408628537813050791172279572504665296069270924813449688447420079246732493616564339237176208866335215200551279622008519438865352106639912186443484192258486245832646242810960530650500603441550629242064534709553510477067918365496614547532967480531673155046049801016940048232628644581448203826773802209216278963099723551055509592616211751196034299060076875176962712183762800474494523206654587643913821)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1399390646588247637143058500359804432326545]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 402 s7 7680 (Replay.Compact.unpack 402 7680 57969629885369353044940749201079264944521553532651833021589129682482931163884806536510145323176618203373812357293380740404046496641123067446359802036319219642746139952548443611175157632133316503324780971971500167751782219189586545904149216507163980141680109797227568322599865311609506453512622240608692902154914463116307631206270391981764140609669613344578921623712362686088183856078002388224570322693113890293305207154742517438858159600201062916395371744990540667585127487439710147062698052735698318940150266582052641048532433536480657861781034123111629307704754558682019748960543137957325744599847206477606066783504482294211752999396272076710110314955728628803016653204149740772947539034517122765438062234393976882518151211015103893031645036047430450698569585299837932662246381136623699077682324227088859241616804784984844735306500793979406953772537787486088282605266511135352879609140890270351544603763472688886594888815050751124621474818567757212183517392218900776459073409951516656786556624627106989499035562014674069606586127798800682173842590897294120524917177957773815198357277187226943838435627697241065277878713765281355812756370471505922203713807903065868501556157299722911126512423380440070135726326843990175431031421760309855450799800306736912338344792111607283813689269504301584320363197241820433044883758211964745035503067238384120935129952851230155390395498870611852197935500130420038514290980369014019220406574684969844610555433285625782872449426688593847882632611585743961456854927989676658634163633769894271330585329847861268691340537119904973296564680116024938288944835552794867458681412711458585267530292207008159415599071676451795775892461833650131196385680109552626491259095301329936111110288630358335959890864866898411800183316146046166286981440961355718588847566139446441541680659965057292862938525511297072136252328761834348333956643235123956947669528224887742311173430367655289313192746260302701574743307933709491340865581238272006696505927924201208100958345437073060596638085444591299981270679129144579436348134343523889346462013666217251850388847543398204155451641431491446973763991458226854870389304389908189304065129196328016044836910615936025415695081187180823016)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194005115555278880705067201908480976559517299536173245399040 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 8081
  rw [show get s8 8081 = 231584178528552284194005115555278880705067201908480976559517299536173245399040 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have bit8 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284194005115555278880705067201908480976559517299536173245399040 : Nat).testBit i → i=53 ∨ i=113 ∨ i=124 ∨ i=127 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194005115555278880705067201908480976559517299536173245399040 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194005115555278880705067201908480976559517299536173245399040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194005115555278880705067201908480976559517299536173245399040 : Nat).testBit i.val → i.val=53 ∨ i.val=113 ∨ i.val=124 ∨ i.val=127 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
