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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 11545476112387) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 114908697059469)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074))))) (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026205551422750854) (leaf 1253401))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307280490633)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 51129237069845) (leaf 51129505521685))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 34636831121435) (leaf 52229017165851))) (.fork (.fork (leaf 34636831121431) (leaf 52229017165847)) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 106113677910169))) (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078370853))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483))) (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952419553286))) (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 8486322021408760414342)))) (.fork (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716168319113) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438747488291)))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 130304812884133) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 97318524510375) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 62125695688749))) (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437907)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 31339638579221) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 66524279136297))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 9150418326558640242840) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 68723570860077))) (.fork (.fork (leaf 68723570860061) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 106115557187757)) (.fork (leaf 9298010295745849426076) (leaf 1564735))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (leaf 106115691405487))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (.fork (leaf 106115691307167) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 9371806279240076607646)) (.fork (leaf 1581121) (leaf 141300197744829)))) (.fork (.fork (.fork (leaf 141300197744825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 141300197695665))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55530505183301) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 6107521035)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772377291) (leaf 14698504331))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 8855378520966094717072))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 135804653068487)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865737) (leaf 48933972287513))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 53332287234073) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 136903761928345)) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 123709890928845)) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 1843297) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490641) (leaf 141302345441489)) (.fork (leaf 8302034753247350751392) (leaf 63228831637603))))) (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 59930430971941) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 128108474425541) (leaf 130307497681093))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706081079461) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 128108608659625) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 130307900137643))))) (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324327))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 1974385))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 134706483732693)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 136905775538407))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300009) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 139105067229371) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023808625))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 141304358772929) (leaf 141304224555201))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3358995)) (.fork (leaf 3424531) (leaf 3490067))) (.fork (.fork (leaf 3211543) (leaf 3326231)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3244315) (leaf 3326235)) (.fork (leaf 3375389) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3490079)) (.fork (leaf 3359011) (leaf 3178789))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3457321)) (.fork (leaf 3244331) (leaf 3326251)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3506491)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3342661) (leaf 3162439))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3490135)) (.fork (leaf 3178841) (leaf 3342681))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3408231)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 67)) (.fork (leaf 195) (leaf 90119)))) (.fork (.fork (.fork (leaf 1105931) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (leaf 10604306462))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623)))) (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1695883) (leaf 14227767307)))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 94567664025616))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 136349106503696) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 125354526933016))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 94568469331996))) (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (leaf 10469629980)))) (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 125354795368476) (leaf 136349911810076))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))))) (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 125355600674856)) (.fork (leaf 136350717116456) (leaf 95669054717996))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 102266795671606) (leaf 12214460470))))) (.fork (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 125356540198966) (leaf 136351656640566))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 125356808634426)))) (.fork (.fork (.fork (leaf 136351925076026) (leaf 14227767375)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 136353669906516) (leaf 136354743648356))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 10, 30] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 2 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [2952957952,5100441601,9395408898,9395605507,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,46182978195471,151736094461968,81369497767953,151742536912914,310099059052563,327691245096980,362875617185813,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,393666775060517,464035519238182,85771840229415,94567933251624,94568470122537,367281180872746,376077273894955,376077810765868,499224186818605,27651248174,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,195732667797562,230917039886395,178140479787068,230921334984765,230917037920318,459649822396479,442056560644161,512430675628098,512426378563651,24430153796,24427991109,398961164933269543421546567,58794086473,63089053770,55033827403,58794152012,63089512525,63086891086,34536232497912903700560,169343313154129,239718501879890,459650896138323,521224621297748,459650894303317,521223547293782,450852653797463,521227842523224,486039173369945,521223545458778,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,208931102888041,195736424386666,208930563919979,477245765029996,472846644777069,543218612277358,543216462696559,208932176760944,204533591281777,208931637792882,486042931925107,490440978436212,481642737930357,34536448719079703908470,244119770468471,230925091967096,244119233466489,512434434576506,525629111111803,543221297156220,512434432610429,525628574109822,508035312357503,543222907768960,525628572143745,543220758188162,244120844341379,239722258862212,244120305373317,525630184984710,521231601340551,521231599505544,525629646016649,516831405510794,31947657355,33021399180,31410196621,31409672334,31408623759,33021464720,31947067537,31946543250,31945494675,33020809364,33020285077,33019236502,26577834135,26576785560,22281818265,66311590042,67385331867,65774129308,65773605021,65772556446,67385397407,66311000224,66310475937,66309427362,67384742051,67384217764,67383169189,60941766822,60940718247,56645750952,302267762492004626020765865,274910391472298,266113224183979,266113223659692,266113222611117,274909317206190,274909316681903,274909315633328,257312835670193,257312834621618,257308539654323,547622564827316,538822176313525,279308438048950,266113761120439,266113760596152,266113759547577,279307900653754,279307900129467,279307899080892,261711418069181,261707123101886,547623101763775,547623101239488,279309511921859,274910928015556,274910927491269,274910926442694,279308974526663,279308974002376,279308972953801,556420267086026,560818313597131,552017925607628,552013630640333,379611858025047785011482831,33649887875507965694161,275657520292919820109484242,33945864616760112255189,33946116849130403926232,374793864665728548109258972,295012731564574974149791966,2525699939344351588941450088672,27451673835331179581667,251482546378130106297258213,311907879299243541086212327,23909610725211147210984,2416152810,6174249195,10469216492,36780085486,38390698224,40538181874,44833149172,3490025718,4026896632,7248122106,11543089404,37853958398,38390829312,41612054786,45907022084,120960507810053,129756600832262,116561923903751,116561923379464,129757137703177,120959970414858,120959969890571,129756062912780,411265404080397,411265403556110,391706724319651455163306255,394124871286943072905269521,33945864629959086248210,191337842970899,200133935993108,186939257491733,472847183614230,481643276636439,468448598135064,226526510551321,235322603573530,222127925072155,508035851194652,516831944216861,503637265715486,516831405248799,101210296609,110874169634,37635807919851809476900,2079965361398734984301899256102,111947714855,110337102120,111947911465,110876397867,295012141304800008190693676,114094936365,25475964284228668315065503156441392,473913975381508598435877169,494455678061052546466844979,24339961177119318538449310005236021,2367220645020199975997378335030,295012731600610359648588088,2060145022143449308805405741369,2476152119350389026202514690362,2139382855178826834701491671355,113021456700,116241895741,102822875454,1911609144309409902263651832128,1911606725867474862646328332611,3050424500902124420003460845894,2337464144601039569515252420935,3119763660248158960301490770248,24989077512599129068293972283920715,2416744296976998214624686018893,696978715322273208257674721511243397075280,5709682305685905030576451060872606052309700945,295010370147117758516138323,85080409585223917500413821525277938004,278084965896596592349352278,2228553225847193157073919119704,3268312835528038054057002471770,102823137628,84567363934,116242747744,102286266721,113023684962,102284235107,110874038628,101210362213,112486945126,30551231273664879989100,233350577779496884898763117,113021522286,1862087914042038434918423728496,478750269027835068952154481,3723878398533872666537954611570,3819501137640591732,3070237586602510439716137668981,2198811231504886504404969623928,113022505337,102285087098,3783299521305122794240196153724,470287788290532664729211264,105505984897,470277161668759962972721538,67797605706495997883648211980384342406,3070244840157428127491185906055,102283776392,680645826161727554313344698854611398824330,233350873089307347243700620,24015571433298488652639064568369549,85080896402656397139494066357909393809,105505788306,102823268755,461828407236833154376339861,3763492480381354750471275680152,10304702164991478401066422056653209,111948763546,301056475002715806500065692,10304702166201142054406405964435874,3050424501049752422387882791331,102286004645,111950074278,4129922732009881355041239863719,3793203041324257920268678074792,102284038569,3773381483992414502928971338154,3783299521305122734857978089899,25475964356764217491936660864537007,3525797111177821447951515521456,83493556657,9817300338970708342938067867996596,114095002037,102820712887,102820975033,203122561411852428332896698,284125610047548079492993468,3723878399419406515654096589245,1881880445346907620353327534526,34536232493505190302144,297430878405763610013012417,3050428136091370625695795515842,3773381483992360453135567819203,10304078169458791172989369094705604,1822452069906183584195434549701,101209903559,3763492480381408740881655828936,30992779768966474831232562157818314,555392668548685884668290331002590109766092,3525793483219698919142050632141,25151356598886822673028004585443790,3070237586602492414317411733968,29856974740725743986936139547644369,3793203039553154298817187156434,2060145021258005580073207796179,3723878398533908730519077163477,30830530399284500837764638853992918,5397395638355251557166957296275062692178432471,25151356598886822673028006196384216,2357267558304590876233798455769,4120019211105230444888229417434,70456386216624323759461067773664432606,30506011840789780536712606355067359,23041728506159402222755218484400608,372358007887384040822149602,1709716201924574594801124137831856660713959,461828554846790351815905769,3050356800613450062417428124138,3050356800613450082208637424107,106577367532,2357288110486246110096935719406,30992789678531565876414272769593839,30992789678531565930457468298039792,30831807953405043350208334750192113,250273620774712451441103353,1938453072505124126963317885601132298506747,479948568225676996370371069,250275687080299874030621183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1605683524402415530593424967094522843252195707094331333902767922216026166518722112600888811095489384419173509375371332741707876568010292810540143377052958060534728608752809998093865458092089400771800415004078289719307060950670070930184004960946832335320060681784896626789612810283420387525670754873615003344532841724291948031689688603629511862452099685767996714300117738530851115250784062288583780396659238734137622120709048110080709235482558284281441368669704564557068563891391191561938768774005199946884014882900369980724231358690824818560927632515074635099492477722826265978850596606874276014165434559530272811435868041407997642565067191217573936091757926185518812215077928493263191253014891746842312527288726669067594930933563659911635833248345291570344773049826844638385388476443152990923577791803169614575084175804740081452150296544599983076704126290189046151708663312021104503247533333612403526296923954698569427006439381829108688549458863711239168591966481034972165120344769201758517285456418454216350817467771103263276296066413921987075135329186160534759688581350177223306733633242814973681556605675718876317962445122106997431666014968376241834455971020251647776130244774210641443867141149173635152942994944335907077789264042460729427119595551309481197249073329313500694329620918590063786385921554889678916312029807923748613362290382567106874635103596377974092649982342333838791031114787230988097456968074473761120872581343177019994605403617873901576694214337188008488857188234277076192369468626972164982668714000043619162770551481118031527402049082901789428325981569466724208292881810665614731456383315983857930002361099474632267376589716768577454789992388775255031896727928172414401744216017932743679423919867526146406848325819665158525168019725409306697489275846010297203462193337294869452260642821599614960867283597986056410497037535184109464104573948581830589510091812481866917100057984667632119726138911601259465460205903724823669526658388536739655464560418597811305323201820037420691407184722672781866688697897067369240639438244605478101955868094555537127126420846693563008746884960545047641494362168392105354563979396264899798538189078784950721002727938231058285368469724647059658519997143211401518945636000782599279147306130975266161891695349002597825038023388806273294795964080261567944085418513605591285756783199983368194654283446564989720622452308331220085655638596024409376260914390898871835426773178790613734721094027064590620421804830233758454096590771501544146367947796517757513332985204867191961584103571148376876450692772226577993879170638394718025334043434338709692528556353688366282930594148786559342802791076141816720237671450876482173220667189280904911823705781027776853811721933203378701243166526012960512332680047634199651772446372568391493826170839964269877438927835455389598681342019881051658558573903580198835731689082536201556130830868607421478867581348275321617766283145178981303308447099217697198795603823321310968876997277041157975313301179348912966615888521542218866614578811283555418840154055883814757349489575923129143043476021748572462354212865700962413037301474609153111881321714856947222879558398177723053935956325077072403722064223564535106573812957401896654638857871873380273608145543973434462061115389863847879457776271644141139073580857227501251343552361641049647509653672159985834336835185234946243549115145972137705599945549276534920198267083084331729411259118637208070255773373396743977004822705586009604550880131836856707837440532353536061951604721280137224310715592194974162548034294119438655753730180557616805877486188317414223595441637577537265484769780684018169840650628153167753307660418021412262911971756044118859907910132817633537507964438827903952543373197638893513425776009179931257966612329047401991171448490920695856505470065442178163403882724322596964916215873014157306793937767513075319177486488383560072692143929305772628733175169217573227559185637221737344296874696755476546236860980672668486320415492040097774731927565780129922456563047148009662492948330468910037598361516657712584619949496208503842440598701204925557473495415990961197438699779703470858175869893541230136725535499449789636362095397462116594163382026975867387466129052144492460434960594379536553037113678661680134296135913747431367059466602565119705693877892480935906142383745984338818998364883405305695370085971001346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70452816175774495827795735522111001090,479958604479581744309408261,400169500385016218778800646,70457359891139638563532955323616924169,115168023050,3050424501049680358194627777136,696982703006230821012279327862065770959477,116242682488,85080734143412216007620653001469497979,3080135061992547499192057729660,5397411943328352264340736648421506170493899390,3773381483992360453135567295112,3733781919438559667073520112271,1938453072505124126963317885607733932200594,30830530399284500837764636974944918,10304662541229516724192954207572637,30506011848043778176258150432543390,461828407164757958756635299,24502240263406274219370601326875300,30506011848043778176258149627237029,25151445798269497118827035401425597,114097165009,4209150892753042071183292895954,115168154323,3119720129029576518541408604885,253228318989209752806616308309103350492,233350430241601706659713775,195868859424670205243167518,27585315141253940271372237661836064,101209379617,261155133526676654000935723,3723878398533908723922275439516,3723878398533908688737902826399,116242879392,30830530399284500837764638585557923,3109858930269051490465220039590,3070244839271966393151471260585,3763492480676610742045980365738,84566512556,3783299521305122734856098255790,3783299521305122776637540635569,102283252658,3773352469772257303686535320499,3773352469772257303688145933236,1399390647724171516088860796796498999940022,460609887939227939716797367,115169989560,84567299002,3119749143249625618192473396155,379621450313938518376616892,696981374102783336583550534367036677166013,3733773447659456241663342318526,25475914764209097614608468057953216,85080734083956028483959120700346536898,3367345621852282965716307153859,28883270503974387380156560709915590,3763492480381408725488492254152,3723985993964926174641589588938,162184964378319173067663356096038966219,3763492480381408776077034001356,374776154674522877107835854,67798417171261758075678343270517380051,127895220370994013727906730510039206600894300591062,33650104151658132509656,2476177510334501825987165656025,3723878398533818651929728488412,109799773149,24339961177119318538449306784011231,461828554846790343225611232,3723878399419406482655862363105,372366714822651027402134498,3793181271361012626553895588835,116241765348,105504740325,356648170878889568489378792,571731539559820266956078559138598772413417,34831632655246777521131,25475944477188039748974511996179436,3050424501049698372594478257134,111949288431,2416744296976998197031158060016,18824344290380910050531342291866611,287123632921345234632269049637967238134,301057360662648111433389047,30830530401702795198825277953577976,489630011036498777707058170,3723878399124258614864468775933,3783299521305122770042350179326,109264081919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13640150352452052615827073225696087021833931143290834242233917123462438329736553556752848619432427499679841974204989549285320099917894881224425812076859367604765100207925912317196681261275281271281810954302928295451122478757404407684513513832271136320595309409747851509080472032251423962959181647969320804525051533153185806208408054974510886942761090831149881006617229065925550753079426317337182584732093936020509978937179311893692220739740403362040941677099413587749018812419399604716369091842575470579816420158696893181855558587612635727914623074454313748401853291524789513132059795316755928830496303504306956677086301348952377002909103734910918076003305867010131343230723529290532105615376232549863452905528596055018521658918218453931960611568673175955959561418252734690795366030043596346927465807344818944072092888884694656981583027663378451290139694263323701479041135084453733939284650562842323161422774833722844132308196012451403601179990601543721315608023974315929775542950631622336417196104839383690849559204534803381966227984503117450658037879933815026321453690159481032169043875032480536115233658578870098558757161623702109559808078099370591078989665422515942004736935014508966065097762896415706567933531381240464509529111714976847958183944100621742980163781556032347304313481008562073206144366481865047440093502350687237779210330323568259659287339629198233891663111064637604736080252266826949679645605580470552570313603697520672606131002052694948095789426347920742120210153685879076784657606496341306465134081952496321442248509430482167833011931639985716472455050740226269133462854288333005558250864173044084234021764291296266559610652033692587906349326997192935442850982765227169101885677089156322826054836008327498067858503039812569390119020473094487573485031909449628224714222371320061887553403868205076730694454515247252104664938248813334967263435059429468225331980449973203772745537985128590819335844836860575587463189701998389990144402786354700315617833729430295781342386761422256822970972491778727546398321360802973417131189307344343135061389686846296006069885907332103350218325222341756669094684909370215692897453630876372460074417516058933068107832160658286956917303815448369228693000507876654187566715568874852061349928577065017295596432124183646388662683636514552174079358243906794661852054294870356396184787646001233541581685045690459942840088894494829341072129348481203326540965697926682191426649887931614377018811382245578765250142892783222487393808647612808709725567540824538197949098264665565591192278236445143066229097789112705275382796155010674337386294109153985514575138103664207407143855182739525085106150551080659925565177005562309920839082611051813656267350259683291966362246860568048126964002750678106832281420349745117784565135851332577702570179699328605952187555846008330885294442587597648389448642597406679730081998131014167402611204905202984185859143521296565818809268223051574685444239617646843094073706584692337692690855057804149741631859911629988809798528627667237652514020429970489231653813837159583507533569421810660645157964414122111369867934168144208854582452068212110577053427422722147992532336954790515249084685950132760016244442702)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [32470161148251430589448,454574999821002989960434699,33649959941898096776205,2228553227175809090343743525902,114096772112,23909826915584906826770,295011108088938300936131605,127895220419994674564521869248765150071068923040790,33649779844097590301720,36601258895891119215642,26861378024972473799708,20852545617317283669686842527323165,23909718829193849738271,34684040540910610682913,2476113429001218344082526770210,23041728536384761322409794609124387,3793203041324257920268679124004,23909772878986988360741,32321614270791040504871,3783299521305050712447506158632,696981373615698460698393135481845781009450,3763492480381300700669818606636,224887063754246604966532142,224887063195659512342090799,3763492480676610709047746139184,470287197922664710911759410,459410703171527897864082484,3723878398533872701722326570037,10304702164986902995967419068748855,680637185043761743939122031412482794525752,30506011840789780536690616122512441,4129922732009881355036944897083,3723878399419406515654096589884,3773396000105323967916474635325,10385831803405642649062245852812355,28383405302655085083929149466463176539075800998148253274432952191296377927,374785156793719442012574793,3783299521305122770040470344778,6302367043769875817629386576486368790851336635313582412875,6302382013201020692849483144534431034989594528897270715469,6302340103544105793142737489585961502713940914572399121486,6302382013201020692846157478287591083029850364773884662863,6302382013201020671068085995347529421373875489140719129680,769334107533371240950192756742671962270479172146730065,769324972166845244375028480315326327574170425099981906,30108185147923100734548,32173968282603196322901,32174472685761461818454,34535655966782998516823,33945288098829181195352,27451890065298370401370,34535655962384952005723,30107896891158669956188,30108185147923906335837,31584104822205691008094,33945288085635041662047,340930363831959589640279137,336094069753274360757032034,355439244338615427194229859,355439244482743809678218340,423138205676134613663028325,285340291935918021595534438,308303831273901293110203495,253902021312832249476519016,454574999821002981101966441,379621450313938522672108650,374785746963422407639733355,1257898213499540007081870234732,1198400920284492276967687263341,1257898213499503969488221246574,1257819624170995367112986006639,3763492480381408787059264885872,3109856503562975099229216085105,35049271596843900279592537636476019,67796956609947007405797159546214552692,493256788495342665231176821,493257378863210619048629366,4120007120223468589941995541623,4090253029095270880087980479609,4090272371908672979719595070587,4090301392622498481251604567165,115168220286,4248709354123799555275068380288,4248735956100614165207198209154,4248752881947676631531862561924,113023030405,4169481191609535217681524429959,475112864947218479671547017,475123491568991181428036747,109799380109,109799249038,769326433668504356007885615631655544692684217963418767,769326433668504356007885615631654364101063500552115344,769326433668504356007885615631652298065727245082334353,769326433668504356007885615640118173003939211862774930,769326433668504356007885615631653478657347962493637779,769326433668504356007885615631653773805253141846463636,769326433668504356007885615649789579560856245260424341,6302322144612387684416599288030568617646374608521840465048,6302322144612387684416598963254518595345010269668760097946,30255578934535570723996,34682797512225863111837,93911516584762774192596873059331468908110420808864,93911516584762772894502836877886160315537856042147,93911516584762774192577051511593067448161938347174,454574852247070182097589416,1267804147680352996499180033194,295011403236843491831714987,276876482852898319552910508,6302295194520589485556351816985225915487729750471593104560,24795342688717003560117,769324972166845244375028480328627758216888318902834361,3070237586602510439716138194106,285340734711818994744169659,6302295201463212922828651318041965980004022109065057047741,2060145022143449308805405611198,2416735833167861145145346495679,2416739461273719756116578145472,37488252071820866032835,6302322144611763203657355843763746678838968099201168872644,20447046011897116604632826269275334,34240327906621554660552,4090300178973663786233016554697,51628402296375509088910312397243346306400013885253108090180810,37192960029468036306124,3070293205454462146271476520141,167502525477800362327216208234809529552,2347406355559875410397355840721,302267467019816075650634963,664272391165903886098524722651838063973589,3070244848421623515705372251351,279812878904908069674180437794372588763,696978715322273227600782983254887592301792,27156778182317086840034,268409573888093161519682788,3464748113023190880583193672148969444764459236036516557968972340434149,422942081642192437664264523049443458811036751831850500902239245543,1049896470536797712518548264171,162184639830051325739460439622682809583,222468326869545981184349424,222468326869541567297983729,6302295194520589474667316075515195084659742312655010272498,3723878398533314149815147074804,162184964348604980624268238839980659959,264782796933714012697236729,2812787166336308824630218069242,2416739461273719729718365951227,2238410805652363463629657445628,2476152119202652831874722731261,411048357058066173695497472,287752387290192794472387844,277154422952952319775224271699651990795,250569863037254002317148130494045099276,85080734133502651064185549435918652709,3060342538067312729345789695272,3060335275214119078536250463529,84415389364680805606876328701983331627,253227345304788505297110627480798631214,3763624253738558737806075499825,85080896402689045958799755536240186675,3070237585569438710798272664886,3763492480676610673863373526327,102285612344,27451565702741575243072,84416120135610193865603353880189965638,2416730997464582686614689027399,3842681951956134581177951196488,1248192556024252897750059400435963356154521565572306256,3109856503120181183861853427028,24989077562165678022353925388539221,696981374102832879579058226062518505870678,4159633292952730481638818846039,36601709328421623698777,549962108708018707482251286044621739857242,32173968282603196487003,3060299007143878265346250642781,277153449228916991009307096971806905697,24795162489736195118434,34535493832798366831971,82955769188,32616654085183168976229,3060328028448395935792596391271,2228553227175809090344280790376,3109858921414632362678089487721,27599608148458812937579,19148892559436573398894741836928364,3050424501049698372588841571694,22717170333585195676965467746669935,4040787420632753455921579234684,380168002392596665094567311982422365111180523290695045,3733781917667456045622029194630,287759176754980183470413192,2069121502376488532258625379062502541661579,6302319152918848332936283536514552280131435030554189927821,6302310171990930046391424494482025460420866413871505249678,295011108088942715088803217,85080896432399607344587011642351162771,275661947511497510402856340,85080734133499023252970383310096602518,45677323562231731524274072920384882694458347558295,2357267558304572857436169508249,156867727846910454503139608633998448026,2238421686427551918456736683419,51628524928948602501540220165619318058748227340006901564478876,295012731672674566862411165,272040779520359225272964510,2436538037945628872629344212384,10385831803405641748329126239180194,696981374102783328122250460749541778822570,295010370201160965587342763,696981374102783328121069797064632454518189,75529227005228871135702049142757231277619619600500240580482479,3464754696045829981900912694822764478343145596715914577389790911174064,3464741531808504156713989664116356469787044351761618740070443944416695,2297893588806168727225953850808,276876482852898336196400569,85080734133499023252970383310096471487,51628402308345572383334446656286684345696187891292323781154241,680639844067660772995213827211660831626690,422939871709999857693183142730921129007730848832784645350095492547,51628402233514496299536222884534213421238488521981165343249862,36455018197933184128456,34831632655242214118858,3464754697251131633726271844630948310164151315826931946441458862167500,277154422952952319775224271699652515278,6302295203655956055125687406746936054120251363869039695311,35126023839124121130450,297428959638095568348845525,24989077512599129068293971209983446,20447154954256206821151155791467993,276876482834883922386097634,3109856503562993133419739551203,10225193418219527299371861103900852836386578946086748231159,3783299521305176813237878625784,28042438110221288936954,3549179592655148540,27156489905753658496511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1084567688307453018933579760093459042089812670909218260463027028378102699593294969789407552175364005499811840003694851847733909630351336165889487530765233769016075096136167814853178161267477454433290290692588153963701825424127758909017154538966536541213880131337835880138116010042724493161382114729326984725453002232168747115177441069254097690951066621814932526576726537303803650037053399778284155091478538438895734588532235160932916028323809786516218397623186502121014992555796070136302285553169797247715502602095861973878695958680814294036554136740847597293151294782980679074156146049932111645531539060633699829660405291573718902433924339684999459011097207505214868750184665096733706979258448778101260946274921705147401510792942416741384839744530772568659981881979225982161542881552569435081546239746922174418096982659189178030782279516424354116116241974273384934958174740336939143859964346434052007147231752989818776157357721490279000097182122384985317967964430541509232623479388419549183693579836262758360371909481291472989346433667145562833099183795746025241220967589906278342246081028180291574863106387123702716063754899148016097247882376559360261544770543717384306170464836656522486319730865470373575159358898794811622239596142499115131418722329919465118280707164742094191694734541516349205914362784364790246026603190526126683533390827430659204164053789073338390832515075029160800437820466985678474772847533657232899371001497430669189205137620308528692459719412516002122280643212250277988555550273434724920653413873711120819908511885513789250926404529907312511396638027933064257900369910672664038008048727761493746983964811020623840031199510733304873867422615197408191843613206749659118411578487897190677298500280449973675555665113500575158378156509255553582567343018156316887991118573034831339132685889114243724922767212114030140913093254490017787824389913174806926175802702426692492739401285172824857061885340177777547687633704590332044968133559641505477704019319191847169803852049835547546756656637797607293620130488026978049079693112727918546158983589059937285016635997057632296970205267662223003297242822752015344343847639538894322969627772922229999490856478794406389629797693386648101192267699053784101067133064457933960023112134550568908263827718373269599855197731630126163626129522248615333346903531155433345855805641796610419519887916509678700756931027275420085064080785743214945943820730668337519264165802523884572552095806663549478506883218511006030605877262660295852127384192054953477120103524723280241719314276726259727602967634132514591836200377062943113256719411636438191303006749258196336346017529507332448440512290475524168931443998950905297261478596021921313448066269390537930495268437337947409928382949874763433484366009299332131929647445966472441105647648452880705174639010283140906876713882861238633102209314903192809221175501536428119546971528319346327494460159155792125167267338220245075130942175664569617569226238209297880532023753786207967478843343806507053710518778820410067729143803802428908983328801054166269079725727571958154061014625059835496852523320227826058414701769948721496837757513542597435299633799228658840664053440240813034154633550260815294353472482013824006411788989112139885917537491026947361183907816877543752475571874793128113461904656935732753987750064137970563003195406604904070528870767098279651987676052277213315904844296071822323623646942792890515536395670126518680018810112395851706378886572218096778359384752244750551973964568791077886270728917804321845915804718740238115173332960010150092688676975064980841942301795065922017396320258024498662093734204879684203207943566382871626779837838453952053911507049676253164807813053196228009449084691000167733010689292117798054994320360807350876680236177323312689097624994756659970676735025432993390373226022042265134133627151793349004751351193598624385094782541)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696978715159984189434856885181354175927810,227305653569584767202825732,51628696580425821138706933913092780286573557063689242737808902,51628402296375509088910316385089632552058103092234663713478151,14929656121781454110424799922886154,9817300338970560732908300782048781,696981373615926269470915442552304879703569,10142403264407387126731452154549778,3464741532411228570856559381198205737408766594570153860865414573757971,45676966728519847455252540986664868638207768663575,67797605706495997293460516603259196953,85080734143412216745436372754323117594,5665069925587676673362733793092482113867028016,4090308651047897084812523443761,285334978570979689565918771,85080734113695610434880810926968804918,85080734133492979066594167933251491388,51628696595393059718959261076911801272516104398087838261483069,2357271185524969736273956116030,2228553227175538874366101296704,85080734113695610434880810926969329219,2268172147088005049414071227975,461828554846816746537981513,30992789678531565876414268742538826,29856974740725743986936139279144523,3060338901991577922423774582348,3050424501049752422387882268237,31288488311733822854735,380830377250577804051322450,2129514395926921905593511450204,2287990063768852693607158781534,1238086335986491268133580740191,301058541308287839143499361,280496766211043776005379683,10304702164990592849198520632841835,3892234614885201898028365321837,4143813095423579758,85080734143402544010713867017989527155,273244834714925284021343860,3763492480676610735434146158197,3050356800613450082206221506166,3050424501049698372593137063544,4050661917871631396599383660154,3050424501049698372587767830139,18243686561005654557808087485114705637470836352,24989077562165678022353925388408449,85080734083981415483268999769270228612,10142403264407387126731452154418821,164842770877145995006619654817272469129,3763488853161210035830299432587,10323273131373531958878941419881065943535282471914682128018,769324972166861573275450016596651392075407693394384531,17525824341162468728607610947966614,261155133526676654541411992,222466703393909317098968730,31288920883831541241500,20365421138231644363140675460994718,422940675350703391940513762569183625339877712018823494343738431140,422940675350628560864162279166484925396243997290204037401288545958,6302382013201020692846157478287582620549113062369661720231,232516856104535910313148064159758824544765572741313952773929094733104817018538,23909772878988867475115,34241282748907394602669,30830530401702795144782082156172976,374785156793719442013099698,67798741600669224645452894423341995700,769332645050386781783856936428851785887003218554820278,422939871366687930003684317571046900488537460535122962724284962487,27599554059083795338937,24989166711981803550128392893142716,152367255374054305724067777887879167391407429326527,2227012519653604516969650643044061765899968,20284568800803837126079475362961091,30506011840789780536712614946051780,224883226723241147033622214,36602447894566155884233,24989127097901136677734560738088650,85080896432393560500852723380489983775,696981374102832885625458337764288428250915,25475944549723441243813280402446258,3763492480381390772662366017459,454574557099165003281635253,93911516584762773949188149564776446500998433380278,3050435381382074904257051629495,3050435381382074908655903446968,1257898203758920411675060115388,696981374102783336583550101968689448753085,3050464403865959064571037161406,229723357652873638582654916,3070233959825051595825124317125,6302295194520589420218149603048050186883957054010386192327,10304702164991035805212681543063502,769323143862376638210223251067217615662823714679822287,44214974365898902536844484252674918008472383723473,2476109802076023400422259136466,2416735833167915194939288623059,3050406367162404153156858976212,3050387024349290319090063153112,3367345621852282959114673985497,3070244839271966386558696986586,10304612959555172107361790160672731,391706724553847431879595997,238184952586128548187150302,2228552017806835285576793921504,272040631477986096472168420,31288416254140858669029,362686601186334227162306535,6302367044866002029294010153062835560009706135807690708969,422944692965566191009720925994403271255569147489267057148569491437,302267762492004611255801838,17363565088512509717354553282828272,3351078359224915954,85080896432393562272676988942349211638,3070166259093691409269766526967,374785747035484401603123192,30830500685096632955841576960923641,36158464879360094443515,36158356792969037355005,295010370201167567222085630,299836035532163341689296895]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 974852884723818185507286279145814318241527290675080031058152587241903221308494999945334863583294396465903981304249197711710089700447050387864250246411919945888826949321246905815402590729120269772257163122489447307422268178627968185672628759698392507773942171650257766423310449273019251071008653853043515893320140488177093089593125632726005609346850102868182635531396660123922100259475724620037158100138837915353618198117969242970731182556521117025397311626996645916080376843972853928825196692347442374594544792320478906531231056612190736164695109517286505124664862313564196176923818572286146028747468539660606605691103268628672159401716024386791634223288011147374904321387597206814335609823932907440735960225043054498289920419475096278450238534378493744839024276552916653069481435018465389213750231944348571712163712251961068452725216105188371468545045882035976636929442511328482261876928694708112498460172420959408215330930326893763448283664198997172833377114838192642355645456398513251968625511654480820964052874469724566214661973412856466936020287982092715084019577684292929305418488568400634433844903798985909123263333776369950626717820405975249289279610994844320497912151216775315419619637510059930765339962726635881757748085596208789084707023421587779814942492198957223013316954241641788233617612240650037346434022761025858213007517255210208002337053234407453610571183753177217066839400263756104209290246479834870603886965220633663365182483564681364936809606905787009099529175533566026142799176709598056441037425765156242161749747472613716598385055024014370760633658126843460246208373913187833018580213509108863164667404460867289359844820796052168449816789124591509829289356624247607762810745958685851364223295004792452749061666653097821560109122540596408263481902286163549478355436785629909423571543427230154506628791212385416859385364943101285550875741400842551583810293124785877157093582904942250814317892945228467054067921133273453563402191212776933347365459797549512215994068252137325134827089054946110795828175670947352308605215422226068064468985260613198448929262923223746613916787607944810900653616747715339326365308868804741366069397167552082381293447100857834996743270889750567646176846966683537664917731552801285853762222518033224183780994959834905896255577507022045367263606874184680780657028512688025668969720505865274831043426553343437064343131042700849132636885581292758466553194965344496529913933603779836950516993403718409140609091649160064411838322714686548577934736637730784051748764778541550234699266878203491479118003853938821617763875100428425367843542353260436379885508858118108367923922234028760745832563835039715370243642734990276478760414194334862072992364220567113920357017315610936332461047916412943471471524775841379786032494709364803251477470593414794322310522700002984351322217116353594543259240141857709906244983180780911543346127405528920325227489957338447789484523058114338769008558537198826858224044095788223498269040456545699874114471994077983626547353730696490278453091508728828150511905267368246902168941547624635758985139394644487545849247861581009481948401706390460783245537701941574456462402794650832445070227167554105031725600775980528848329483613476448430390549612261388949549704238697048906720710130553730)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36601619197035313534979,550804898609266247932789832295062168526313796029454348,3723878398533872664338930374674,34805427028982903952681496392341523,67797524626382444011397843746247809045,459410703171492704633395223,3070196483124643542324197759001,34978125583382422362138,3464754695844987282216518505283353972099691057800415409503232440571932,3060334066288227397516945201181,3050424501049698376993330567198,256319135028193776497268771,226094366260204621716723749,1260165177169609706096111527340017896493736958324054055,2297850062753611581562071128105,2268149173217337386396398393392,243021246520722781740603445,4090301392622498481252409874486,3109856503120181183866148919352,253908023169185270478725872963636598844,10304702158946406833337084407158845,1911609144309572031850236909630,3783299521305122776650427078720,411053226980487224038824003,3723878398533818590357076351159,253907698650631610280138872415893887164,251485055405562098671294654,2228525421439308221874971842759,1399405934251662283881717739806117116680398,3644784427818549221708359276751,362693684952237913229596886,15416473566350498960768513977293017,3882326258719940343936451811547,37192960029470452226269,3050432971794649077610860648670,3060255481682175350000681490655,769326068516140595532539413835665029883380810196359394,35126834603619243170019,6302295194520589420218148872831786853852406580913374927076,276876482798848542256011493,454574999820961199659194598,379621155166037737070303463,151133585935835589569190120,459410555597586292834474217,287752830210208947914610922,372357417537512892522469611,272040041236183747312163052,459410703171527889005484271,233347625940143951204358384,372367600176287969400625393,499298908349725261288806642,454574999820965605759785203,251485055405562098671163636,2971186666095715317053902723317,3525789856442185959491767671030,2268178192159897108293098445047,1238086335987392001253194373368,3109852876490368361153159928057,2486073775323033812326495164666,422942081519592792567625691420453670628301310257183345468782582011,1238086335987229865071686883580,1257893376615922043660958734593,51628500409012275496113560798442087261888318253728158315092229,1911606726310196707220949702922,51628500409021410148983048565862396250592305936156971394308363,3050430545678742395942117087500,3367348035571725408464978876685,4129922732009214690340228733198,3783298311641415384663353432335,3723878398533908750318340184336,3763488853161210071018967537937,10304612958345950833597208045689106,19797969280835568923860868998011155,10304702164991035805239073043880212,10385831803404904617226887637539093,10304702164991478743359784409110806,33832327020622881016240913838643479,33832128924828120053757393903425816,10304672454430092956103678298134809,10385831800987052239343518724266266,10385831800987052239343518724790555,10304702164991035931339861804751132,10385831803401509677656611004127517,85080896363065285472934564519535352094,85080409565416877166995646704291879199,85080734143368688774363780433075673376,85080734083947566003203784101304637729,85080409565427757499354152972433266978,85080734004719403193737504735049455907,252580904514281318110729845164036495652,232515309911129945651073264898693894708383201544829547134754679809095306484008,5575801602602520441315007444661238847437478185,1248192555934793988723529972610682611881254232887859499,23041728506159402204740819974920492,1881862311311949374133654460717,696982703574217560389443564147258583030064,276871612173775768615229746,28383270479881270318929765856366094560626550413555455488550069971285874998,152367255374054307590207914121640978149123480033591,284125167091472341098666298,2139417916241367092773257386300,2228535090779325331316591237438,3464771153100296464554609366354423984530032386695758040446788412545344,51628402233514496299607009592465142175285684403206113690556738,1146449026225405697565400387889060248429251728704870734,17083421740314368055436590083911391997027129699,1143454774121497694153476592961520997231281315300219246,422939871096959734979629662523483447528506893173888840248389802480,28383014289623401373916014969019858403364596055687055493227588982238091775]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8644891722093824140660155392800600398397593097211355333241564156290120750307145863797351652348085624525515132777905555357883523479197281154850984040130726695072699817501504606354439451577597171622323381427222682584081619014086942558815464826744910150546980556738304528234318775767566508544401528213054293147072877903875520687232889337421166614154721126262298528579554959266064238216185145290753512771654109909616736636065414250935654048516410843635318811517308108224521893574568534924243404759889374269965221432432558669329882894144990702718837865757777954293106671327868585454692797592465202200331149425704803934770883550730739119053520128445652157513528807463667791445039692452847266170349559082037303316044969178249828263947127818403219350069632775920298390445331206637242008087566685594695804520733506177941373307284399426800725384991873077164433013871877243387788734695306340402019868239004208502582372039147164237149836856622087176677572047992539909546445313225754432653347348003823596150441467714321851385762068648363582625551453337948543558749029155836314195596066127749987350355274349345002591356083428174835185000718622441537554305552868177090696384663413772402163039728778815130555731656966781442676293294498107099428442786246723645674536544060340785174136212821946803358435743323536331213127732562782655061251920587214283434452493566487531116213848560324581411031570842518069654059348303457206317182082765834531390383520135391356660661642272658816222905221129953672890425954396418480910505986741622941115111473992186412210972058022238260562928587646389180486901078384363112817434198126164643817204807773725511169345314848509807767459351910050209007790711188880814890438649912268660182971515055668173671957510335441798608112697419073135382954657922915389204174924222672711178496050727811185302126230470481556719418668249843186163650984967927281176173095685312357639569835144049531900498273217628891472670055693147545416741287127043549242234603755521975148942849985116847160459678254617001139711488526513633838576831757878381260477083510431102673447536383380726367700690039451370888701573991358375183472591092569052617445716199470489864082436776946259912318463605598275334080706424156850555973711134098693803709429716499647057985537756842735544099369541168179767827999538014109545263577782766643584752652437034548350097319216160924523922087353158462110843975371847482452874221702136627416548599682924074956744574009248123897115947103340713692664176055609013577862819974280213041803774224774875322548590122354037165575183523860399958150788477490048812750300790405696489569696196824447137498335239656427870612592941156956402749380828163190748753146062344520684960712597906951481613007489116233430660729680427016234431042239872257344641505031766562397397837925981480202517997039825181547126606478296123808686969308242203666234765614113510377207443313786942374099520249502008704109974720319300243754821932009737230745279943841679293277788544010154235124036265687297314179028403959129114067615449267086204314390168055895747898779174076170478756134831579346205300084670827002223112693026769190591823099647930085195102408928467632173100294349616149294860883572402338218524910344645789120742376827510132452848571264612533370580638209231957001693)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [374789290035334453138758148,279289906552890390252821020,461828554846755163417287238,84415795537755828520043395090938600110,6302295194520589518232099266855886524144097309351379475125,3070244840157428127491186432694,299849025319003235060816568,6302382013201020709183036756739477281231575685622144867001,374784418923954293264587451,430393531643407235837729469,1862074615858022673997233527487,34536502762275232357056,1822460533715320677875035839169,299839283726515937513872067,422942081642192437664264523049443458840758193107076159162390584005,2337464144601003531920529038022,372367009952535204732902088,374785747035486605189782218,461828554846755158048348876,14929656121781454110374215408589518,422939871685447001042064522653605620531742851761362970076534971089,3783299521305050719057461844691,696978714916476429529413804364936370363093,51628402233512669021114261295114374744717585911270356649941719,3763492480381246611295070231256,10385792183276066169276841876658907,379621450331966117467986652,3367308141019678070733075487455,631635859755516942799583328910709858900704,6302295194520589469222798204869331904551135240385212357345,32322569069099636366050,3050483746679000834445918477027,3070244840157428127491991739108,33832128924828120053757395245603557,84416120086088964778120943507185507053,473913974660849086315436782,85080896313483610685433767993596615407,10385851605610567035968202602879729,28383337861644374271438476908839063353845977132652875974944354054501473013,3050424501049698372592063322871,25151445730569651220407800007072504,3080149578991026780494838078201,154868611426354835881235007183481543420,30587141486457203185341765692726015,3773352469772203253893937109792,36159095574647381859107,272041074794409176534129444,1911609144309427916661892881218,11463808176850924574151293034984236913711750128,3763488853161210035821708483569,769323143862376634220267445661510491281017884874480633,628619301876138643136233921241972901813924332042902343703863696383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 162750098476136870394756860400665916264293284142131810063205611958051295348904159344090240204548032494009353550229701144349344841358243290391813340320665367212503872237828846317871157388240437276477553955672064606374307508649852858791351431274245222805584894642158417820494736418693867179771589108541104244268376870988124799198409429362928298991493555038166569708368511010942498083329095298143555708231759848924637367323120871901913631978314551210938264424773762798297360450132544126899097493835145763314794881763096389686852426167329739296393323066557078954718819086601270962255195666037510091547869944156909839525705105190496274419169511325934107050105549571652564228990366727429299432947242450208943179778994816423109201892624773963369173607683220199141948498307575749518100358411621100104987200617333003787127868924187240152687447681438312780745180957684162253017405940082859464468573075863206178186022589111968843864197504042042029650553469315705008520051351193474257100997170617062180391521611617968686718178949003599725870144165043595891593857305104331208629564288476628621442710566557438364940284778770930347180643141147309642859583215546129893692216442790179476436496900339070942679184670395706531118716402321819696624315633354372669504424738975367345382666860698667322949872414399857602723883547059916677091713141439075962908847783891995475638338664435693490818270083700514945567891590004384362478749150455540275961459862006174902325918637896579463462005529129496917779135913386564156226267773129266212362723988857283997920033856548242119734857295581978240660858025109015808290830025324720048753272756347413091622928712589453975947573100782323856954583189691061255508087263206796627192307485619921469244194714579717708096962890762703865591997171133204840090867620036682039286590640268607208682159692623415573985820779346977466407098351242062927029215962960500908654987841938278850944480019010499345150420665799884281675892113580211262398422532573169121407204616611647687298582466425792861385027601468971103116042873536720348922926446929012542575659733800521174397355338287602545144211519462020675730684831172453589431273572031108264287434909078975658605417170538524429825290492708040940138091238855645626337426843835138985349415474047667998453716156554196878781157102903546799100527776313387141521015978512133010552983109918497863974106763190014848447231459320872874861848307792710675319550930835476537510941857043249962251658048662941315421515529904478902945055583993273008925878335737986654518306070248335658348714515077240019586531284310995181736543387171496455405814152133436931084158199965713703219210159718467628768544115024808422552127120119505651445570350034069095752814529697028420487481509308890728801197553421573537975636981707969977181881195345196870427843045609444429385050229246797607848708393000478312620316300716128950419616144721289381859745967400992509100577315172253947079176776097137627821677023243989788667394477566470229182023057284018251432911656459747824984822500574818840097971348666806541693967065502696828406420634151754423736322156924381)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [459410260377623521054333981,10385792179645451697589230561958992,6302331125540261369471060944080377637934092100766724168785,3070244840157428127488770415698,3464723424026097896715981532915841233844375665875954341786756858387540,10304583310648117730904779124874329,139579116047406914187329197901857014482057622166618,85080896402679366139698865363563617373,3050356800613450073412544404574,232514868239808602145310789082531443812488006035796498631362429601034194820194,4120007120223468589942800850019,229721881895328929153260646,1257893376614985299336512183405,206044457448848812735083049511713381486,30107896902154591837295,3464723424026097896715981532915838578065979110227684776219561299156080,3464723424026097896715981532915838577416882561237206690979949995760753,9637101284108571517991506293017345685885185249985563860082,10004900213916384843997509579533419897776111064839196679284,9710661070070134183192706950320560534521313153379945061493,9637101284108571517991506293017345693707613675515132157047,10029420142570239065731243131967824836891582465264566017144,9735180998723988404926440502754965473636784553805314399353,377257298732733789697322249913220360702986409462515892190412697658995285105786,28383014289621793969897320717646549637498919278039875788590651782675504252,1221301295644089946777039743595388171169291128247327871,3120134566063308151228898043451325299646304294269113892148296451712664774329441409,5513815960464363002983056578463970343411130715377881299849054777449602,422939871096935778407712589472583256051109385207692858168724102275,422939871096935778407712589467266019400863257246471208932158413956,9637101284108571517991506293017345693707667718704485801093,3464723424026097896715981532915841236846489238553560589075354579246214,10029420142570239065731243131967824843975474504925377141895,5513815960464363002983056578463970343411130764944430253939788569844873,3464723424026097896715981532915841237820163753865560467615743884860556,3464723424026097896715981532915838577984898996671008674830503211310221,3464723424026097896715981532915843231662157431239369751226956678110350,2794064042771025744916122149666860151131496017450020798889837570213134890294254758,5621571819972005332966480402845447669968034280575841844374416872643751,29856974723800339718409384119147689,56375556011562765327535,3367337155829698736953710189745,28383014289621793969897320717646549631516500682803800605703596007051435187,3464764568068739491890266355432170254379931842680541916294898368814263,631625222361400860412625312357990850501816,5174273821584839267129660755574919706605919417,3464723424026097896715981532959402033084019219665187063620155637701818,32765309057824266591421,224887063754246604967484606,1911606726310214734813867056319,1822460534305670535827316448455,664292329748109851069134687919590429301960,31732093114755835894985,3464723424026097896715981532915837246160368499251118342107122874064076,4040782583748739252703300099278,9735180998723988404926440502754965473636784577998596807888,24989731261010918756531025294826706,696982703330749432706229756585634296470740,3070215825937757376390993779930,5513815960464363002983056578463970343167622957889847082319146637270236,18821509645282622660115249081742859302594127049136813133997805694901998970526452817117,274490611761449387114373297056504290528,299847252377682208361979105,222465965398034567656086754,3464741531808504156715086281031527746968961429572487442897536489790691,1851221156783989188807646457891859437591783,422942081519592792567625691423111477553030294616115588725403720936,8296868227771403019569471024805558698222689517,276870284008211258962713840,28383162630221574372446342994201543672161916881264765601918255320813706484,31436620943808122166518,422939871096935778407712589472583256061045550651644592805355134199,3464723424026097896715981532959402033652085154565049963105362896952568,696978715322154332163390025935079248534777,85080734133488140559410610212701117699,11062411080211254139451560693650012557232643341,85080734143412216745436372754591620368,1822452069906183584194627411219,1208826539343171935518875293334841816456468,3464723428646314577004218695932608529274927804307142438422401798282517,3464723424026147014413233783755814629822670580625260707847551762210071,10385831759876343176705040727317786,631603954388920033909855359428586725711131,229721734285345357396647234,28383014289621793969897320717646571415570726796104125854800836037127052611,1221301295644089946777039743595389646980916400491240777,960935258938103051344901953777969226539763399309688770633536761495611896704028801566333933525814940474698,229721881895335532666101068,3763488853161210035821440048461,85080734133499023252970383310095785295,422942081519592792933893190459457590890079332367671301741802593616,3763492480381408787072150281553,85080734133499023252970383310096309590,85080734054256347578266549795394035038,36601366995456180788577,28383014289621793969900314604285899769910918097321922904183283978536394083,13827463931362977752884127466519889262379867492,3181650572467806969008368059370228401746761582360636076543172866022765,1904761800730940010323436886414644632150821988614370808696357033379737061975301492,15603727121385763495625198029506471432870600994653550385735231413875347677515203419519,422939871096935778407757201854675163845595067166795514251498626441,83567080596662014917569561232655314434772307201558439010147731,51628402233512669021043457969723840873514287243549117345602975,3181650572467806969011656661083452990101891350253086414696646939581857,70273306918923603033882605121379061264028534782924693004631138209988836410874642754470970529730698675,213516955563264202261483826815162782685979818116457083807564792795056097369535,232513653060581736201398851318960846900717612120469185961993801047577171467713,3464723424026097896716346997593493622471594306055663378167423605874140,15603897606244774703560243266042839787443166485592047100650972837755387214459510726123,1904761800288796866878803753818572706260042965054203265452945498010844843004829179,232514868253288575478861589050845409454599579297072528383438152969053937737215]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 946822821707057503722119534007771585284044239833108456161993166254389367228343437109290330650401632236999118236051790121648355055233324815373955566473507371241288707646741577608966369727705293146014724853593210370620971846118673667130415375522322135823461535705002156768641832210799064374729265928919237324805450265683638786977401562766007086891219546545761864310540421330206753419409754045878118968668284948507058507965455678312679346598662333372437956477690101707686426955508216961938461400417105513921100837476224001374622801425707465062750445216417811965244380570758370650249882500562328340728960189760839598649990883188677266482140638144759556952897477447510598704822630295024448712243979381694748560922830247231859893268744275540697003549415757695801392582147926926636272386609908239679767300846449494934407714584354952415071881488669779938029857032205604824422039079504173377800775582161603618251532882317661817967033222435799587301745097517030583138811072175782626528926433940117817389221620523673450925365121654979521762171970007041063130187592010267992804018229847790024353391384075522211955088773252012021928309416606195190132383234170952992679361715975604279624254266141820547015059458080606119979376435529422999389586976397253328469883718971472345569783724391639646641222901112418069875183556680163890695304986502597610081015199546967668146834661274921667187665411643477228089426700362794071538561848592693669641265677014733083079966940242870271222435188666651138278718832372226503261061470738007920186439669875576378692233517479893163816929662596174485425933329904365411402667246480862829233698496394530997630956776261667329243292951395861143838590045914044407307514109604676943249313780318582780911827839913898056006832109269096625833443056793961109611501459430858592369776052346300223328909230719790112104430140359275760608505216295411249329264823559764957622134598304936881627678576875229878582042062526798355719317078960909525738043943496970344332493764273449560303712607079390749945485226503829556630120411366063317322687563017900078802941092931657213429929198793830239394512840192057156251393343420555902811729144073234006827469004460309246479855398137371033290941422074361378066824136954020652480961067303062895212209694069781957741187172956537782901695069516128840037567817114633306983964634208942534062910611087437788303096587531263834440464233976871443537583137281420190069534398892353672452350456135526809572777583453789456616697395186479830505523359409467767820969448956965218155524116481226617376901250289486000608461319563239664556469798558185611739236049711106689389792428031744022493480967352418474838928720607612599150674297480507005969989629525187007515002006764675362323728431256587965458667861536454733719975194528783444150932514736773251374278386536436898522151116769327968612156954528558221358951442181869051465335642737042927515340231448953550163863438086114013077572875677559614811419178420482154724049427564939139035413683156750944234953206758734089442638076804595560366099708233496864070119099864749741100189810405676683444653052025334466316743442839808700912950632409170453269319769266774881866331231289471461290745160096480787517768293061029710111960380941130365686860082580725)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2079934112619932664508394110658281942752885,1047159842570239747820301751775654791315369526931008671819842379807005885655088583576648589056,49819812197221849326951914746087206875783923252540755185770323,422944492196411325338826146010970168043101532212942273580782755765,6302295194520589480115821630059295837111034657241015427032,7493899816575020440640172062328864523028406234,15603727121385763657430952360931611333817661362994063895405138159269584252265437241320,25317308753662404241002200033600316991737733164800891035047379630275025069148293242859,3464723424026097950607759665992772205112293676072855296095626952876026,3464723424026097959589053138170835293095320511016715842908544193699839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7514805785238368219114236302968102938252445305667499175096850255976212990102408353741291507837462561957164453277503668672958546409262708327582667709602395449975890446771609376320259021319670179277252599592266319945796661920658913153570523740148799362963031176497410636039499546996884211737575954917078350293118342143548130862694638996175080925569148159336121959397670805626183711760301258383453426470791237807927092249375468918881976409826565627213580339646791584395542797229753892795965965987871443529223585576752289853718861333715409425505713661329929691576448893256031556053808460636127335686643752617916561287426313941375376409625935125519433555883327320942292355808238781698148912001518902900716908510477284741985836068528059061606738828217694211966417127144681275723406211073106878873992303000654836896090573631004441457416557359472169357526393359484298309303233631518625095889582600420017882053992764937639853438503997473508994418727472618335049145370108308058031449177951728199252132226262468561165745282109135097052525749467263100975342136686939836569308880938017456417811529597699636515814538975288176898919604805130157357840564298582661694772044551003229584626446322352399721198264046289932178666047533744603036522584309055253198776002803360852993575616476668594429499199442886607718752743931600254412338903225856648998949909192981890532589130118682861143773770315059241748828779484003480082032840309728262725230604930415665918186709421918752558515134963804164185312465270366277648704010690094412931111639605338175329996064236682272216705986195699539347288636133509649770993557849872622879588834934538886647186172030192700667264291481653777288005283382562614037823106586500283609296856499687192915272966382053293604724041768749503840993236124476057745492764415841619543499581547800737233050671569014037903400994576234942472034449394470002197686519561202904439615113297687521961353194233742542864463868934352723285092497754949396385278234911205300983196187778276684583470414043103345816684389434755767392053543776197449312314141461377616879359574190737419232162592858374765393935221144134877494366034335509760646084174795388798213340755724986078868277746521467708951547338928666678197424410545546053040168161111806700826072098461504859709081027701168413918810416805283781672743522875098427155613348871871210372083641561309997735629509804852064742890621893169386338616143490890969991776803323134799814036447800362722063085319966309348282861299059365280340664877675920999030273115566853551318515833889157440878693639892642343515894749201995777774268802811600813523215935410572919726731104039792860499712236900033537669693928319460234743250657501984541263451021007828894485853364039786407644143561002464506317485312978903721651599657505234570874313506511873042508324551843052264125905)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3464761277058938258544952565923985859452880115399530208241287293083841,84416120086088964778571294673829011710,3464723424026097896716346997593493624337575990800542876785199899681049,9220421119245622115292469123201756593450967826067097198876,28383014289621793969897320717646571414240281835908142155259200075966062878,10385831793732464303987615941828895,30830530399284500387288126004830497,28383014337343636505880336432592407246468525007867125826557073885859848483,85080734143368687593267697176254226726,3783299521305122723869572931884,28383014289621793969897320718003421457017883982904475298127839410492940589,232513653060581736201423377238310447797816802160811523525902092948940228075838,162183666145628870042725544627421126976,3464723424026097896716346997593498942223530764680104345988477510426946,26861486056367816614213,374793864665728548914569543,769327164419186893890013614027166160672715102958035272,459410260377588336681722185,1260185640645902907242815131148271986925610843676156235,153831165747787574604781442863005670983106676171089,206045106664269075372632073703565042004,1125473186451626883978036085197965059662990455236403544,422940876217949944848060011047450462272620786114592157951839609177,5621571819972005332966480402845447669967806480266242996497125501772122,276877220524476501689409883,51628672060497167061477745534723269233576568976929759428256092,227303882646116099047170397,153551437575069246501986654,51628672060497167061477745535047787787234995703712915448832351,1257898213499882300444222693728,1267801733813660833923711410529,1822467788303400159957789876578,1267796893239991584389442707811,3723877190198438989235613901156,10385831804610435641393031767040358,10385831759876785952599403114963303,10385851615280202633383372511420776,10385831787685473950608843332297065,10304662541229516724192953669788010,33507134947786305012361049418703211,10142413177600879592720896381067628,10385831803404314033122381105373549,10142413177600879592720896649568623,3464723424026097896715981532915838578065979087256323316125927246963056,3464723424026097896716346997593493624256703869301697340059583712764273,340173277405336731981182143656257028093909201649631839336300249137053224345970,26861305925578472137075,1257898212762012445133373874549,10385792179651207171816620146729335,27585344862694772468870785960681849,41634798687264706863703163342787976931218660186498100852937253023572500859,51628966287656698503308159384526799071574082007643322328981914,991013917930120903529706707974234385883547,18821509645283395804028587850160614321259128527628164448402953559686498023993559818658,3464761277058938258547510818253757246769778643486270294182967249641954,3464761277058938258547510818275538641566384287188984861160947920314851,855652765419663900717624771842837175992668179270087967663639522665476243437174621269443357515841445470719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8994452856588038304794118799873366873282493766947124810369357464270047028038902981091872435904807296438566908943284082682460103336951940186087232213302381099378594573103514689944864624609463671773144794205933777596115057037111093914677943000687796766045127830734370358873964554014206484132715131335301965320141537819337933393636471440570744662456865004165350536499837159952831760764464805947077730572237379135642460111046699472779702727626064796956689491235957144071791458685074716504574211966543138787543305031556620264914017385138302016382531329478887592285912337788762000469072245460227192660040582851160837575749561435692364508085492446277623388666186955887036616845182630896640601900828393093343063869098817265434611846052765814925749615772916476376110618984804240825626201431845826536736207109757426454805301422169318025349214681894127976445745145786398493967966370995399474907862929089028623042446724565548769674361149878254011289072305599020677667494830506947116801625934328949870086453428148049136559064582784650812029637008604873885313618225415305391434929371369595866648261858273546306743012238840438443374078720449164920783268356824466040152109659087541269820670600863108091909845561015371117394449569125809832279813036211502889167863753809155679144999564359208669962348840950528898634759640371799735350024423111339202527969661001939433155991876507983465542617584801293802304227283289596657905509105436701177973297168066262766086422234606217608909782781879102045431478670619558299633936247324374062576374262901777093724280505708851389135915174364286065030597065157557693049024377256990436762640222209715823910634479428143877108401610953616401502846436663111507760914863220994216238991885725899380647058762158643240032728237871591354911807357596390617942438990756628320006834322216828480364672048897058245980653695442193983136666259336900576939076216224153246383182166923961743471081148689002694279425990463030491640272619247188801631124576564378888973872839140460616149092324281932150423568655442737947200242083174607389363736582839284924433043309120541082509504314137986177073182014184096376793403177220088659692153677673692840931936797878786325185684362159730306769783214351174711965331024794399305677901444331360780856992013102234624778561573146971113058944531974705338600114940845303728002506172974451541378871618624188917807871302043413925388736192903772854989317446130491083363930734530825889697171501227742762100812255026965480912586985219961349947093951787091937400935414593733436686092305548367982907916795485105113418075065390248783002499089911529413378385332604803209174491174900990996436444935826760362848533083071685585771236824936338760431372727273627292152965584706618852545246983744547612489127871832045065943141339361174307265576596632079993312298006505386847323418806742326615795972083396399800568200804196982359825130010901036038995354441776119920320440433497173883223847795350603983293069272014651167086483332405365727374923692939069874667553969276402150238063637101801088162833688375206363916)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10347234357126395805598548995787597698993954541424080573127201987885597112752982851413651666575907,2268149173217337386396398952997,37192960029470453768746,31288488529444641350188,3773396000990839734438347645485,85080896402679373814427116549086618159,1267801731894731082500184089139,422942282386848326768287224398116359107511936568078563698984788638,2416724951802412765802888602473,93911516584762774679523259980381724943385664070519,6302340103544105793140743647592284128904585203981978608505,696982703330828668123036808334367241249660,295011108070930515604153213,36601619232219685626752,1904751845872285582961859390028875058576854737811499892205850794823849718166266771,3723878398533872721526152504213,422939871096935778407712589467265451424062459392716592395390690199,276868955662447781113242521,127827493470428121024870858376203352788277290382345298902785702614942174570463137621517222,28383014289622196342073211156527633447507317426207205099573274692132971454,24989077562165677968304131447333823,6302331124077332288436166871412399166597980490184638768078,120973865441315638252961799672289469393,6302382013201020709179711090492637329271831521498758816722,34978125583383227966419,1350356085163768719940957568315592927519703,299840464822610166902301656,251482546468226288100484058,1350381344227652006460113169268179240657886,2545476757565206976544391209951,34978215690567396074464,8296824645043796133727131505009199097336013793,3367308141019678094922330579940,299841055298357802517046246,1225160094983677389848833212594101627855848,1047162826509747167435742071857350578092608879775454590911055503271645844419787236135501734898,2297893584083135722603352859635,1047151884791402834137347952609194473405175995453148053743090910233794877772808445398978569209,127827372053622356474660754493230678987433994334950245045000418414981243049232221785990140,2297893584083135722607916262397,232514426541522385101138684965649967336949769508124592284647681397327505564671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1542200515959250189884546703613232214863598731998819243734364383119567574567594805268601017696294609096308575034805542658423957871954871368083779632564065114149449897984154130236894063488137031268840418783244796924326169269839010264786928954526514648631303172700404515029822997974906633031486205814956172682444872212661346640159595341919622850269109025897452816709371070084019602377697169594937659990751369704758734619713348930591696738290279407984012924766479410215741916857848104980560222819613075435419257292147786779592593374092410806791592152387143488939148390122016650009710520190828543317327018259984170245564006517897181921058420273722786456993489959524356677204857025378791028886420164898194405966911197309195565902592018174165782358516215548148278562185341625846998975186000117984061117896147584182090994680322409967282976261903083334479440088206717496555192459190778449689756576776916947095790386896637908379904221814496411077774965120150761123720156039493484278154517561072450833663215028855369207645017627863029671465000141996451198051203426604215873905227403849557913167372630363593073696697388797503974329086183658891442395619279175966936210817615145000887898150275581624342748989302301829892977620773506641402189026383932804316496442690306655942604360497469532732824257046159087858745506104645064781429235556631321494629441401828979572729135963244561024043476465120008448827937980653044851173095976807325335191839759881930065575773805018025284509051501048714181841670200408336935673926092116106486816055067662409298379529641915910887496147949511923469426735209315218781844944264078762390654784684004204751431729535129070581483212042998559127119237921231021968932188501270625733292065208382133238261058281307004985216393679021252640266071726707846052020645089386459223723751591797850173617138469077404202185398101152401517289887822763257257574315084115796664218286438773549106674711223059722784808090868631682265791407775679930625522558169514141056351191350354410371153167793113007353910693938987974810879606757919101662467094288097042297541923600186682996136178644784628871471232822622997010686359602623718269815654920404771601844353359034992422943896560920045355294050421205376247537584149846050384850943583323202778215072978220524269766841181039700009516129823799103132669750173057273332603837816951027529229119515957922722792609676008770880293086249046723830479945124395941983120976462733406051234406124949616435988167943924139254027527301740787082988452486533163804265973795402096291290638051353384770611772121901726638711284611269939341230167146188252673793560157169043074221589554522450744273684078196229355113926722926436569456648688652824558560103632333707703010851839553070497332042435426169722365952609180215374245049144713148128907749968002120987294424773182095062704567031424200384184503252556452686267294948660356549316928338248782964200267802313002892127985402715681513016807639311567853272651606747211629102697)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [36601619159651918193750,11062323971915278016248355934078264169830458551,696982703574227486887171208517129172657358,3464736595294832133229467755451027413476650887824813196489019969152208,33797804220431612355932,25385530366486105466206,28383068262177702765040530238688193157539240761208650569219543018398983523,2456293086350975039905994548581,210378477620868030871774567,379621155166037741365798248,3070244840157410102094338925929,253897314512530878958672875987639084397,1350381344877154616709471567738671467996526,17038716781478371579774864499971863653250409844,164839363392725754119138160574958314872,123632970925555930530426732605666141561,3783299521305176819833069086074,76737593908561306246614246261107499496350828292886620559549820,2971262836539134610507590673792,1822459324789465032247671530882,24340010752750362258767647353644429,422944491902139245091185968685293834694457475999397713237924816310,2129514395926921918788456293815,299847253404458927903122873,3464754695040708988689850027669126612790839702005159140140641074718150,1633476333625770888197088149050193219823048,109623684960442133995585753285137944288245161534924,742369032890030069445939303704717041320478574965597653,1904772655797162873501254658960992719575719188142919528738726019953918868540794367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 698934498443894771851286168280151882194452276304570982204584882025538256328638788293601414216817953460753308581236554216926014800599162381646649706280689551287148411157112365854934737788296606664546198805260562867340632943015199443387647776038192397982255455863499454512169926807025199352240251634697191019409543770853204738771803298839736096657517580485906756244865206896716271291340846958248904247650177991664888885308791553587462129711108290108849182068915329161012155236560342412360761740259656692337814849158420835965883244141138086469336462308841885520708750083132355662981358699540518352362028268961915770164833986944117132282920586632618388127990012081187360672912490837937186085534325144288637076525151821140860944551783630635402121605121580675574610407681909122341408506314812080607400192230842251144738663366286385940447713882353519559380430376042854349646580285835439160346436796418587171268381927096676848643291233292272755860939126771292138187962355841556824000393331425531534352152570462066219263334314419823313334853865417222633646669235462663601899829773591989285650374857225916461106542117322399726953445478075915332338285780926311654926608174977764371727044338471192251322009378329126331071824319341524570786823747852209051027515899104834092873741146549541948211104054893035151283793409052874859392914984930792868569472536967901185359876558127605318813524844258947000837230023001772808797410965887512567087257183144281066725369817066077638566974530000391890741396602847218858597345139793712209340838040137765006776521937035641995804755284498703118887587520455070086659454724797896525893820990470167433165189301479110637618264295087252032719879998837360359807929188960732962120977420411639131534841534635891941179462959543352973100709737163474339885571266123940624316212846734088331986694429498763854140401320860763672916008736690291508963213725717115897603906082263159467344724652404705462898997149091058500045896170843547648191187891752815118999186835537550339749813461713768420887709815281659124649451482366796877102925781187385915669094438473686162402156986305969991712318482416105287398002231615682563289418466049466132347031459628890936185252766438234090972806787601626832124068026672032210259875743078198696808856784076256492847589242368799347485434822074912599965917098585813872837969058326160812446661720313977222642764995042749534545941578295067725288093760276916443087717513534914340182516978786316949638312658567646942304855630530765326346480375219331134734331699092866454461338168962661080159049874523827781970110082291945308817241197810976023149474491021428795440105622196219405260554016408736552835579457532574195725364816166951662967889206425758602427407501170628131715934267979275523368755064326555780132491177109687452748312457874567442767381142895391655663442976172943585951809892602457832219422214526768176104221135417652246003545052638001365680)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [299840464858430055638312492,1633459053337307130632313672755459929155183,93911516584762774679384607064924622828408491648625,272040779574323240392762994,2416739461273719729719708132979,3783299521305122776650426033782,3464730012472839587131226550308945236273261595087212015371747241666388,15983806569411477528863550913554261,577740738759210812852592736577330068018700266103187296,276876482852898320895092577,769323143862376650173518701107294876884503828817684360,3723878398533872699523302991753,3723878398533656460770491017099,1822467786679834455706182002576,3723877190198438969443599296402,769327530196183888688316600545239953059964991552792467,39315811914743077431125085373062896379195087621374918416756043655986489249,680604615468953804501072456292040583096229,31584104822205691111334,10036516914042751652013307059186464164311639978,10304702155317857622291826936686507,664311603554048732349734839238906694379436,1257893368645937763517066946477,20852545597974175623909246756071344,10102979929994730675863032860249612426123487944001250011079,18256298122621367925345027650791388,34125698661956573462974149330095207335860506061372343339806447944037771238,28383014289621794362302990550363664835792112913885355384809680165211940842,15603897596290358259722278166110375638400666399896513539126587495946181624959312734207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1566531529202624822436800363916164964763960087802078632850175824386910688698934106918332821342507905350315718272939068497130651028295321665888611215710044246987069442794304445012602090205456423039325430270035898358827268186345628069626298914037965217727890485083026280339790275333480641904150748200402287703332599830387169111104238878919099777909766148982975365230791558837769005467103417484480942436040467731037305434601716496766836956532749719808347850112892072790730428387941433817032493864212516601655453696062374866855412274189332440237226838315050818997641668985440960800337406460930121106616039366829487482271441491669862727833201555197668953040242347373247472772731595171444692102714828030176372393335931071134354884609473582633355432902317347696327259555689269947532341927663433431711677105932977822449774166718230542858942676124968989345498005561776609395096587616138962675869754959262770986115523803161765367125903113531227711287604645632585331237992642989742222795003475288529477619906072304019630738006992526816572996717870943332807532046137585272819308568909652572559995679752787743581883456042742100124099687601172020548521992527858155906829248317201436796624330022846422175700396644229633672409795720564675153682262143196591429895656590059245582778683267027355295317907842701747477071138724346163320106111615437916291356083753009529624526875796105810186581680249856783898442341894354986410282242540051191080795568940744766903842169101429641962876767077082609404793881152934598137158607152688088858594014755008388448685648992214186028413527463373026268540532550804259820439835838538882209119845462140953222041891116336487054386315480965627412544746752575846786642290562639073202081317583859731687175583465192517524695817818130606142174216821551389469032538133258871440086505540037419082085341297887916705141062428878866940924825528637073384301500003626863215358437192715001373606871265235566596776984266735139891193917120372082704185356944827122120096601167467885135164378788268613730278927004388773568493304442612131332296951204491890706603770706144020909335332987541110721211997301818174751574004923759609156674437302875211365323037812149011402959112964286846581333257462354057305203803719989656611819170293895023419813090864836534080972997478413848825394119962060957456674712845852293234560991415315178151823926203006845139696671503992683370108383135198922268827851070273091879398714764897536833604793655322013329600425689605257802122716371706182981906928052549064301864633555797667779136917475327467594112905594986157769075572544614916670242184890254550030554543233927407203003283583487874072178884681207669777663839244844592447083195515155473702412757156502087589344209837938900095921067956284132429499497872029251981404964668328757880996088285902727754826878252987080229947972962549440462104896270795567740715007545873747725728654454512701427153971011847969240814718248)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2228525421439308221873092339837,3773396000990821726650061564068,10385792145795528748373012304931015,1267801728500530170732697528521,17083372730348448375021613381320270106566731984,33832327020622881016240913838123219,3464738240799389535263128595056580551206962592897659686622559521646806,3050435389646198234879079262423,1911606726310358865399400900869,93911516584762774679384607068761581650940408801544,93911516584762774679384607064924622828407417612553,3050435389646270299072333752586,422942081421417287846028825834978195091619288676350206021220051284,422941880554161756203262848813164069593330904361836275555787745621,422939871096953746841956910952536988776807709706648281235527706967,422942081421417287846028825834977708234541295708881859626849937752,275661653156333624854227289,304677201370999989695064410,6302295194520589518228112069715700204549473119219842689371,6302307178834506258922755833625650831056483806022357887324,6302295194520589518233429793054645135993603558546173471069,6302325137766625808281734194661180924244298646597397784926,769323143862376650174979222769270545991673703101245791,6302331124077332288436167844968077067134999641168794757472,422945897899272402948156256338627658191862338975549006209571236193,769323143862414766452778050834058603934720713112824162,769323143862376650174979163348148660293420507943283043,6302295194520812536576444682769575738442239274966622546276,6302295194520812536576444358171793917501248154217058019685,6302295194520589518232100240480885439808274715134714587494,6302325137766625781057815207342126858268017766050634803559,6302295194520589518219470464932424707033886392694653462888,6302295194520589518228112069646347757055640687354473490793,3464723424026245109095818710043481847242288538358670393408687980292458,28383270479881270343485611278110125124950828310970301217367767860555164012,167502525477800362327216208232658151789,9637101284108571518007459381746100256546981036678417885554,10029420142570239065747196220696579407553378251957420042611,9735180998723988404942393591483720044298580340498168424820,3464744822013365070434890123957310659582772211584714454092649074141557,28383014289621794558462410646678324677787688027212641862502917518117120374,51628672048512852475665700256541426353236317536906738415315320,51628721088370160184109167723646215918042717597616246300748153,3464744822013365070434890123957311324683448882402186691144112869353850,10029420142570239065747196220696579407554242984872417765758,51628721118314868926298567052493088799371089242342936928463231,422940675350703391940469133854867982333591289124620818890834192768,422939871096953746841956905507354422914261421749520963008091007364,422942081421417287846028825830325410249294090153718534915868731781,422942081519592792567625691427763775538276290359979528067747293574,3464723424026097968562305987143350180231329607045557907570806908660103,5513815960464363002983057649057632221090519536353246143928848693668232,9735180998723988404942393591483720044298580340501121771913,28383351341619113917565061983700338725210035299215988284600093442573740426,422939871096959733152663412885707385207338645496408702966136449419,3464743177313061492885808942269369213808807109007899575117477668333965,3763492480381300654498920671640,15659694097567212688447393966238110,2228553227175538874366638565791,422939871096935787178015867571209738817616666735471675765363452320,3464723424026097968562305987143350180393777064060845071858965044930977,9612581355454717296273725829311695309609964030614151276963,9539021569493154631072525172008480468796264552749338372516,9931340427954822178812262010958959619802661768028340529573,10004900213916384844013462668262174460616433312284358125990,9710661070070134183208660039049315097361635400825106508199,686227028805176432247955403017164313142646191379434930087367420329,51628402233512669333253890084376268061973940089171987951954346,1221301295644089946778987142121847468336973554134985131,51628402233512669333253890084376268061973791740534283348650412,9637101284108571518007459381746100256547935929551188568493,422939871096935787178015867571209738857235584286178113437539903918,422939871096935787178015867571210387963682052368486236897862658480,422939871096935787178015867571209738857250093462643392767392917937,422939871096935787178015867571209738817615459433307854980046268851,422939871096935787178015867571209738886960654405492510563778341300,3464723424026097968562305987143350180394054400109740290634323719236022,3464723424026097968562306031755737589457171444856038103883122054441399,3464723424026097968562305987143350180393915710925622507776223798929848,422939871096935787178015873017057811212984053401386249556021488058,28383014289621794558462411012143002338151115214031614313512597637032749500,3464723424026097968562305987143355498198513079932082060294348301543870,81960142552403024642158286178403733191042261539089584897042879,422939871096935787178015873017057811292277504550755658058141968835,4799293446623910819237906701357065470295375396519916192992192188983748,671442195246449561757905187902254296846488739110953625919212399045,51628402233512669333253890084376268061973791704494490675816902,3464723424026097968562305987143350180394014789656736573014690419714503,1399382005713591487246541918012561255999944,3464723424026097968562305987143350180393915733896984184091027335883212,9710661070070134183208660039049315097361689444014460676558,1154341480712457417853775097777874092927440,222465965397904807567206865,3464723424026097968562305987143350180393588886292622946220440287324626,3464725075958677192014583631999089313732358204329081242998935274269139,696982703574217583366856853408537700706773,85080896432399606900838214405924563415,5675491713306306612564584825647567670952527252337270863455864184678873,93911516584762774679384607068761581650940408801754,276877220668611490638080475,3464723424026097968562305987143350180394054400109740290634323720317404,93911516584762774679384607068761581650940408801757,24339961177118580614623372737948126,769324972166845244375028480315328246035554090893355487,769324972166845244375028480315326180000217835423574496,769324972166845244375028480323792054938429802204015073,769324972166845244375028480315326770296028194129226210,769324972166845244375028480315327655739743732187703779,769324972166845244375028480315328836331364449599007204,6302310171990796241920233310743175036152357185744154667493,34683752310534458976743,34093276356190658505192,30256281531265033841129,34093528557769791252970,32322316867520503622123,51628402233514496299634232181575141098759240291712201380538860,276876482852898336198142445,280504588657459513487665646,10142403264407387126731452153735663,84415876746694950045612314105944189424,28383014289621794558462410646678368243236710399523784320686688978690943473,41525058277018644040671657165797859162127422989099249863193826303249525234,6302295194520589518223459284883285780633947996238519118330,3070244840157428127490381031932,51628647528591871772648884181083435518888421464299166615906814,422940876217946956077613082766550128878046718039688444497836550655]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2026253413551486892626428628234202647854015024513628240485362449730045973421349884542504493674386855325950486667237427654531525595010000280690010323521230752352285802044134627247387665320634146326655628350522672463610327415498273722259488747329438606659256491674071906388536239225116437358963348459172986874939431278183613867289628461051042388626301537864085455330505364640292718226989466631857860480962092701150070282780551030940480649147436395732491095842509311651312531567098697074183173406616890904036966710025014243724490688470331000676697748802162051607784604526290082812687818085604702533371155175916095218258347165867140079025157515965841997143619382712639961309531962664434844768046555091651278254644092855192061135818202840979699661844022510186610344231120182516062056888691890081658589625720305462466686362366056211980303462080612619771180097919088122720668881995551403992239984741962975912937331648084271395923542303926702195751959592852132142034999397917931171063084455724188819471173823769503434529956860539899416386608304312547266972861806860699818256877163057033656585783099403961386309732965264534071552480792984587560264333354296967756742009345223982403239990085196248479796445383628612070413216977558167168066252092200387406281356630645694969226075420458309346671266773312832467486138547441542578036458307223141001675257006399704158432897540192375455660070983859363401452208233872016413217331928933610300644723734193146978588952280402736866765119300459195745437082084187513519506068296420665131860055889717850215729105501159257131151651322986362477471587664139887582382127062353818313994198322077898946668988274025125751116279257074671795722608487853342155718879603571283512139940880917604634786842628378103524024448483677072538451424759982661251528368692732675244299271402608101793147182309440290497386833999262612036772459424810249185828414884811956124422895258961941330917619772492495971104378457526110287431055726132957894106769892994864358900202251952748105060907247921309900893035306431305178100586734925732485012929236859560282963643651520854053141341769762234194748956302123956566745953014472499672428104905671589469404422125600141949775502215603120634475666609213417188787140359815886481142478244103685616210641418550108162349921649477469823990761612221966830128157980361413508792238003804059105387177272870572241681522886824338171644816599899660142861595666928140159371339759824254063635300091638270785467374022552913416477987708673755638109472853328955964897187352792787293293839498156449255023607660977879376663526321612765633893611495917366086653066619050270032788052818016175589052263078054718198780844227869099697866172651781347490999877063390585013668695382063286357076572171034438897810767477424135845632349386318084818168114604632649537780218258338175175441871296000868280370775547044602531889005192136514674651643721229301389945909739150333871696861853860990986555882700935218435666551151520893828980710725286523967278235123336351372524619552366191613134060302579308561006135306414464839558930836641249444871023779248789796324626526575933396395181887495206363529412626847253345839578246946816228737017934901377680351471017557829477692943740962874584088430935537127175889687314685457466943628071490858736994624826387269449979862026875310502089426250296007011818240193005014206522573007634786322347133532186916621038186413774022584878935402068260683788)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4248752881947676631532667873798,680645824214160630532299243144686900750862,10141789177232341332106342524824083,83083646369913287367029703097401125398,14929656102436279525083733486217753,85080734083981415483323042964798679579,3464723424026097968562305987143355498198087195918013733985931870120478,422939871096935787178015867571210387963690510864258451622283881080,51628402233512669333253890084376268061966560508760002493655675,340173277405336731981182215502216017643765757218817393996118111949889167862415,626988864741613014730376512444434918666484331809624541307148937894,769323143862376650173762090014076954098106941396658970,3783299521305122719464814521124,3464723424026147014413234006790487875254581284515534838646251982334761,20284737160649179937807856760138539,769324972166845244375028480344343793871878498174020399,769326433668504356007885615660669911937387907832785785,232513653060581741022924068017588835760430755872020438637222350333261910289275,27452034149688306281341,6302310171990930122627967857413637168034430852009060641662,769323143862376650173518701106085951064889199642291157,23041659202071155018391145358699478,154185807014155244831987687557677379573877634500707064700596366566469478514646640002935768,340167645148905945851298230874032872321318731070652079084713695527179186252761,51628623020639859576150630381496669380340325606993247958903770,34805427035030336991898036299475932,343791780194002863088168808783737559376562536228631960920123610333048323615711,12550178799409343427557272296724043926648184253614132766630037992177033148777924644772039164865512,85080896432399606901702925328810683370,422939871096941774220365452118629391006254952919924045344564489197,84571416874323883839913976574652905329354513471377301019732976,2773112635984218767575747275762,310727586555814252458945523,32174923050122514115575,217630704895485827718130680,17526121473371511968435389931465722,143573987278221692486536657732689767419,143573987278232572819075323381236411389,18256288239656334746965631195458559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3069528358126573236839576359647616188011254815432187152394122013139135770607668263064881010421471504090276505775093513116809608248290419735191238872086741747834878333228051576800641158841176607231575375896668050196916572300902234830806900291876284443633859139438016822988174441737171967073970468806845702481317097713046696207718995636753469638060350817135041972326009781840033662625687036540144081298192657390677836995723923180123954127422383419205171171539516005700142172223328900388133598742989991490897041625559421178875981063658290208988027724278732116297658720981154506404406663325279567073605004252304002220238452076916511375936173419075319685233586677712453240987714351781256196550554465001813777035382336763014397505519349242653959718616711271666679069473001098358631714031102366106827977075064452911775895681915647755728153041110248291853368375783713186013325880303182348907058974034846204951483297498038740722123784278147715188457851992676112212834010591054996573014318294131569231696018623641604738854334702234667305969152764008928601289510289257536273982559614116345575355385547936655427888370405862350150934482534585326789655259256034803231587889828375089840316604793412369097538417798246061231994543660135087261115297752005328986191269192958053057807007175451701258856246322420317241941074242170514294439643346930712218064689219025411445541802571160021834399993223319823964294916810719814380641876283307898646516220965905291048037048186117931387980503657492830570259847097763018329925895341654818727408887458323893003269150425460580511964988947885789537105884611073341598139003103804825937381664413000349958259215383591515043256026807299427068884473726010104850734767387815565346044151869609733776362374599477219794433750353183704420361677392817902113265053647292583970849130992813861981257737804274900527090768371592607798474835234686904014697205097858828606580015931726797909215421996674630275075423775583410692233141565603548229965008065724860480625114766524851249983791163962264455191928374369503253204292398369287414099661561396087422715914011426324626838022705367636522629643113438331135155934065984512018676597979939463900067671780982919464064801655481271070265472294041372619075715139341752088843895318540301707252274576437138474140763637113249051045378320152723253079546774558831816859075625038571111164794004701213466762315552997573751221517311769738578103700102400185226446113345878545159131870189734927535710445206806336477577376168295585547878577474794501078437094089135626410753159739528003457704823937896451388532411520006232303105064310606877951444241547656598239403316629792223547934876525905291951094068655657429360692102893331129363071417763614848388930961818182818816291708686215097664378862910055479263710911050291020069540398568856691379837901864116109098553468171730013286285010972984886579204677481483486570302270169865805680157414503755038289833926972708095147449112084201816284496425707349302616054035476740681135021009190211145848543688427387004814)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10385831804611468424867379661810692,422942081593164555536221489427001727591883167273792500122684926983,769324972166861586568622657992543209727781114870410248,85080734143406167983456963770077588489,51628524928948602501540227477428029715749381065979144309484554,6302295201828588332173340586431842512511022643626156665868,3464723424026097968562305987143350180718592769272752132394370221386768,28383014289621794558462410646678368241242219299396317275327869282958781458,30586745259802043801457001245649940,631625222361430574600788342190643834661909,2786699488504518508389844709394153982002363180045935041601317273730648250742615077,249917580774117165003100735619352636455,23042055352555132662802367977925672,3464730012472839587131226907093640504144536802517503445071864776010796,25317308757284441141737955766833350021479893596247341823331096923453728251632549506093,5298254863455285011460756686142619969714157167627878098152286961183793,83767947852194388702142993532368690569170677550522839839190094,2297896008576269410524477959249,12667977631526557412080480829491201096215571541,25151990540258574163035410297302106,224883521871146326923390044,3763492480381408793662777601118,1238086333625290016694536678496,26566248156187234839650,3464723424026147014414695553029312498304020714709369926480281627667559,3070196483124643542324197960808,28383270479881270318950724155220829051833631578804234328336798588522081386,5621571819972005332975250661516610053264646793118523868954183338994798,380881433777830706934781389919332904860813078110715315678095106893730232446064,422939871096935787178015867571209738886960654405492519364971900017,3464723424026097968562305987143350180718503633958275429035925844405371,10304702158946406833266715662986372,6302322144612521537888450983846195875758767829022093782225,422940675399764211201946103771514957235542043968506419665327271135,6302322144612521537895762630268871528729048209620947610848,422939871096935787178015867571210387963645779723380884217468333464,28383014327474626580614554151657227019828594367988796997474809946587180491,93911516584762774679374703544610339786208224161262,769333741801199005649826044868795299202593323606519279,769333741801177224252676857967181683483553567054933488,299847992139194518105271793,37192905966481296633330,769323144576120287220851441348615973942274510422715891,28383378306503500728348365409058827967404985012953980721569303005324783092,2476175090269055149502213369333,10385851615278137120480061341609463,499305107032317927720136187,51628402233514861898061911911420124865304415405308617155816957,372367600248352166950612478,3464723424026097968562305987143355498198057481730145816014268056710655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7659255968802019226814208485423342195226745982408462910271286600684522223764146555030237866417126621448618527765479756258826792841703346059688953351487713160028140075686596815495307990640643008138922025552988437904048230965671537256828950153501253488605074171143417092206704687740441973689564464493593979639376865070348862636576265704020482198612930330354722871494511915673037556523190451620570810189305693335713930747424210261647761530018072052643054711939040391289221418646327210269078255115262122807583149515133204759990389709797089761519312477443468622479767744321246966457709562298607639409363823595947165106488203752784965473700517883205445190347464449474676036031117340021434110202674397510063633390963431948038101995799599431602284477346746360128616985159466626803440960180546258211718025368202195758994683253592293706859072189484125511623566249740725950073991132643894042649206012693168401947864586655878565076774745553018612852804101108664223308073729763507683050299411718031852791994911974703901223712028817071808340089099980378791188330630466057350784555998668054779541938751679987596281140899641235469621891328767568747283644250339826715423233384472004751030089721803748836232760479764878592900389530897608316843690156472748703156897678403694289320548447499060076550993935752929034230453528076275449665401545501455754118992713871945163307576926004623644019058935970577132194434852289011694203446084756599449228744739877445188456093550229242523739807883072060235358841743905382150215700421795578775032214018239385730620333969039274587585536844372429648317297687223574075715558106834476112918630906135332954902834911769652889890614886739413732366603574708178815434537823062107466056250199451858660403561128462618063984980371942504389540575943260216791763969736313963220011040455779394419738088539135372802796595318502080080240909740881226434656841803431068424078503960776191072030122559323814876055778088166632490589336292690648527489325159336358986531444766658148764411682019464259783238595467353411436127129449596096592151040252068992634179215522858724008730496669861322010506479189499407808375250172432094172089281270919626929350519104385490687076595935067530124706491687243576839571756661262653776050239467239923126979775499772805957787996084700472315661799720839637357083677970553882850009729695899288725487582110867967327113336132701590078685785219484724411088816203625581849649019325248353560556575123273095920885970992987921255666851116624248430917182485856781917186337662365846456015832176801627679761992290840798127328309071227324104191614456225085797081312535061893744681220667403760854512026553546286841969370270044381241457016308411174307929102951480239524287546834453426590251598158903746211073203367292861233865292172906716771851805734809182919088184905506022569867136209096112417545319261246078168098170350426001803992543188656128461645056196684183618725745608063888883719239239471452705609198176586201027474533892627113827339265914396601190512157820777918011959324682856594741218965619950346610198)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302295195982581782849728913617094717984561641880792247812,2069081633649608550108137338416568274398725,28383081748735264771580987031149966217339563889717323860609275481468612112,51628524940925244203865185179734180151166074101082621080153618,3464741531004250422036495107511567856533437353204081541199155242085909,51628402233512669333253890084376268061966708082708193050275398,51628892727870736940642959513908857355273111288684317286739531,51628475889083621418873473412443691324974480017646789638729316,1911606726310358863198767033957,585851250808582863676502282880501156041915940924691613275172449902,3723874771756359779454902054512,769323144977473801127559661547693613247632188315971188,93911516584762774679354881999233157622895969218165,6302295194520857165290760731374535423872615603739412835958,93911516584765433297843427652483737720291726110328,6302310171990796203801297299490723865365983652615762390650,422939871660989931939096548042321514493838672418145592523896827515,927972071025228407483834781456358601159826107083304572,51628402233514130924224889486311103237023587805712965446643325,3828735366606953698199758095640219272166488521381322674072789839392382,769323144977473801127559661547694351117395136698035839,11463808176850924643475935234965532308063334016,28383095222123968181163273116677035969753008254833056157710779402971164290,51628402293382719111065963257407957073513620722055688050355843,769323144576060387554008444985542836634823182729784964,93911516671885030876026320940219466148956591533701,51628647528584198755281109474263192085402873952513079706824326,374785746981441208491028103,461828407236815551720828552,6302295197444083431070998261620095223393039543378609090185,2228552016921553686429570739850,3464723424026097968562305987143355498198513098070839511148421274742411,6302295194520589518219469004440462409907919295267199561356,769323143862376650173275024956111134021967204792577677,10385831804610435425213651778186894,34156845569445014745286324091760271,3464767859077167561333169587018488109527519184519995226573438679658128,5068976840456377446371051900121808979751882689098585847679367282208401,85080734143377150074437397927974022802,51628402233512669333253890084376268061973939314484674001809043,686227028805176432247955403017164313142657079238028994027616906900,62275151510230393766769250547224491300465455692210239456358039,76737593908561306246646909378376104183137368645242490323644056,769323143862425654823905522994196439903998626720558745,93912141207104074210850618248681262193398064524955,34093708813911246155421,6302295194520589458335091691375277741960127294267142614687,28383081748735264599881619327886574763877629223979418739276238028835303074,769323143862376650173275024956109952529626561907240611,93911516584762774679354861444837640689651142864548,93911516584762774679354861444837640689651679932069,769323143862376650173275024956109952529635358537330342,769323143862376650173275024956109952385506967730892455,769323143862376650173275024956109952457564563379695272,93911516584762774679354861444837640760030087786153,93911516584762774679354861444837640689652753673898,939944692438243164189759367605970391656860707325914795,470665931796098440725654440101486620613873292469543349361050332844,769323143862376650173275024956109952349434191857364653,769323143862376650173275024956109952349464974961651374,769323143862376650173275024956109952349434191857626799,470665931796098440725654440101486620613834605514771792356459359920,769323143862376650173275024956109952529622158491365041,769323143862376650173275024956109953106082910794788530,769323143862376650173275024956109952529622158491233971,769323143862376650173275024956109953106082909184044724,769323143862376650173275024956109952529622156880621240,769323143862376650173275024956109952961967720571317946,422939871096935787178015867571209738817599739265239876933760724667,76737593908561306246646909378376104183137368645207305951555260,927972071025228407483834781456358601159830511840702141,76737593908561306246646909378376104183136778349432132691734206,51628402233512669333253890084376218544364989039464023115574975,7700026920454088001042508739428109448453002918818286055104,422939871096935787178015873017057811213015486358212003048270507713,422939871096935787178015873017057811242759896781180388504780582594,76737593908561306246646909378376104183137368735321079403753155,510158041171807385737373700482863032733420266733113957389496528580,3464723424026097968562306031755737590106337297937862716748961120300742,51628402233512669333253890749152564845338804433034434531208903,422939871096935787178015873017057811292281133099966630750529760968,6302295194520589518219469004440462409908910120177550143177,422939871562847357041953283437033421997156678652415762809812070090,51628402233512669333253890084376188768521609245355861487693515,51628402233512669333253890749152564848969713962546433338289868,76536726653028932462204164116752309407529825660354558265044685,6302295194520589518219469004440462409908027405854492503758,422939871096935787178015867571209738649227805402209910981737230031,76737593908561306246646909378376104183137368645191914667814608,769323143862376650173275024956109952385506969341701841,28383014289621794558462410646678341018651810532942876878610845293529935570,6302295194520589518219469004440462409908027399250442497747,51628402233512669333253890084376268061972168373001605725728469,510158041171807385737373700482863032733450490764066057457506004694,422939871096935787178015867571210387963630063687761940431429218007,3464723424026097968562305987143356163461627278856199901319769134771928,10127499857185655952682130430434199195305662215080112991961,705973083493030904753815033207187742826393639889751063430913699546,3828735366606487786629894158224358765394876136915759899854272008335067,3464723424026097968562306031755737590106337297936829662990455661670108,422939871096935787178015867571209738718548820086754460366124232413,510158041171807385737373700482863032812710085349640375409591299806,285340587137866396477828831,2297839181092961383601331023585,4071374886610843544781897963187783745829696531216270042498313145069282,28383014289622196342085185970416089872487032648661899740481668335988518627,3464741531808504177673385135766018954050126678351327229626153725996772,422942684243959025650608137203853476528951291616003141715436941029,422939871096953748669012396251508138460350775768956627784002055916,3464744822013365070433063157680439659531374653502516995355664367136507,705973083493030904753815033207187742875945096254668532206575333117,2831117511658682129351064676592789155098013189383249812336824210346164250164866920,422939871096935787178015873017057811292277502189644474218162597869,422943688457637051558704120108030972484741922564962245597581717491,6302295194520589518219469004440462409908027399255274467319,11348686070316989434544871383379464464407692783711458871869164787365272241658892626373673059168255]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 880653819044869151243910136648308571703806345638868477830471301080615128500782871341854611950850474418290912137753422300647386723231287933796078690010948532505169164334263728737559575981961532753852856239966276657142474679058729839370163355058555908018864337890221063173163478826490361436920873428706098946335736669682918197582034149741984599943439198919592563663181475077037752136337395558069021246993854879417820754064814842768411434847171955128583553159598147442816515066078298122935558424383889621150786196303847601684165449137889182491171755905052894536694100236920814260302658360124630420720893299087875990230176033694913556513031420537966594527231094002398466763775666269895998700924673658353358780832575617208937558839277170823961142552268468309963824575028812096835968647609804589530814723733714729713512076087829771689666880588457052886816211982308460814091929462479178924290807826742705854870705114047071356601381770162578835590953637680858612849603694736485582976332661733593535540331535665342474479536848384774152338568988734545647621399419454119463763877149847306854448134016920577198247528092167996192324122052243766186748203392069465484746084597213450490766031317475910559454926814493276224753289329865669461849632107581318117181069725003907500118192648260501448120605086535752188875817699287049605863123065508509219701461414201834326685923040569941276586801366126049778078773667167702529430115815267410066673529977691832117454427685969195394019428029749876435394048007318337554791707865938230830231010758385752676494876722078965402082099581082721880663919083473297656407864830102428730126183054759931994770824736219715513154052805469623266591585398601944187399801175645529197237289390880230171382525963090520225800719274418666815702722828494109798014806710321931410017373439298202651771048494557587330419799716447836609521956018745539081216684039866757158863814230422989413612909230649305113121033645655395827069583434285012390797981977643180847088510337772546217135861024530399612794985573386534805053711042577625777458790821880790925877598148958957948959815303937040732030119173283948960266499381124604275989493520604220078060268315568643198312509869929882729652531615982676846193880313739056113420695693759914206973547095329768830609475229144887973136071270519929623142233352973013664925194446929708545062604779224347559617235889381977070287333697988601746175636264922321710395540976598252097442710382070240212072032075419562098787965374435032517971829968441114016154035319787903902699944363464634964368689100521745925337736825081997962926821569863641915318961315589707796460736542575215753651866787711366540187285621992435390891352231625197751998998388361147304436435850218586251635526088860963044490795209788294912895753946704263563644824836332721908925945610508578170146261033559600719793575940407604579316228127132386936827983328533326331979980398009095428622987984203285652498058746053233951524504120434480817062661647143728193844799857040675858755181771990447288066701024396051925373296506219251668628202226421164979326540150095735380267617870357579488854426907117018980352026012766899032923241581955283143997298871959771857237336874041140180561109202167853307002464103994012492631859791130285298952804816533353024431045006320705423802814116925256561950827675184728495527153820441839197616712755741209658721146769124969663686188773866522320562)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28383014289621794558462411012143002338151115174445338350249579706566979595,3464723424026097968562306031755737590106337267713831782667691278381085,127825732578392177206809660324540007234105580119714791702311136632980190907617998885433381,422941679785081728917075216198501576017105934495354582843680010279,422942081593164555535998373077348090265599638271475905353054072875,5675575640467266841751059739579750669908718438605748728504198512816178,2228552018249719259737463861300,422939871096953748668923182378354717601711633882390511659630604341,422941679686906222733084531011729785818994435504200541952063975479,3464723427842845560861034532207148216113592659891603257093331289551032,51628402233512669333253890084376268061970397503580527655825859,3855695313273638426424561173311378396068533088379224186324953894269408,6302295194520589518228111339410270129545242232178749649383,6302295194520767935086046079871960844363230933314033332713,6302364048786218079017107920595781273944796262404927173099,28383378308148603256919362492018841521246196256736808138630916851142898165,6302364049883771614599018822361523925136513947968908210683,3464761277059404170117373997242816558829825370352324845004893247681022,6302295194520589518231434409181852552689667281804979909119]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 39216402038551774107764135725683534501270209275685485888502088142423058844997449810023611638674372036130990275424138582705181656605799960441869083506656397186539238043687134645196398667047666296997664503288807886835600106614262071804199863993431873510994450626521610589839168227339199440510358031584877058004842312827260903646764009419505790511324839730798595562528355702384271303128049251478517909073670104993467053353790422409230522655135682580306711575253602771533920505831966123519870457863257424779606604705128336532809899336258173188771926779119978944732220055499034027248036494847838400607276070930099115039639906157181116979877962221415720579373803204797634161479064340745915155462642351981806535204661568150352011269628289646057758347945341401505326518704527267067374764107648491304836403903300566000379439416993624502021940694531297070478512182382401008441189896329669609043764872051597853836709427355057431083665536460529066119423770002765328038746932574437850716999698013627673986827750733140116363067324795756575955948324247410740560095369738552865432256153140211885369330239945484740013190041996102918989928971883494812533324732274414105257684333091855795303034572335776557889192905916227277080682149072211874239171336440772709399885553969699614989187508494455111744174284331331140664134488520271747183025011910584806310494017421626439021028690852392788915223133983354135532502133365426486262429769652755310573811069934686079038657172014258000340546085065090919757502911495872984733312636675195540998778557881153215059254060523668570058165065158506051420929035849571745331433302854378791265236114766112289400311391356168775670591744693486657613412305464848630881779151860051438571246988943260519063710722430334991540761941110842145689835744011713491399205809642028807952293233768423162640246337183551390532861282467296926912587057019517661323096503173437683059575933060615909732876130348197307587199254590256993639381038359410373644376483127333788682619264504726915242123093579143122832118822867005279446730614777635985907502433051572206255861217140969275214280566530462950782037826595991967922568351945177505183652913498042970878027327788373975350773350342910424370587047301594566822867853081766657060944565724410851476892901052625585688318882690677879692863397646032000407546387808404434172930409820085917634797521765133435767102946293935954297501231557759250273265630774675794395455500826677220299281083568360588012080210226073835264569341294092896497758849037255915623351297916646373021466975387539654406369713276894299306339659770705647202282891112893741042160349226357509155804381108195071014550417332592936801715758929533219984835814565212959254645024287337951124929047990001767940102130414604266217533006998884973561827659706091053453039818582076360668105171123797946587892842219076866681080268471397733079224718390306496989789609219085182122860769988)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [769323143862376650174329997460008577027271455048381364,692809047034461256416575279747393715162586813774815756446948176821,6302295194520946362827036983072656562685596242375743550430,1350356085082619274485722320526608906499041,51628966287656698503308148085520640196154736919117926308426722,28383068262177501897802956797201694846466531820833104586819372682031576044,1904755467909186318719400649106914430749458076988144798876615611795711921591596013,512283352131403736725399121060994060097501817996206279699441957286201385050230162609847261316836190372766476053427199]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 46576160479383231940573792858487879567269120795938178833541916417491597780365110283377286878073001760029427137201514102530503195761281947646799150515504732885500313346734053771507550011241105178039941657134385067467829022556423978174786642351774059520341169940198164730698742058059007069216184554277149986502799600880920749326375371281073928408224026845744175822976642048868584864038644332933917195132105158174554311457614331248557920147222665464456377829655119322764874985806617759237162981850765588896629618214696433936163454926934487560184531002810430533407542994990596594106769368608361204967266844447086597394667889900922908600347453583258498658598696596506735929212355081537352041295818344402104131640873881649563607367608688342357924704910884338539040734751429493134969786455563642280386923321910496098618430983572360965822276101304979074468535827832910029776215065190828879797723343608648553472248436189146075967361197830726403054578074900147227022047802590073075350119188438186323391477516132764830025165162741770018260396016106149773439777497928608579810408957696271073804543295873063893975628217274454824138586850836215447014057425304990189929590644465193385695195360635777862862381010668302738359506647350865197115718919835452677454221033372209428191608098839309493310411949409141449796344880962876581720965686341205975367971347758567081881193531808984071240386566988045499051346128871158926539662643666623343648977485344339769028364207590891583415169144491604141085684268756713548526595613191054929694074220532954767632001018408237336245610820063568041499277049970742189631441278444245991172226910457048376265420503066029356069823083463165428812690222566513547209924541307229336000024329323811619414055321025489435885690645812174171005513650657429943534359091553743416057684299525177358125099667104994572215483758132399317664320201052868616406799396324619922418576632407338975488099437823966416708095971694905752806472035177006976554253768212192853988903249535686072736308630033875270187916496162801348693570564767322600759427376820983942289941112565555677943541707015023750772264366135788703890095693724926403212627352462138485608603414109932521761892326034802743532011984740957530211123192279056644091627115476347678522477995284250807383552905138056927248249818238862301577550918892172846359620585329005705473639017397347276624706412079720384055111016434869340414221764650273437123097263365253523938658997532537473335602743739296052341596901115595766833768075040349787699665759434865661467533393959780736271498050370463799097141154745981407506570238704815965923987705575469783222583083378472110212007316074912364714064313090371212782248904773733023710707274493244115221766751112384241575117158986278942984194119181716531933270490736272072866395501220749397001341616470624733)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11463808176850924643475935234965532308332524946,113277840701321827085429050470746899555642835252632,11463808176850924643490446624481588160180696514,11463808176851249181865652789609831264683734471,11463808176850924643475935234965532308063139292,11463808176850924643475935234965532308063827423,11463808176850924643501326956858119822753052129,11463808176851492570780896609654918631699166691,1267164203012628743264707557005877713318849826091009271679425058054358808957723372130522674687]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 39052464671325002956737098568164258972752848270774637434658352676010159339154250274220632057954164583475965855859651153567598454510741341640528062468531296602799124639136622723910116170272370475356883724255780482956057157674438051106969141989361244138352174223195389882038563310636939382682184464697712592415621609002893647150521064801980539285200629704640148301139077554963448361722262103659484178296821180186907330209740765795745507533569278271033668079425516417304036900192499110773535697676497142926271845327950557897214310401960465841742511335277831974942951124293789662497554651832850750489469750870645916089974054707671684878370978719613501860070420533920644420824836482219999191315516055480916764132719301029867711923920527989901419366905417451106590206953391286506733026559699982712516017638893236470106959808614936257007243293357350597225278522869451064513531295212394725380034287416812952035485324976552391471355660713661463441120786347555516152924395713157806992971988835254659622653392421276396194185843866731323805486421700919154694656744941943345764431322884585064418919142794365682196833492444986783127130766447648122874380287286108434015405094319922318021205934727154151444800506003482816843353182469111497604200336276268166325148980007744778373611345138000502047793972495718267555758766113463274090235926177809751218993821441798505409818942521931016915766969888727319319931281232137128230146891186756568738986917248109157300826786778435307683774871067332037082800046761720470146730935841169706764730657998630089808542557804282005614037553710357310110289580762971242209804536392350307149069397579840276616239561275140671186732018311555873803755551641784727957556593692144002896172670040244913228140165087661829617514410918377177410976361725027825604114510178393852285457495743952299192826897890084807232449075770932806460333552470802226857197829922844204297935806620262835138123653178397226337371517346534046068404439558207829656602300637000288450697609871832874537312300637969711546234224026191240439810019292887885131309356349578035842861261036219176615134264924168886648731947784177807579843493173159813360702958828086878373820902812250325348330238674667863069968345643483918868860768000427570464080986104622899566744488870469405321598242310731520061698339460344114002627161577088365233039320594016619511397987097948775100092414056591066876544120793426087378504937847173723303683526451325923416977745778853381548858062795547328030714644846095972151921196681191242027103738888521686821905869678290785272510958380234081590525028979654358803468945607861344036974132700509749786184403584351763977978914875191874885616575965664075088879140975992491322660282669341721715380603771048767603445483713830929333063985039705507284446288335348522025604736803607995852808545972986873434052620438914813667214594894017972496985012685899043295068292573)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1399390646588247637143058500362003455587852]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 13 s19 13824 (Replay.Compact.unpack 13 13824 1418538591309294336868248665894000264653448862221707787790365231912)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194005115555278880705088469556413535213483760449137730912256 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13836
  rw [show get s20 13836 = 231584178528552284194005115555278880705088469556413535213483760449137730912256 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194005115555278880705088469556413535213483760449137730912256 : Nat).testBit i → i=53 ∨ i=113 ∨ i=125 ∨ i=127 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194005115555278880705088469556413535213483760449137730912256 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194005115555278880705088469556413535213483760449137730912256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194005115555278880705088469556413535213483760449137730912256 : Nat).testBit i.val → i.val=53 ∨ i.val=113 ∨ i.val=125 ∨ i.val=127 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
