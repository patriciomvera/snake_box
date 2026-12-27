import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348851203))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 84122371432581) (leaf 110511187435657)))) (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 114908697059469) (leaf 97316511015049))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 7822230218758660702340) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118208171548823) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 32437673615379)))) (.fork (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 8043618172539877081226) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736230924) (leaf 121506572230797)))) (.fork (.fork (leaf 121506840682637) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528777241) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 106113677910173))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 125905692565667) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 88859811084653856798556166) (leaf 6715398561535624495238))) (.fork (.fork (leaf 8486322021408760414342) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 97318390292621)) (.fork (leaf 130304007577771) (leaf 130303739125925)))) (.fork (.fork (leaf 130303739125901) (.fork (leaf 130304007577765) (leaf 130304812884133))) (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (leaf 61026049810471) (.fork (leaf 91277957943850287122169870) (leaf 97318524510351)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 62125695688721) (.fork (leaf 62125695672337) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751783057)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225610002467) (.fork (leaf 63225878437923) (leaf 133603213598883))) (.fork (leaf 133603213598867) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 9150418326558640242840) (leaf 1531963))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 1548349)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 68723570860077) (leaf 68723570810925)) (.fork (leaf 106115557187757) (leaf 106115557187741))))) (.fork (.fork (.fork (leaf 139101174472891) (.fork (leaf 103916399599773) (leaf 139100906021037))) (.fork (.fork (leaf 139100906021021) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 106115691405487) (leaf 106115691405471)))) (.fork (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117023))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 141300197744825) (leaf 141300197744817))))) (.fork (.fork (.fork (leaf 141300197744801) (.fork (leaf 141300197728433) (leaf 141300197695665))) (.fork (.fork (leaf 141300197630113) (leaf 7121298999747529801888)) (.fork (leaf 55530505183301) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681115943859833552900) (leaf 125908377215173))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (leaf 198) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 51132727140427) (.fork (leaf 59929625469003) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 8855446076609906966728) (leaf 63227757764691))) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232775721031)))) (.fork (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 135804653068487))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 9371954918370892693662) (.fork (leaf 53332690051161) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307497681061) (leaf 130307766132901))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66528037642343))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (leaf 136904835916005) (.fork (leaf 136904835899593) (leaf 9150666052579048063144)))) (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 59930564976683))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 140203773485231) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (leaf 9372026984762097385646) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 111225898279995991999184944))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 141303419347153) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 69826975260727) (.fork (leaf 65428660084791) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 2039929) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224653533) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023743073) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 141304359002305))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 9482770506747171700960) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3195149) (leaf 3326221)))) (.fork (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3211543))))) (.fork (.fork (.fork (leaf 3326231) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (leaf 3490077)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3260711) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3244331))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326251) (.fork (leaf 3457325) (leaf 3440943))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))))) (.fork (.fork (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3195205))) (.fork (.fork (leaf 3342661) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3424585))) (.fork (.fork (leaf 3457353) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667)))) (.fork (.fork (leaf 3342673) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3277151))))) (.fork (.fork (.fork (leaf 3293535) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3285391) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (leaf 10201653272))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 15033171975)))) (.fork (.fork (leaf 15301927012) (.fork (leaf 16644104312) (leaf 17046757502))) (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16644137080)) (.fork (leaf 17046790270) (leaf 86871082516496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 136349106503696))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139647641436176) (.fork (leaf 92369177608216) (leaf 100065759117336))) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 92369580261406) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 13892829214)) (.fork (leaf 123155906297886) (leaf 136350046027806))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 125355869110316) (leaf 138550008840236))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677589550) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (leaf 139649654702126)))) (.fork (.fork (leaf 102266795671606) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 136351656640566) (leaf 139650191573046)) (.fork (leaf 123157785346106) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 15033172047))) (.fork (.fork (leaf 123159530176596) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)),⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 3 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 2 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩⟩,⟨⟨(m.bitC 35 3 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81369497767947,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,50583172648983,59379265671192,59379802542105,332092513292314,85771840229404,94567933251613,94568470122526,367281180872735,376077273894944,499222576205857,376077810765858,499224186818595,27651248164,57720213542,62015180839,53959954472,62015639593,57718050858,230921334984748,459649822396461,477242008440878,512426380529711,442056560644144,477244156055601,512428528144434,459649820430387,512426378563636,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,204530908565566,239718501879871,486040249208896,521224621297729,486039175204930,521223547293763,450852653797444,521227842523205,486039173369926,521223545458759,21745864777,25503961163,29798928461,21206896719,32174977212080062009424,208931102888017,195736424386642,208930563919955,477245766996052,543217001664597,477245765029974,543218612277335,490439904563288,208932176760921,204533591281754,208931637792859,490441517404252,486042931925085,490440978436190,244119770468447,230925091967072,244119231500385,525629111111778,512434432610403,525628574109796,508035312357477,525628572143718,239722258862183,525630184984680,552018464051305,521231599505514,525629646016619,552017925083244,31947657325,33021399150,31410196591,31409672304,31408623729,33021464690,31946543220,31945494645,33020809334,33020285047,33019236472,22281818234,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,556418657849495,556418657325208,538822176313497,279308438048922,266113761120411,266113760596124,266113759547549,279307900653726,279307900129439,279307899080864,261707123101857,547623101763746,547623101239459,279309511921828,274910928015525,274910927491238,274910926442663,279308974526632,279308974002345,279308972953770,270508584964267,270504289996972,556420268658861,556420268134574,556420267085999,560818314645680,560818313597105,552017925607602,552013630640307,2317670402008590994683928187062,3723878398533908715133967536312,275659881476161254932615353,275657520292919820109484218,374793864665728548109258942,2476109802223759500190707257535,3367337155829698736959615799488,251482546378130106297258178,311907879299243541086212292,23909610725211147210949,4026765511,6174249160,10469216457,36780085451,38390698189,40538181839,44833149137,3490025683,4026896597,7248122071,11543089369,37853958363,38390829277,41612054751,45907022049,120960507810018,129756600832227,116561923903716,116561923379429,129757137703142,120959970414823,129756063437032,411265404080361,411265403556074,391706724463775439332184299,33650536567599693697261,394124871286943072905269486,33945864629959086248175,191337842970864,200133935993073,186939257491698,472847183614195,481643276636404,468448598135029,481642737668342,508035851194615,516831944216824,503637265715449,2525699939344351588937154597115,2337514919485463383937099796734,101210296576,110874169601,305892768649057683332468995,2079965361398734984301899256069,111947714822,111947911431,102821105928,110876397833,20203726429766389912307142815322383,114094936336,4209126706414113260082641113361,29856974723800339790458176694391058,473913975381508598435877139,494455678061052546466844949,2525699944067294602927847411991,24339961177120204072243441976840473,3723878398829110705291095970074,22068380863841420033864592079065371,113021456668,1911609144309572047243131523357,2337464144601039569515252420894,301056917940763964056211747,24989077512599129068293972283920676,696978715322273208257674721511243397075239,36750364204313750999338,461828554846805749273661740,85080409585223917500413821525277937965,278084965896596592349352239,126291426936989628764777006963582243122,3050355591687630447788254073141,2198811229291259196762999066935,102823137593,84567363899,116242747709,102286266686,113023684927,102284235072,110874038593,101210362178,113021522243,478750269027835068952154436,484784271504135513069195590,3723878398533872666537954611527,3819501137640591689,3070237586602510439716137668938,233350577689427091375001931,101211738445,2198811231504886504404969623887,113022505296,2466236504464184582819367489878,470277161668759962972721496,67797605706495997883648211980384342364,3070244840157428127491185906013,680645826161727554313344698854611398824288,85080896402656397139494066357909393764,105505788261,102823268712,461828407236833154376339817,111948763498,37192869928888724754796,301056475002715806500065646,3050424501049752422387882791281,111950074226,4129922732009881355041239863667,102284038516,3773381483992414502928971338101,3783299521305122734857978089847,2416724951802412891149093212536,25151445801896717317554086385226107,3080149578991026791500423827839,284125610047548079492993409,3723878399419406515654096589186,10385831768338971542009828030419332,1881880445346907620353327534469,34536232493505190302087,297430878405763610013012360,3050428136091370625695795515785,3773381483992360453135567819146,10304078169458791172989369094705547,3763492480381408740881655828876,302266581756288516842918285,36602664210315653419408,101212262801,3070237586602492414317411733908,3723878398533908730519077163414,28558900509164714133691707377095064,25151356598886822673028006196384153,2357267558304590876233798455706,308312391481982579375968667,301058836456188620449812893,24989077542822864908519858592584094,70456386216624323759461067773664432546,372358007887384040822149540,115170382245,461828554846790351815905703,59818018515166774244110451217749119403,3783298311641415349487571767724,30992789678531565930457468298039726,1938453072505124126963317885601132298506672,30506011840789780536677421177147826,479948568225676996370370996,70452816175774495827795735522111001015,479958604479581744309408185,70457359891139638563532955323616924092,696982703006230821012279327862065770959295,30830520495764186410572067213316545,116242682308,85080734143412216007620653001469497798,3773381483992360453135567294919,23204007592447390939370031166296520,25475914766627096899847914417197513,1938453072505124126963317885607733932200395,30830530399284500837764636974944717,1911609144309572047243131654606,461828407164757958756635091,1257893376615039338133994246616,3783299521304960605267365433818,114097164763,115168154077,253228318989209752806616308309103350244,195868859424670205243167205,3723877189608053071699988222438,3723878398533908688737902825960,116242878953,30830530399284500837764638585557482,3733780710070000138483015848427,3109858930269051490465220039148,3070244839271966393151471260143,3763492480676610742045980365296,25232189124438297957444504305406450,22068380834827200363113491885986291,28558900509164714133691705498046967,3783299521305122776637540635130,3783299521305122741453168022011,115169989116,3773381488715303467134850044414,3773388737842498116878146015743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1270103750233050078921117849031383931519729078919697609202066057799327222535043953032429141974050463763709769389040377472104995699413657186333955027937281689019285927551580292358161342435873243001927210368167696945218449776637411513584203860764176100225858168661042816536921754072106877570139848391977616697823057042963014006464642660596110809940637101307043435957578753742840091439466403536646620651397361079607429231453788525071566973063060258372541971110634568823366460684622999790610682175606160608639108499025131189553932508315659367538635791199839867628644163823971313122947732169253144483569298496569287594379030859658806014524718866079137019913869803562556776906662113188580693885627529337222285330339605529663539418021234072896180676414198729056677225157721825656567830456861260286404197081504746205911864848540783729231570199392504134935211890860976111353587308677296988582034217897067495116413623217290941564511416526319098889512730699763841816937912664833800492123775520364341359070659511787269694594338349213838244885129621814019450361022599069984097254928369921455197780248110513869843703809677104780127672203221104243096972084763599259929354970885147028022264947248335834795195785879823666348194709363861443597382286671296793054763060580672599410156191411612995636640994616901376421363339284581153007533713459700800552397882147210335052570684275772372430487087456503696493468056682132837830014249530370316216752775120236419816096260570504175511356383327651538393086098265126969069898475547004514240709496778476823663687213456913206299008546161627981957061939370415466678126472543527714233338361826666475071069364830803408710706574032877563718454783624892163720720280500273527947286621528782398794144308423226013878794742554824924589983921422417164939923629951666754060318190064874598410972497668022976845713572851699701402525835346587585757414099504234285363242721093184645354195151636482196893292390874416078758307815109127708539787704403678805053058432405439610209726180331312621089505317008260665289331162712737403624123691619700838086185259892392216998152509267347377721838954969529207546228507973104719725718095056116506281088933033612097064610292000519964845470336559610102029841413431113322464386301491472169901617342751044472088905678190521346785904520291233107726495325169785738313591652588208003932716578955240853438418889837044717753401163753615249723712448070465307994095926323005228943738591706994979405377371011985809362534411525752896455072040995497041850584395146758998567313930705472596994859682328304688025029392906735147899597944174271772329020159649163967562590356759805108797890642266616671664188196010292845803849691415322733277325300873113964915563525455017833769843804209205623087112539016712747889581607291637777661120269167785004058767247604665390845244528843344078417952575917135076921596456404767715608818942839091497203475202318057143003301325728868060126069727652904413927564427963613039152971914027974409953278319035377497179905747183015374085278323776872588865570673455169331664577401310293166406874447338343022030662698543045666730387646333401597047349291496018452541633404492109949680755264422948509722469625159336223864155613644059863661260794095951774356699124289769322977653300114391416570328154123151531917225863695279160489634302455596971970322752066747568251647832636276563119198258599444157881507374219978384989406573713510811889029903976259480013887501378444551718574724149108832481294442011173712450524846976656463872930334763067927915441790799298098202499844597161942956773946216227938071006373786234313174250691524425920864119369235515451704978300700668957152958186902468618494997479358068954447472319185039631718993578946870369907677621651202180426760982145975610552697734011112788561380968701525594738508188331812322394729519513230881719180285795175742703553614089698010327878149223651295191284659293026208010241967364112401565142026736559428180903350723564286243690255519729577277941996315590620159871267999480064204790598562643126212916915036797685325452410688382169017991508070742783521005252332773109232231307412779813162416224583480186658318118107829602295394624368036558493671566664470646051593874359508925771592681167940994336160091427777828135237853511673030313391638179405286588185188535951254641160677040643420396716880897907334833697202406162434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [28558900509164714133691707108659715,3733773447659456241663342318084,1911609144309572047242594390536,85080734083956028483959120700346536458,3367345621852282965716307153419,2337507665930509660763399033357,22717170333585490824875045145940495,3723878398533818651929728487955,114094019092,302259202175810550217937430,109799772695,461828554846790343225610776,116241764890,356648170878889568489378333,305895129976429694563029536,34831632655246777520674,3050424501049698372594478256677,454574557099129818909020713,84413117695186279659306161701256827441,10385851611652834860714722671235640,23204334447303388507430738125689401,489630011036498777707057724,3723878399124258614864468775489,3783299521305122770042350178882,454574999821002989960434253,37192743583977506771536,37192743713720954688083,3783299521304906568672933286484,3793203040733890052314860622421,116241961558,277154422952952319776017004200585204315,23909826915584906826333,4576057476125528671,29856974733472189105270564448539232,33649779844097590301282,36601258895891119215204,26861378024972473799270,2476109802223759500190170059367,3773371812585659403318149386857,2476113429001218344082526769770,3793203041324257920268679123563,23909772878986988360300,32321614270791040504430,3763492480381300700669818606192,4090308651047825020622488965747,463037037836432223131964020,3793203037191682791817545257591,3763492480676610709047746138744,37486702611429177889402,459410703171527897864082044,304684728561435151883965053,33060384698677232177791,3773396000105323967916474634880,1911609144309572045044376441473,1911606726310358863196350616194,374785156793719442012574340,2466254643221563339705142219397,2515764992124333273787344884359,2515784337298990773601278628488,2515784337298990650455976317577,2515784337298918592861938389642,2377133843235266624495679705739,301058983453581488350827148,278084522940468074709783181,2377115705658155273129506902670,2466258271770738309985568297615,2515764992124405432539136922256,2278072040624234737382498505361,3763492480381408751883483222675,32174472690159508329108,34535655966782998516373,26861594246142497985174,34535439789602838221463,31584104809011551474328,29517817253581004346009,31584104822205691007642,2505894111330611594360492659355,340930363327552033328272029,336094069753274360757031582,324003335781555780356018847,355439244338615427194229408,423138205676134613663027873,20203726411630140624105970412556963,308308554216915279507526308,308303831273901288814711461,253902021312832249476518566,282918750245189330402218663,406213243949297436000260776,454574999821002981101965993,379621450313938522672108202,2971186666981249111185874326187,3070244848864345375677988147884,1267801729533547841065361478317,1257819624170995367112986006190,3763491271455336935668464652975,3723878398533908715125376586416,3763492480381408787059264885425,3723878398533872686328894493362,3109856503562975099229216084660,30911660032861337989466484223644341,696981374102595161235098419262847787504310,454574852247050402700890808,493256788495342665231176377,4090296556919147956344774660796,4209121874843481996410426233534,113023029951,4169507793586349827613654258369,105503953602,475112864947218479671546564,475123491568991181428036294,106578547399,107652289224,484794307758040261008233162,108727866059,489619974782594029768020685,109798920912,282920816586794549789332177,282920816586794547641848530,282920816586794543883752147,282920816586794551936815828,282920816586794546031235797,282920816586794546568106710,282920816586801150348759767,282920816586794544420623064,2317694585100622522853365125850,2456355958758781259940256551643,2317687329479020945277100757724,30255578934535570723549,34682797512225863111390,4863988760683451105,25680894517037350785764,24795270626727871910631,25680894486251025208042,37339633152164432024300,423138205676125801732084461,1267804147680352996499180032751,2505892906980683546669371757296,295012731564541987458781937,494465713594297782285439730,24795342688717003559671,166173459780896683451945461498086232824,295012731618624756815860473,3723878398533530386369204687610,3070237586602510439716138193659,2416735833167861145145346495231,2317670402008789161868189242112,20447046011897116604632826269274882,30831778316589461103425851427263237,85080734133505068915752721102109676296,2525699944067294602927847084809,37192960029468036305675,249913038346299138246847887147439756046,3070293205454462146271476519695,167502525477800362327216208234809529106,155537688445777277236064237862169875220,295011698492852656843920150,696981374102832883205835612903788915725082,2179007819572222628763344966429,26861594155954623845151,155536227676487395025366679364163605281,3070244848421623515705372250915,2047287610133179675142859125244639843717928,2416739461273719753907621892907,696978715322273227600782983254887592301357,156867889997223168094090578797234754351,63810651965122397204138449283530167091,1049896470536797712518548263735,2476164203885642158507327034168,2525624985795799388758018593595,2476109802223759500195002422076,308312391481982578569745213,3070273862641348312204681220926,264782796933714012697236288,455783778066684812883104577,2060145019929785945975989375810,2179001772729533281170834887492,268409573888093128766493510,411048357058066173695497032,166173297343346817027320409715485774665,250569863037254002317148130494045098833,85080409565402373451361176314947867492,2179022327420179975438831588198,253227345304788505297110627480798630761,14006153015856436930172827817199496164164572010,85080896402689045958799755536240186220,295009337021325854985065325,277153449228916991009379161167478526831,2416745504574418062178744144752,304682365432396758633714545,24989077562165678022353925388538739,299846662153940440689709941,275660472618516384740184951,282921259308652318818571128,286549955535124646797251449,10304672454428764718536550725423994,305890702469599640033039227,2337458098201018016701543388028,3109858921414632362678089487229,19148892559436573398894741836927870,22392978635996709780170508754621323,4040787420632753455921579234189,155537525879453838332747405843781391246,275661947511497510402855825,45677323562231731524274072920384882694458347557780,37045314008291889779606,295012731672674566862410647,29856974723800044570495395249558424,295010370201160965587342234,1328615238961551985237876870321291205546907,2297893588806168727225953850268,144902403650779691568502618205111718813,15172906370813698856760166757700512,36455018197933184127906,2317670399204721928679705547683,277154422952952319775224271699652514726,35126023839124121129897,32764840562511371801515,2179001774795568621825156584364,29518339723916216669101,24989077512599129068293971209982894,20447154954256206821151155791467441,914746799889189085788320324952080806712242,516713542176878468666013457419403722997683510306693115406431949759,696981374102832883207163850541287111136194,308303683537808117436683204,10225193418219527299371861103900852836386578946086748230616,3783299521305176813237878625241,28042438110221288936411,27156489905753658495966,227305653569578170133058527,227305653569584767202825184,1862070986719092325309359887330,3733781917667420008022474757092,696981373615926277933396179854709102351334,10142403264407387126731452154549223,696982703574168047623575859793126546117609,295009779833293012843762666,67797605706495997293460516603259196396,85080734143412216745436372754323117037,25513206805908119618303962734342414635231831381416311609562111]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40273939013392310970544324569453508850790538711769727528515999684090684473251225627387827062881120497140447796085602396336205365128790355609828867139315380254880572218765135918851447241328731837996278252230085214277143212529682961277654141794901842932513045297579706067479937534453142442596300713592363325111847110048267446572541238527785016355863356465747211460429852068712966583304808161638726750986189698966602656740482816706498788106776212603442016914598652828732802707805828539545816669415939990261213229143442896966100155629506922326713023741205712300610831878030363044517193566270433714424219667706796726734552461967618692583234196703854870283719685824563437649101000769779569357600282251213686430797347098885780264165253678545205552560531048309703221919204128688510828975814730199694283592443117287535485466686542105284174004241076570559199795916990655402819216620931237389154422601658989177553712628308827381501527562892904335759313832931808187038206015578539613421064192509000234939206460161416117084794157690968804468032933162718986578659268145553924573251944159900755856595721601325159145908296613344656558033799773001909550363636476034185135906283145757744143343427402915217550362385813339295208839979116572414508451121076239912337398228836551900399216569944082175323083205448913305613304542325474629002594163789084640010664034037662748543887582941672613420301970134878458859393681240618518281600321025743748655789810836280824875927770087470458430517722099542184203760786011287641233296845229148509711065000422566272660714642898706551844381683127844223341150343320526795606701995479917421457692956421860897575574687974668953882804585742435488555314180053767317803378006869460364846344828289825112344793467461034544831842447581328975733778418786798158454349922412316710866474078445783300330360892800407416002238386585764356566614932237295137509722589676046672625508065357606228434992817358239480562476160951003323783261618768131467514550836313534824769668300324949152122297484414495988467638880371004379651866590276434267511882108833098931256251928647329117163335487151788165483205549066148728017520892222431364494933587873221940594816484263548766955292989626329859039239970881296813403830571673624223442143273122690461405447512613029366683592841371490223312104289970456182741231489082711336075513455675480066244382314864137517135581276475435521960418067747972067893594267270498764017026425389420292097879052942341830812313640594468508547786399717212291999059031198668642687851922957021067333189925283747750783207296518916978247759331084009636884728587536986937113834838110276459298206602591600028722111647064509736567087678359876504939532477935408869082248431451031343241981763174707263047387988785256197347044709206240727087844290376410303412549729412489510821381928438892197490735441972445261421422284739918689795354082014985677764040792254949577042169323019610746999701646199324237701415796717980087735670995222002686701347079701141005755356115934730814872254691755505713592160674457978848021597573790516330506043761225534734238901227389983780946465654141924383078626487832282486490786962927541481007147606435067870698327002674386097611593882043576724665096605829664217871956813119197527233533673341414145243863417793161203451423898246823480949041013153148957520722489938820260758577301936853667672307755135713801548101897251971504637198533892408844859225249458609545552329298973609576308909852639609368295578190552403738987597418110337591789921823924050496713869173426564816265395253370805396906978180353312965329740821058640037225217345926795215230720394775409451636612899405625618506447524341234601041820125572626276004006265830071114460140251414207040501513302845631617903010793892473135069214854222155310635917018664676118467850375374125768088483342938628928641664673770085930808806622330769212549005276388622603063395569688056059438603878567245988109542207914870)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5665069925587676673362733793092482113867027459,3783299521305176784648696468484,285334978570979689565918214,85080734133492979066594167933251490831,19230042004891512724051655501550608,249908494492307686162947882391715451921,461828554846816746537980948,3050424501049752422387882267670,270830672298319798999454744,2693894148418124077380078539804,29856964820279730287453196325000222,301058541308287839143498784,2515764992124459475734665368609,11329998275099413043622835685104440811803907108,167500902667128020416826783050263827498,85080734143402544010713867017989526576,461828407020607583086941233,3050424501049698372593137062964,3050424501049698372587767829557,80427868191265314913304215336900891710,85080734083981415483268999769270228032,84415795567535305761764876140239885379,295012731618629172311757892,20040902584573217726409714872489033,261155133526676654541411403,760349160396281047345703253835119276508496540212663377,27599482034482358162533,2416716488878863553430177354855,696982703330798934589699265315005591983208,374785156793719442013099114,308304569143664240955298925,2227012519653604516969650643044061765899374,299847253152285948957168753,295009779797257610433041523,10527215014066920793858266673559794637409096824,85080896432393560500852723380489983099,3050435381382074904257051628668,3050435381382074908655903446141,10385851615279612319558610195354750,369472147035265,2515764992124333273786539578498,3070233959825051595825124316291,305895129976429699126924420,1663987281658921707677504771206,44214974365898902536844484252674918008472383722632,44214974365894249751705042562472903095274088567947,3050406367162404153156858975373,1355848464654430051047490749235955831673998,3050387024349290319090063021199,302264220284781517201020048,2248773312146818621128288048869790425093274,4413800345921787039,17363565088512509717354553282827425,3351078359224915107,374785747035484401603122340,2476113429296366249257584202917,36159095574643086365864,36601619197035313534125,284125314881608709078586545,3723878398533872664338930373811,459410703171492704633394357,2327604145616478826740408554679,264782501767774641478079673,2268154009510857614275298366651,3070196483124643542324197758141,4129908220029492986305799394494,10385792160306032874741118528525507,34387757689040325973188,2069166696128345225447508863867476994954437,33832128924828120125821589575046342,2139403405589468602703200949447,226094366260204621716722890,13630789516704225927292148277974220,10385851600772502340019491095221456,3109856503120181183866148918487,253908023169185270478725872963636597977,3723878398533818590357076350172,85080734083975374691255843334925358306,247857539806734889492550884,1862054061462415769924861596902,19148456740462739556785849406526697,37192960029470452225259,3549205980934083820,51652612997558112589037,33649959941898096776430,37340443892473248224495,308308554216915279507199216,308303831273890294772241649,276876482798848542256010482,459410555597586292834473203,459410703171527889005483254,411053227052551430178739449,2486073775323033812326495163642,1238086335987229865071686882555,3723869935610413561351290262781,3783298311641415384663353431294,2505894113692605527712733598980,1238086335986941628096317265160,10304335654941447557899518831367433,10142403270453049909069244167623947,7789386226204146541703005213365516,33832327020622881016240913838642445,10304672454430092956103678298133774,25070296340730316931745904729920783,85080896363065285472934564519535351056,85080409565416877166995646704291878161,83086648750910034172654521025814074642,85080734143412215417198796830121137427,70456386216586847059251190246918001940,59819560017913150879960194246011720983,1248192555934793988723529972610682611881254232887858457,63075383566513484944581720876392056029989186905497731722253594,696981374102595161235098419262841076454688,2169128477774349893546155840801,10884048715314325628355752232313456145353413925,305886274782577213576647975,2337514925536680037839022495018,374791651651070986844607832,229723652998932800272766299,577748412356550435810774641731773496124248493688952167,696982703574088819461061451322748981089640,146890079366030557442249367263327884649,3070244840157428127491186431338,37340497948865331533164,253902993706008952314042989545632241006,305895277099907959672280432,2515784337299044816796807075185,2505874764828293120124231488883,374784418923954293264586101,430393531643407235837728119,19797890041790804217986280237176186,1267796893830737750308275656059,13631383816187213599537913625056636,2505892903733876423708277282197,155537363630074483623923312809081050519,372367009952535204732900761,374785747035486605189780891,10385851610443466391306522017338783,461828554846755158048347553,31288920899224704030115,37340209683300512241061,373652600636671392046749161635465588340591245740982370643423089144500734662069,2505873560772323853564369966519,3783298310312817347042902775225,265992165457110434103039419,299849025319003227543573948,2377115707429132776198171268541,1306833179064121069555352740368888683042240,229721881895328943919568321,31803828511904716340441233947301314,308308849382854663074551235,3763488852275622205095306237380,3763492480381246611295070229957,3763488851832612105955277444550,10385792183276066169276841876657609,379621450331966117467985354,24502408684908899866776931010024908,2525681805457057358504417727951,165508034357877941549331317120837096912,1197934844983480790348695737090046016689620,19148783571140663652603113002341845,37488251812312496772567,2505877187107096868479346939353,3424288446766664497844524166513652229523353596215988164266507126445537,3424321357661574273036292522877817875012061682746259064300942252053993,15603942085787887877288929668660193978100064506909122634065686743461748236666197513727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 76842675869222350225487537125997798313849271220160463874994579924390320256381201739992703724278869997301946282094862762633972972724631601933014036770274426167994736450375351385625143726953407088776200034448781800062035542399229366251307078178334028474136281834806161245358930242313612229837539657794273390227344504065917873944169678271260587675045804718691613028759842359153497684815469980165799739127549030506764185138068748687700108802553772414332141609317344922659561222999952028194382196722180996070188731133478110636193629606430275419950465813444116312424472470729802350636775661914834781949347071889870210524941901561469424400161517187002163540921309914054745368958881419992939555447058447142948452280333346906864823703336618064955380192638578866897371903944352245995572056017721653258947211264490342240375212763381741494729459949839049025243056363176213262333496839706829125382465279757616633386014812867283693393414653290322607490999020735995443316829853234428219790416266916899726388775128473191470755305964079858958365802876196176861913070140788414103548145519062003072554312491791039090650283852701871207822731283243394498870961379298606468275665692720133332329965041589227088843186121872889788479571254042939157674944916946200593712690051921792234096580044073023298860488679193895968433346979526944033465168241227228376755576560037522226108087825811561638400899524023883497326149444902967340807965493236535863606777008784635933570524751971977386308103065700747332578275674874360224920927983561528789048484106186711770995761801438509250116697153632826590643399671763968889999264316170882016493367249190514072245345440193445979987753041475943391649063670738890392272751300120272993572547985756164635727916408012395625197976034670134160284020627801338225917528636989414904158087161714079235050222414249333738917669990423489392727590017287952815171710093833777840728679216839308463751319532251845339141101321120243816796573894334615272486416450777147808076894814334077207962942300235562954261971657526060724138864793525981987839718139632933880490991285417831132519507379537398465488415978042725659460991706000430803271001310570156466876070276146627261255529394248303155185527327859207886255177392942346672045299318494255315890043852809779310382919474142508708820600573517869372646605090468417315481955426085151974873416992172639591295088784098786376130051810941654842565355360490041730864581046485606744678295158107385860146700931475628152504789924477753484582282374974612332418905104888913865419517052906096758065214838285746696552750119372334375325680773400921351157343280309034843633144335173189857513989519622641516233995999008808733601256313636466863370768675789267201792377861341013187722590273001838489146683371768374337260523047037462324865812975047698460075725250839030193996130560949083369848838623117577889223659940706988222551426815292853781403881166119977687268951704045459373942735281008759617219592999023772413801261304701452986782953083169062329127365278102223667316851913515681734447706438318019609161673097867927385640974291308144748266352905390933432158796150294893459274409413384233836294663675216475295162692769803711597780278638939381593700410928008720882584161509698674970633532878744755842572990143459266243161294830286961705180992714932516174749012876486500553552957618681064784424866789347283332178318179324137934443679457781494028312735788143952543815728821201706074392815769768861491372282324947051603622162476419988281243212693931339794229173198202856600305293039476751410539484495756149304)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [155536227815159650196889953791322101281,93912765595281257709178098407547991168369808381718,2047307549526969251736977843374402010093335,249913038346299138246847882733287085848,1355837825962051556914609976451709145454361,116070898748993955215152923,84416120086088964778120943507185506083,227305653569578170133157668,473913974660849086315435813,10385851605610567035968202602878759,85080734143383198392956350007671035688,10385792160302638583755159471167275,2515764992124459374575032211244,92815345738944633527722115046566898127059174037295,6228732414307814963951045440704759280011762237049478059824,305895130102515090966091570,3050387024349290323488914839347,10385792160301605530045040577779508,459410260377623521054332726,696982703574227486886433140666165929940791,1862070986719092325310701672248,7133802972878182201,1023693656552900035035483731929361275950910,11107110618461406980922776284980715780295628610,2525699946428766116524559079236,2179001770811017847712174937925,2347411190672011276258861389638,227301668748550692083177287,285334240503053958723573577,3723878398533872686337485444940,914749455099658364286264472475621459629901,1328619227943643237374851486834436095612752,10304583310648117730904779124873042,3109815400085126236027799541587,285341177433676756256200532,3783299521305122741461758973782,2466238919954514436863683598167,305892768649057673128712028,305892768648958714129422262,10705577402893279851324724840953579966085470136,1274163412491412232960030810222459547293666,28042221911050895464420,769333376291930731959998779714804287897165990200612840,3783433712218764044851245455337,914746799889189085788320324952079732971498,3892286588954501474704605452267,3971514751468765812298149402604,4011128832725897981094921377773,3921997159638240410497545672686,3892286598695391283899966691311,4050742913983030149891693352944,3931900670211633643501377427441,10225313145530185088350671089631660221757669095337778943986,516722179763117484149076264235699224403113021676890965761878792179,61388644613059327805219347211500925995791365117941,33102556415704730955210029360486390,18243686595566799392792119281109381603924318199,61388733837823510241228125707876979307671086897144,914749458669699214114196137807873013061625,502894314320985675898584382754634147465663934210643962,61388466103635947332930842623040620296730537302012,914749459643373729428114477731924622383101,40561398683973098896810898255865547796030842673151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2465258203327672575041981587412869592522477344763082475498958925850578111462363025912082567636170545783597282778766928460122956327415884207851447854055717691050387470787812983984441168855807724691937064668342570853245321362911184653946502555178774815009715631480722122089741346786609440550289574229999089520834743464298516465283224238213993261407276496948153097353466386183076252564269558138684823487344113352472017850707451146294987832689805254548198745877419572321362648717820659343760907886717481953818815229690554208313747821211436956242977781309089293905857655108264362374752510701565635559520927088404423444337389913864871796147703384689351531336888983325280912608840139680327605392957373657764673500013569329764199779937771532689491064903240017900894298443668686425898645586701388798785829154749505862471231272810294877415846650753450801072509285462238678767377439466049474560276429353524452227735134626851827199338824762515647717346146003264111065468198285642499390454045935711099290404029258578671190178133290153879842359020424653710923998347476445498683598756471580801586774762974701761609224776194116783900655069397920406445820636755334972254803658129617138853577042323384191673624430612734198653387170288943464900702319695828026809256575538380232436682894527618524505081148298166449207054760379148590638440988856877951277253436696340210759793258481650287903383678633487620957435663580006552761670175735208245157387063715119068191306177493916336365432568939714932387148686745002069982497393130703630667128483858533628654568921416085324855396260963461044265788416120458413468555248874188743115017371827314484792871552889699245615455996127249104601157457826481221304048173581323139746252328260400673041702955047964972618715773907149602066595303553676324677930913268337184290014306367367101789668163284525560190608967965645776374183625014369287786375817859580556499192465625978968085924591448724962949369442606858799311667574490282885887128978560916536554680547499132084014202624295781866856155976462386996700807014902834809009475850997331071396123819217471027275088227748932958919158360273396288616655055904030760053218450879560029750960110180722741065987009379448448096267759006696011430605035830591891253008061723149305104730727289413080378915978835085695678927245609810392553424689536308974070353508136562611361666813567039992381622536254099396632572946877727472347582952758085983896876148770950622489405590551717469588084573849421608436398879239496105658995641179638094189404676102076119750300428734305331141407451394593351569178467270141156777904336548158332783208612717467167148470204595142470473444541428486811118673680446304012255599016786687034969181384578832637402018096353125114757859164669298164663529721548587518019080346547001433800349334961555009064298291771262194982574999684008170261431020871949260198631763164248863525966231476037327806292150197693682112019099185340353574548129639053642579679988494165527022168977650316081083043199333392739674833828792272672370547910794810118661076876718193845042847236180617667195265222283114609575675880857403816)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1862070986719092312114951919637,61387797015943117941497542820394228473341380007959,7493709241166497477164406695743588637710948379,461842574390338143584491548,152372072667166681475354252415759170083832819521569,4119731184140800131593621660823258718159343585755494815778,3723877189608089100496201881635,2047290263720858112523056455091878822058022,1383056430633753787703862456080774500456488,2466273990020326920764349257769,2179001770811053883106263668778,1236242590072362033366382571112953186400325769807599666,411052931922660649335396403,2085376634133427448864734889298414429509690,29856974723800339790458168908748859,111663427324661520451253970002671441981,85080734143412214383964900943617300543,1285058431381535286321715261055730434971712,155537525938874960218427644640429873222,37193104116044648716448,1911609143719132115099280382189,93181167163172025679492794002769789605712487520518,268409573870074366037432616,31436620943808122165546,2179031998088632935745348802859,28558900509164714169729298610034989,51629137972070318797600321765103498486620325784763143961188656,914734833104827846384630898353179348572466,1733325223961614385396864784692,33102556415706206766835301604399413,203121969962993007713327414,220049294332211507429120311,2337464144601003520923533875512,90623271874010179231394401588936138572236996778324,1034570063735885040519894489866705799747929,502896873064084290810545749094833958756606878626814326,174613522338463835343879676049204979892959474707189118069246267549835469134220,1911609144309572045047866595725,51628966332569741818048185630236457651991760485981459397745039,11107099728096193977638981049762721751503214993,2601944242991041744729966910482444338803772516782271839915867246959036,769327164374585403492952367754975204023833032280775101,285334978318753916881770969,1904778086202196169604311798165861152133993033863043821707766195442123401967442412,409769406395748620147146787757076125949644449627227682721416616444,3181591323857493534586935533986650847676360022836681052756314854529535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4881383975456870905574156842675337944531179865332957843955739901326061159274756903689499893257230505178096565368587599052168408175405659238987140895401654985651785010928723043044435519872283185183297471834749372381102375468284557200124829647611659041373102328804701245680508654083333153247191947397129186117030952796805556482660332083161338325180668989575299181234417664083722329658943453167677537519695435660115288428152556642795170743562533069513696018294191809766109023992224297868546741853010637869657299814952226482215325291655903653634808102312171955052423142454516327519922767575411327845947059224845931817839398105201075746586313365309891381755202597077057054480067059247480482189599210282373065816439216731124133995593794963307644580787056434493701369411034836730262663290637234693355843948951116252143405081507654518487607115554021693520702629036427885183258549848718132288793183841770945710312232466810875321935458189539709396451124438092823815655592930243314727060643913847885024790659742687746744345004420095596720426132300223950884105979163248272321217881418752629623137060037174069407148453946810752301505867217038194344806536234441396605490225194391744200960623112248488769113063395211467374265354336689603258890137019292174044474740717018602686102104947674723082886773536858789020273320692586640085637918279110502058273879009748928903873861968758359775596545128088946066932783876283875991351826076624393765454971164548293176177688703114917970405587018050563163508294624269664285628481949189434115168300603164934755906256415878940207512486312829492582601345758737523090019794039910819029498937230382864210749242360714517829434204491119766322638685576610124828825700719681966323698583607356108375911571293394856357500665807869189030521722236849810961290971195999168030179310215171584094392082681625185516875730677546685626436626885725124883707847587615301767451242476554603203671788570916983747002888572506918388302316350683362698369192638448480999426257374668047369359459894168484714639093570470760123342586689380757197881506426432885765238096557487224195152594992827145524904456681839397482106290667476370421460675171455839071507582382926049926945905237621441147672319876843667455005572124289416061089039301981289237146386590245336536354191352304806438393958395114873718277744099134328926493129082644840930152143420517299295948733517402498891181855741207258505203492828328729087854015686533993326231943217881438811276290888639284295204953658563885764536352381504994859447566551812285150726771580931147192831793012812168212331673281402608313095388912580093947231178947449122719002948534089363760515607947726071741026506286087126414059656519042980347925836695701541688724538189288551551748041031449595609954896107198043893317357446116315828066045391675350045467685971858540733126027765584498272841751304230241293019386493125303405268571648577151613414382087566097098361277108626952230975097545025763764375613041534011035866218737927838454547416201317845976)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233349839945800144047217230,927947588687232069459068608325215063041869210066983508,233350430457776687796886101,2466209908982101217058854050390,28559841361730819590242289916090970,226094661426368320423238243,4169533176896058677164711746149,61388644547717136446683989218740297790558782495334,30992789678531565876379096182626919,3763492480381156550302202993259,168830130385561170621653677934900419182,2337507665930563710560560650864,220049293773765153635179121,2248733440337309546491374829143192973843139,6302328130556603625414265796648759294085036169888726784710,37635303532075701672649,152369039439114706044654116160754972966050112674506,769333375756609401355719859025054183472946056520800971,769333375979720299180570055733304232080088929116887756,769333376247329241562937533431732851351869267188652749,308310767249662008489843406,454574852247034997724977871,1257883702847082958498436782800,1267796893239991584389442706129,124296854717136937652912774602495892178,15416433952269241792575318232865491,10385851615280202633383372511419092,7302192384999163925776390898784982,10142413177598518121249085675248344,1355841817297328231270419952432262981884633,85080896432375420562882314982115384026,1050908269402537828443061185261500811156188,1257898212762012445133373872863,10437957562169925787044133197648266848676092641,61388733816029486156356954265499422029081680747235,1911606724244071301171686972197,31584104809011551574927,32026826666780580813712,2003698232897324475891654315840663553579923,37487819466751490956180,61388109313499483281547761814523914308360536791994,51628377713584015479124740406964674795001135342683678255094744,914738824439837111184107400937478769810395,10705648194920556672152526915038904631705213916,1267801731894731082500184087519,51628966284663543150054470208775848996507871101653106646326246,51628377713584015479124740406559006757200075280237008554040299,28383337881386210624321137792861481265191545356137928403344659330461080575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 76022626107133325057874681294034296521206845635388852210214624526268692148878604227093763501518721345653906385017765075890675315950361252120243001264468740890910448838044137037953801184816514919581763660990427717161362755739941004049220319324601429818632265551011803867032999072518866360961603802440336778696153110567814013895874708285715080829250564827905799976519934412548716657792756359940689219056123055211327617495153175251521122852797516398694103342628435436456822935424239006507467036092771385423362873950466928938535285305793138862510942296986099862916773090381247210932293001102119649012791448286315903660521776886424944353197805628132447377443729693184801948654789252389208068259701479858801191402086069378140568424973298638631131880049009681952304458188754006804634539185539449213273344175800845246170625787841679264527325736835141276145224839139627600981626423186992333076375254604046599977862689879504477669575656801514561916906303321186174579361841201183576411399037359127001686736616564614115090827244923064940087577665994312678472305435775273121184598656318294158211799769302969381930319260409692468860558072364419975687170547836999540791690447071520415962162629249794563232571419940524405083168701346975676809211286924992152476808563210562644355470594852872844893163768007794481563576570365458405142315110533255765790543193191439725687165228176561699086849681101714557464845655159653568591028023603445285862239433692688804192678071217827639242850703679281788515687802790773302604432812754835444256277510706203510421770251586687817466647541806409307533944840741228131617632084871149563480333043913300939544550398963363236002403932719194340723002167570322067539967541596971507951614876968842133126608053217251463125005588408258180658955452973033791713558083508504664372027056346863918755121769869227613239096954650729182599207659134356964358194461469980760682404433988408243428473017404110911729813908753255536825705511078640464427072362378951159315832481586571948785648568990893655163775799286775898195836913500723809081630428777056323356711091073333783599188239202308451143166778180602315120869964708581078086032339176692358297335430355526580124855142835281882419574224995163419069949965406748919148356885079939346307764008205787140587379257727727040052598598420093257329613282361436774242280574594015977659486153214182480411004472833678779541366918088727984732653876001269516063525439211965567072919981494547824209397763228515179910749523417706564583125053380790764949918752864817179941222176386027908682006313293286757607188750303518155429304716014558335541267274900494349274280115261246571416899239517939236952492313097558967727122318278689180550425817603558059042836221821968119726685970628618161817276178860238086619233570709393010616317714717064049494897069584217057036435495595521345128061534723611726969920997101666616621837411811737051917213151951768468492167569895715924871119069801244747799621801376171212078952814891481894267218245579115174135617218413577012267333503136160376008734415561490528240370991744)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19797979183146072394007623774641159,2179007819572727036320462281763,18986355933256738845934364793248806,25070296340731054747410672606911634,7493665687683042392767060768374501249753750678,155536227834967902260213001824129784984,696982703330828668123036808334367241247898,82962296266054513417852209656301926385972104088198353982201013,299840464750343664581221588,93911471983272377618276987789720818441645152541915,217632033277260507711708380,3723878398533872721526152502494,286547594045645037872880863,1306841820668686439800660249030560608165088,233350872837336665553116385,51628696565448350753615395815898894488342385154822324933107009,9367552709828086495359515588845646444318397357885910326600,10385851615281973592885236000529737,2515784337299044693651504766282,11107110618461406951252109894178871945481952591,11107099725436439614729562174653084868143226197,6228762358285271203919089353666065880318159400029018922327,11463938871868195332178302380451186733823040860,93912587238344256161204653100656121730100593171846,3464762925577583415317204444097205691917705755310770180681750510050778,147559724025512351499067132704340123100,3464762925577583415317204444097205691512037727182888535367306905394683,3464762924974662796855747816294648051156419090519510911564950604619263]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1321300546444989083932951442400144529646401174404923163465663535547333898628796719211897727502548894526755867213297487096947957116576482671569853226404262466632137040898442997293625299942562791931206096495072008768178688410208157927106151460012182564008802803754683004068547578355412441935404551345657382812928512168716809336051961629344008616017517035048249288854891746157642850735497860411376463729873324057102819353646396657786069854904928218221053417327673452990125008361211035386802868666669727571170372570082538296281391364711489578922320576756599697967586749349947451167007907685837151790824262112599050935103045554196038917626802345378137964930072592783060230186702078970359392076816292793280688934636263488259157385742035052246876617103195139621464049048477876528872922191032107687975751301244451730870082042562796824851462476652569783130776214952566702514704081894107117033805204176284543214488330678366686278435564749158746168038967758832888575475153552627862506448490448241273328072410822009507485620572795557096545395434491686808317758459846902125578787047000093606250588959686368018726301042660818056314884146282915990518559027336274978922091432259173034058551815379398898409554846163553592608222265094488784312997161452176904296870583845061434605994870066222835239498383337549659043695666719300061539955181866018616060772873191207630406990649543502637555093157250752895823650291860024513851559236484088455137001073916008737007654211404231844905413954226484775909962579254744005221832697704467120508529354099092866891572751363716083704377408841809434035959388344945556022952514043954237424480258891807864920271669652011492967573140106148117282736590752342001261896390742146370595655785794753281766795847702357811353576651020576289330635639963118527668738721319286174108396485606759911341220707291999464888341377829905339807227608259094312566227736889656403444507034339829686943541815416789654953294360192493943448033307344915017055649901380990992514319984190669267975219187623058505542137557756925974853945625975369121759131807700259855450553379208357060692358063426622189704930596452731762605091744463200320550937886094530638201679159852065253625894328135090771916032508312675772013260421762109291179045757245322353812804367615142516846069516872817039775481657476268339290391589158148870519444371657766327215354116517595487176294304367542423797055030374756579588816343550963872321686008290841955587938721782658193216157915340289443901404117982111524101851355388443929048781547878394895546370102834047082740746280951636327220236858397752382922230585302321790056113371339346603758022707795084514557757688810505820704202355901186767468066368740653532245440212921069215184807261573516613922834953599903221594775094175545618734453961120752810624454364634322480473871612813281780276605311069338879201880993267936719852234616887068979832925496579217012847680106257010439051013869316488589340020932500186783704452889919179368077225901)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15416493386689754300513593473179185,308304569143664237196779058,203120790380165410545999414,7493540445160713799436724301084631473301102361,1911609144309572045044108009243,1257898212318335824243342090012,85080896363065285325252525538802048798,2545510602617765359977329205029,29856974723800339592255804840255270,3783299521305122776650426031916,93911471983272377618227459307521086037127542873901,20447154954256502023191889649475375,28383135660396857411781448251089146716160746326861489922849450384480804657,85080409535713575534448358878604599091,4119731183410049198585318980225650814966278724356340391742,92816639367279757450466541805171274532112519405385,85080409535702692103018822832827572044,25475964284228668315058909844971341,418005567921200937044291969567804314945385220256055002483479814087,6302376021042255684441089089256031566942917052405820694472,6302292201365414681396870572350445330802427423215515344876,418008983105918670772003614475148185397187926747159486682847518719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 783103625411105323966150090187459728312070313303154277231534091782589799420577838885677305980484401903049113532640995114237970979344960832163501949953568599607564922789925130952051557218265930979411081115852429366930617797369808638551772367087407648681329919894244528599040576136849666989525236394144833061061161714577598432575125069068262123342381008824809485093274928732375611613108974098466174314262474553691302363985332082657808616152222515162757860946941582731441186008354814343801533159087112357170217016904843475922577874515298663953821171977003376012422620744642104600204510852042397520256049778842142784888871300566721627136125598507423075676653374783691855011760824069579769893012919080107660938498482052592189728397287293186142498712723404169363444292877224678530594990603799102347295542607853235738795765333562570439899624994845337667448154591297279507392415331701985919057373211827627716896615014352658382285253528529501019142834576064549176465018614067713857133045402445217400370247874641806435738197977544342390225165342564490628233898332482537510890355782488141881066419643516134593279418410830379272933527465586049788286463531987392332602305960730347245426444707455602242329292944771087901138203279179804994538377238685676230691658001760500028749524004366417150685050293800672916130416184662333303571760632059763333576406647574693690321554927315328964137807297939004245880669327053004101280143508857712729220638466822270164067903734188694385755583242262476944759047286016666387706749207235924674444459642589396267715052787929424009035944331753552395023629242818653677222778250490948887603802277079523906843370011596405612714467450107432111256643572235392181195605080279495183165900321525023108836994082170016919150854806795084428757239926124342241195194663903304756637436733260126097374235594212116706590543772764436779075537657260591529826891119425030357203970056139773404299670888464097061228212983029841617044782939833590081680638686327363413493657369829333159239351934272224219043573495660661794031635670583486240837433765900009635997461958851453430919657113125581423579899187734670477327121325066345324651568456138134262966170463138743133077916364663365741057638047016803149956200351176636800452933534670881513809568298391571824151622777380369044818836206855502269831130003843826889327691174726207355391072906655756876005533036738650370964684214990577557794524018988278981963992161698520707739354241533947546914247157079439498121367001221671846735295842285979073984689233707156223555464227880173760833135479974385810496838560984835807774364581846913579763190417260083646541151007076498441586002940467316625458621460997453276567572048898341624494031391318266950322567310249170813621438164384320580431285152488163435414243731115399525263496485799575674058345256395909528954353788743982657325736674143324854304805377424234091235856956922619409059661131252379662548554047532374974116685021)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723877189607710771740029984773,696978714916476474259669130095219375120390,302259497341767516307955784,2377115707429276911177456427085,156867484299469968617625568094744485967,2179001770811017834515887464528,1110807937543766907211241732101860962345041,227305653569562776970371155,2179031998089119331102979891287,1257898209957062497617536917595,2060145019929785963570591342693,295012731564574960190136425,3773440730949900552486545694827,2337507670653596796545680416878,22717259500327316129411219466264688,769333375979720299180570055727257978875771818574356595,93912765595281257709178092361294786851259265851508,10304702135973716342882254030086264,93911471983272377618227459307521806736213224464506,128285755817447094741582646665754714236,93911471983272377618227459307521086028329033932925,228514579263063391565258878,3723878398533530386368936190079,769333376291930731959998779708758034692848879658082432,3050406367162404157555710795905,286549217377131292467142786,15254115247063554687426646894715012,34535439787401395216517,233348806801969623220887686,284125167019403718386000007,233348806928120990322139272,286550103253192394753187977,233350577689427087616909451,203122709346136952289894540,226094956790470441883148429,203122709418212138513866895,276868808088519353312747665,146231713023798284198149815903959916691,494475453367069110094143641,479968343531693559997669530,37192960029468032147611,275659880251032605258064031,111662453838325186633113115182850810020,304684728561435151879807141,124296611308404981354950757218841272486,2347411190671921175649215324327,2327604149305485279923935649961,10705577402893279801797451420043414762203390122,19148506248391576159412493917364395,156867484051891632757474265091821281453,2495990595001978371716375027889,15416493386689754300491601089568948,13630789516704225927292148277977280,473923715550627485418004674,2270475617633979093232008626146389154603208,111664969342447779731961811060960960716,13630829150130953333196330930282702,914763418078861924352334076277101100048592,61388778439313906410117708442398072206493681459410,111662454066129125075743457971095609555,111664320344970261942849468713617596628,1137523269369322381890788229933197649675173953389863135,914763418403618190304187743048457195069664,232513542888777787668673545901859005194896220016345056855730782416395975270647,424357756946427689255051514,3109834742898240070094595465474,13630789468342470758209713135034628,345607657952213680777751642566505413172001290882783200994527570869178402939148,5675491713105439357032211442634588810460332420479600258080180802461966,3050356800613450082207563686166,279812878904908067903166835543838957850,424357755829420617961185563,93911471983272377618227459307521806736213224464668,270824178864266266725851423,3783299521305050683868794790176,93911471983272377618227459307521806736213224464673,769322778486989096850203927288872721045218191310332194,15659704015596260336522985257312547,265992165457110434102780196,276876482906941517497278757,10385851606819492837555239128572198,28383000809648460983199398246791074164947878858750041219997897708274983207,84415876746694950045612314105944187176,137394892082911251868049577824541670222937360998697,696981374021505151412548125990340011401514,1236234549672223827508869911079136830041354990489051435,3050430545678850488929169842477,29856974740725743986933940524130608,9023836641491417616955254836820492286915566454601953714485,342141060322854506272465209,3763488851832612033385630966074,2080014540567569833150925644613477519565115,1137460423014841195652739585847650241062290316059746625,2476144861367694263810945622338,277154422952948685914143639314405400902,305895129976396709213675847,14050111999966381715236237859570050078838497613,2109652950389792153916683854161,850117508121090896478778133973230560469362655174926676,914740815685553606272272013307300743881050,13630789516704226035391736695988571,36454243479822439194974,34536232493505190306143,1663987281954069628226398069088,32912270382318639194465,305892768648958714129424740,305893211515041625350087013,85080896392775852466333774888106893685,7493507765422902514799670151600979930830217590,769333375756680180088039414219408312186974753766252921,3109815400085126236027799708026,85080896432399606901702925328810680700,692809047009941327762721123368480079401900883862974424844009218433,6302292201365236264538270487733983674995475511455876653454,85080896402675740247773828800002204049,6302292201365236264538270487733984883921295126085051359642,28558900489821458297861330671673756,20528155833606477321803831685947805,3783299521304600310704133349790,255111833098654743228490145,302259497341767511475593634,33507709397909322960942432741171619,422939670229698215929763330295714417263369649983059326949968322980,19148892559436278196847410905620903,135596672063448107314551116444671943081,83680068475818550605565782662326241486334986559920,152212022010759555725848704698176250298,20527908202072715298549383052927426,1361286996617747753074191723257927493231043,203123447504174285474505157,217631885703307914542227910,205376111180572908448973145806877761998,2270475617633979135543969536739852451357144,68697714047903646891481162340115259156244784030173,83086567591561058623177678062009885151,25475914766627096899858909533479392,25151356629110853625134670737809889,28485141916205460660706,7601680777009263527600502527661880221238337168785766785508,2169128477774836288903786930661,282921259470781905940783591,83085512698250257613679501540418429417,10304702158945668765400359257481707,70273740770913946826576138315354632419683340041120838494624044760585100963985562909607908358791373302,82962296266054513417922992376711206276967438695475988973527551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 147658299667561339605849444328932809705187445410602454072696281153784436768843327466480592623437142635782793415829927290581288381387590552420664368163492701613981668643945797106400923018294656192834157468185748147853735994533487292320379157939967456914722722712158894207431354889823064668642024159195345717753042756494904190255282731836109216537063464896562472870662261733014922597068537519609344531092391255515447037386244037386310456186282254803689589138925218244875292535565005082652250169093519539490356136009917792604987093875897171712474643782418892433246112681832612543723059901261334304726966262052290986112250807338572679685957115371114838267821086877368522397629962926034128118493233583381275232660440082600118059735971970430444597086179597356946121021354083397725262053658659396558855246314106987012721178852633707747340185080739086681781659404498210551931413770670741484519507505154721557440465815199738500954572806320115329411705083706187165179874997380327672109055576062643505665954749823238537805299532842993171767367012797631061420762884694573591406455060992862628431293911543077935071315372372296048789605289595177951918098193360043874393927201983399557467959166157511244167422693560750131337867467446970856511645082885369366590205972795851340572850398095759553714925790677638099883817957093641945767518127166278161815333709564301416299644272563285820789949852203657891603774486451600742774581496955809436961749922220651435513865684030067418627325404279742491107177414970616786919933343265158650175020601815180907336410586945485362019843176061350902543028280283835282010321762882458003630419286271234867736083679917573504619862688495258096847629700283038663969454993593387682250756983436370647365056199667572242769946806299223925074803725683648976594265040015686292766571040958118199888865599020201098965075460485670342793118594412977882566219014056700471351712082444923727968757386726671836000374389967518568773552718858031936283493492549612168298023014300697655460468345772806262750108508631067402132684825695253139509997144430549863575811071631631431670401325041042881518780089787680639202643680266125264918367458455779332773294736421746314203443548933911238578751824080237676501646734484773065155686966309745959048005096510781109453637090692002970856734745891968071792087002115901823438630927329272567399698763861636542179085178378184315232779888788392838245836545344145254216877795583957234422241605393089271649615343868737986386767015370114926278596730182453571384242883635321354017884460758162486775431718171585492166013747473032775436380969725758145928273544142784234495333566853433058522998879554432080700014505541450604841354566920850731104442184111982866038655897168166351300011700137678536823314677512257828396111612508713264180556877213461291971023249803361320458621431758914023543156474951080558361734657782629766324700952710155131392311797888692863844028255353049742166613369891829172808619048457332799741787165853204673782647442811051712962681926728228658916096402776013304586109121992658465522219510207722328735178448203496458421173210659813539267892629097636059170978364657481913538531691980208663382659673470623542846820469882149834496364640140660119981773706784821163355486572140411878941874558499903702894986680584017835057388340596665893171971262149219334923413396302958219576512678929964827248809472665102831612366666022124129240334637230788047769699150425707410238765057052358939603258416261873051812790490612139366984769213159856078682923974946558270194601640818360055486329754168760298943720502214523650860355217253828206646174783271233398155598848597899391089512040)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3070196483124643542324197958144,93911918194203584972598556673593583756468072751622,6302292201365414681396870572330633451519103828506633839115,914764083017616094856842591297707904377359,9991844647573044103632070018672704347830493716,93912854798262051426002659390801843552019459351148,2831217933944534472931341455904812344705034574911759982544751271033302871567377007,180778901966335336432766123492327694960,3109858921414632362676747084401,277154422952952320513886767148967273074,15659882301933131515617186304762484,128285918086627443236013220946269971061,9991784757876466058076581721873965153397252728,211387935727633346704304898490981496435070202822262536414515523219849356567363749398323854,1245214015731974011324108312612143057262182946686804626,162184964378319165392556635384102265494,146230333572349974472567255756885467799,91354424084325759378626543832651689670089045713562,13630878600025299305589505871979163,33507808469375222360948313726886558,4119731184140800104371030197559704205180564569692687868584,422939670229680254804766806047579254917796087469192773651462890240,51628377713584015479097510503367992769848231884056594589426498,7699760491990234300617788763434650907886216863346569749317,769333375756544063153587051479275639573251523221922687,769322778486994541368074721736290648333684730722788288,127827371935011449699928283930415482953391098685693593631668501212417088452237383523640319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1459988204544254911477201606652664791737856590510185662013715277861362915901305602540375336004705143837645606925018943166718961103740391915189018935879327785744269055310057031523525563539175006134766015876837475297257317707101396611269424461151435868365363332022333263198821196601454895857593167169339870542021575948635769095215326595857469957130668583910824386215291614584094820049847499492146854878788940937139739154632647781060896252191997677622153044084595704389012325531905271203185706691636308174552201995709327078480213837994142376273243731985412589443407010873596989380030143481687602778451655479627678353672537054754151692626848451513878089053984324916866392787913477693850019588919287347624813524638897721530899241711298059782273276456547787090491558638953545810579405134193914760572732072302844327323603877436452874157818363837375019635123013419117061457769499587483691693606508817779547882875343995545516980962431347083132213470654127995943335037361925824018029227273897458530660874907124325938559465772614351926263074299150344497793890876159734923668887369768065807938527648790823582622040591825588089309354140497281981739816257058917403448699398237176544143464400745582976771789001709686102864453159410598091006783040402909023957790557097316546731066722867919230874312805288697449915534636475238088706477298954050792533088586794978542103475386598408801115214946299136706519840920485673172277504038459874619852853331999750765640734634709989592257245602949665122735059328909514911216578342405175566221315508327704888884909547602717687956699745219942438400114366971194242920516400901072143250003866353158074914280723451821513869385726621197940705154905874694768337776600664150753783592354417085378850056065125756306341758524100071794463689146346704012320382422635837254871853614161775165980211882739699446410864970376922740428346264875240245941687062258829419712008630287166916250168461496897594734941660490209621708602412055588127728574006496350475232562241844075526242987238917797617939559481481281983728498685407258258928362930298236419208277977929016577766196013642413941924666938694879221260668890564187145391671655897907926679169407171923347584619790749109595735330548509723472519179348014648165174566904680187624322836224054438519928631198131994488915871587180284647126551273460889871171863364452312015314600843878064663453501115245611158404263074510140716833462087319179812780726209373484290103035826867231364610367576070823397763981237078196649227634578081900815735509906908186752183470512395120428012413749882880021422188902338444841552084000533946343455331465193595280263076740081611101307207528041125432496151860340786117425641876346776103354304066617489362542463348030498192246168636668075849344310619197105429124891376664166442573524278921505185593470037818279812771164304758450575530079708586131714062478631090819602672616222701951856225228475895541093923746372326058819513209788900802231834018670442593631212832646)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302376021042255684441089089236218477848474374661593114083,3723874771756359779454902052325,93911471983272377618286891309739701377085859964391,93911471983272377618227456887751525979303986865640,93911471983272377618227456885242228313741784786409,11463802732333053908475031357809461913162032618,146230739418619707641702171640172127723,6302379016025868799784898633240968708590194694154471351805,769322779200651054828279012923503685835259821608412670,19148862829525142653518742075745791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 48438076522869677757000218573837694700063495864389457149694937009641032968825466608138791780730559401165588277937031127631445862279393600176946207648140191016828044337220729816000368915763262778264992760895341458871210256457589090609005313689204100095666260736754394854081174588288336133228791419863738166960572155319388166712576027427345938016141856260497285193327860052613592101133772598063375325498443375294284946059673393413596243728629234121564705120179479976523739247184355202166466935818807938419159285866568154455286967235800860073340234578767760393862493591854747433355857627614174627532062614134815571232100554032095435727836466747179100547894318760371933713615598176442873153847281373107614748284427925199248980015445881669968459810631106406237627310707880750507425794691909875524398664328715871618105340455353323200215687259303168255597267350100576815709513984480332457835382727687878156004356336338985909668457711335097331684834313334092119808416020641804783336423534218595943579142365051127476420395920747713266880793959649491373143748183051362501363467233346244395162422408817615732772589348287730541424532263698312304678435089212160329394954400199079733593419017813632793485077899398989887142534733665622002587004839521253032149046136369345832227085468327256741382922255943041927163027381578294856418003882918005848308448789041619002878939593015854379158858954076292802622005523432465001560020657718875441638494699694903699479307064056404972604469902094686004121372083489988337377995022485587151643790825688063208311053601321385750985309925485980610344329801501729161533895771864698754085006853470670877113166118073082067346174713444321273707470829611358890671056493424062248472621127780122247799081225639116106230214015057161373010254141633737331035067459164700865414652001237089166966168882159173721958224410063837822054506161868414613208865271087050210664251827976195579992168848438771926232578890995937866215620374084716731966106215327256561277301027100329782337856542440994417023675843239047979751848912298368014463671351232046224725740008392153391102523054967767837389116905349287804101509036303340541787002901108307785992648762280181417856274237984378142460334188215931237231991182074348852603830087322375076362038228811398360240964888458685090605206482276221794901911277915846044456652624534893509249377278305718571751545249461626358565942718934002498210340563830471196649418318982777502875325191461449424883475957991001262483988567197787140410248294731711636222692434079547708430844109835409230955859436952381154786203862351387319168555628648080292066139783954812795887705856598744913085911450039700521260748914921023935263372144890025920153676745796380573300521592221547206732350370380908455981946814572901309294939540248863574112934458884165502958060247355137)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33832327020623619678736363153401353,138857820967934861070504296413630319102951649060363,233350873179630049917412878,310730685032302909387449872,51628377713584015479097510503854770645065684470008650614220319,51628377713584015479097510503854889506658762378406833697891877,628634369274414292118677325247411828942371724141428920944111658536,460792904427651275818870468626560860192402471872830580154207872554,3464721778521540647360649675141769255880937414509231817267551719925296,1274162084886058727892053229799695904417348,10214961001214202969812123754828341026823087693,579269232554778110854028249770691313654206511045514549040123520591,18580598802460543471883183524685406,11463802732333053908475031357809461914504537942,422939670229680254804766806046249702324210011531532826515390113630,11463802732333378446850239147043948983408142287,1904776276840212084298460889802079257377663175731780335915527638235055997720995799,422939670720111756245115670747170546459278467169386013533171623926,70273707440936774115210648171393473598404880193322782046796721149317212321627725810494790834215725055]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5184949048234464587870871148637043466671041799685995454784053985054199101393751707799691776857833776673879223258244693692854772996826154906757532826768675265726594130075720034169274765517332536091106666233527985559020135118750189517317265836722565324373041576146237500334410151497918081154867750040342260437684772738448913172798740771480814186910631423686890606041206649055767952179751984651868066812871271382441829234163045783979386890192902017058298610311110348372344129356831598650499752396468743616003378365121398080394593864706844611067774670253508691749673020635714453876514680361413274432677691483368510850623417083181163634683047076021470571547047744455313964493163010160713115409639532410817963183965643336048310334458763109520939553204663877740661844142892891123986210560759646148087786682087254424591315000505390265206378719162807784572334409496843445990866944380450551783297209908526859136680531548416964983474860557691551645944299950290807436195577865411631793633787494850277159598955048013520373433791007438683514845909332236450528284084131973378910913435365965744893642738148442475331031309267474065428171786239416322109314128961791530135376234761954655045684163418125913869444221325897819991154668470079846440819451280589848002505558908532064893790194264866889680444456030904546245156978583670497187653104558517300815303867646255749843645826917031012694076878611787983378646648763282300876279833845585201486852726137017688176114335842162419679172217110232322646574728453084025101498680305182317232209604063162954194939110743287720348870037213111313885135578682596004593441367628227393925376680627072446053926852111978578204445436698778017097081138552861097741077445255369229902366082455094538397900239164884121703752221481643529829412093638889772987708465246764106125684637299163618751969957212323552639120535421815282523924875975920859939770197800085604881392968864047260896618707775139221131566645455831013859562489744196028713036515338780970794815520533573292440011662007041628835635576622396764902452070240629833468299966896834923127837014459209641469314050822004140274681594760385978074485827417402933377685015912159288343376294014270909685540128096112356650020944892372522098356391158328667618035585667600194993023852197236171698516872872266909193644012408344330744873737468863719578663338759923142302088676035918368074950730613880196449860792387324996699721287833345359693187196799482531643606961862516451857719724200959899920853267449259286068728596769004891474498644795283796630427673569425702193983646376984644578717530803933645283686336221549034599157917597490394548981399058550741527627241399727687577737000191669690144947163146819561235146434211087768744765222831544949566352949010357538818729100028473446937590913261148247814880371077316641407065736856813568922179825396551850117522652207656109254585346338490656980414896739839262302861051073166772299312999544871983763788631020109246845026881920602892363903468198761317109657305355278093517930476450392771152716938107563413547706020481204346301684609687120019862)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1399389981974249744686893476295100331206788]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 133 s12 10240 (Replay.Compact.unpack 133 10240 5303378576114877606680807181445734614182559650016621991155475182962029917282936140765614137432661184503271839810942862120634830065677799067590900679413737306828560678733393145070924023743614466348645425188476964006321845194042021301587635907261314076386790954989071265615804096671562051645195769778660977130867301339446071167258116618253319421755673853554517647046943216138896701148889005422328614286947923161259064874219686011228317151555734959722853133808230694133856081621378841351138769810459363218047944839559738388263636467000740192511663649272864642906326394883038389353351962838908417928624731446755302805983283488833957039658693355546475831139527464667929025791262063019845718893966286354744681065125945)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526854476134847628626900490895981851728691799560136003944448 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10372
  rw [show get s13 10372 = 231584178501592337526854476134847628626900490895981851728691799560136003944448 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526854476134847628626900490895981851728691799560136003944448 : Nat).testBit i → i=40 ∨ i=53 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526854476134847628626900490895981851728691799560136003944448 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526854476134847628626900490895981851728691799560136003944448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526854476134847628626900490895981851728691799560136003944448 : Nat).testBit i.val → i.val=40 ∨ i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
