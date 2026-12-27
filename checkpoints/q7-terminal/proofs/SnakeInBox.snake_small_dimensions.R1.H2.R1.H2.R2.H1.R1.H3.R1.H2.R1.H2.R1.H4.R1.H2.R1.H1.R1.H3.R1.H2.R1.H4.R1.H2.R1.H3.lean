import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7527046286980775231620) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043)))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 98416425328771) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 31338296188949) (leaf 48930482233365)))))) (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 1269787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))))) (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 120407194820755) (leaf 6862900449933387776138)) (.fork (leaf 8043618171440365453450) (.fork (leaf 18143888236557) (leaf 15944730714125)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 34636831121435) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (leaf 88521357582479)) (.fork (leaf 122606352326807) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)) (.fork (leaf 87046201075363972785569808) (.fork (leaf 106113677910161) (leaf 123705863954577)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454609)) (.fork (leaf 8264866511433774596240) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (.fork (leaf 29140078370853) (leaf 55528357437477)))) (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 99517145063587)))))) (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875364007)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128105521160359))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 128105521160357)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683)))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (leaf 96218878664867)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 59926403964941) (leaf 26941055082509)) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739076749)))) (.fork (.fork (leaf 8707655931444491223180) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221931) (.fork (leaf 131403519221927) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721)))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 91882494649641645491159056))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (.fork (leaf 106114751733905) (leaf 132504104607913)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (.fork (leaf 63225878437907) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805)))) (.fork (.fork (leaf 31339638579221) (leaf 29140480991253)) (.fork (leaf 31339638464533) (.fork (leaf 33538661720085) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 9002839869819446395028) (.fork (leaf 1499191) (leaf 65425170161687))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 101717107957927)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135801968320663)))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (.fork (leaf 136901614280873) (leaf 136902151184553)))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813)))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570810909))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 139101174472885)) (.fork (leaf 139101174472877) (.fork (leaf 9298010295745849426076) (leaf 1564735)))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 96114251527134608588390430)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 1581121) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)))) (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 106115557171377) (.fork (leaf 106115557171361) (leaf 106115557105825)))))) (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 5839118407) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 44535120453641)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 6107537483) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925))))) (.fork (.fork (.fork (leaf 51132727140427) (leaf 44535388921869)) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595)))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 121510330671253)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 65426915254343) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398278219) (leaf 51133398212635)) (.fork (leaf 52232909905995) (.fork (leaf 52232909840411) (leaf 50033349713947)))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 138003676356811))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 123710025195735) (leaf 140202833862875)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179345)) (.fork (leaf 123709890896033) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))))) (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100056611) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 130307766132933) (leaf 134706081079461))))) (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (.fork (leaf 61029808365639) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 65428391780423) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))))) (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 70926084153393) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))) (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 69826975260759) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 113039213253971785714155574) (leaf 140204444672243)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139105067180221)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 139104664527037)) (.fork (leaf 139104664395965) (.fork (leaf 139104127525053) (leaf 9445872513900345131228)))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393)))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 116061638510497148659564608))))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3490053))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3227913))))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3244301) (.fork (leaf 3211535) (leaf 3326223)))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3358995)))))) (.fork (.fork (.fork (.fork (leaf 3277077) (leaf 3277079)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689)))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3375389))))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178785)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211553) (leaf 3359011)) (.fork (leaf 3457315) (.fork (leaf 3162407) (leaf 3326247)))) (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3457327)))) (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3309873) (.fork (leaf 3375413) (leaf 3391797)))))) (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3424567)))) (.fork (.fork (leaf 3178809) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3211583) (.fork (leaf 3244351) (leaf 3350935)))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3227973)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3440973) (.fork (leaf 3342673) (leaf 3277139)))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3539287)))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3244383)) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (leaf 3342691) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3539303) (leaf 3309929)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3211631)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3424627))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3277175)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3539327) (leaf 3211649)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1105931)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 647175) (leaf 1105999)))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12482723851)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 85771570872336) (leaf 86871082516496)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 102264245534736)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816)))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 102264782405656) (leaf 10201194520)))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 86871887822876) (leaf 95667980976156)))) (.fork (.fork (leaf 102265050841116) (leaf 10469629980)) (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156))))) (.fork (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556)))) (.fork (.fork (leaf 95668115193886) (leaf 102265185058846)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))))) (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (leaf 139648580960286) (leaf 102266258800686)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (leaf 12482895930)) (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 123157785346106)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 0 [30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 23] (by decide)),⟨(m.upC 31 1 [29, 27, 15] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [38, 42] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 0 [51, 63, 23] (by decide)),⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [57, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [57, 45, 29] (by decide)),⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 15 1 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),⟨(m.bitC 18 0 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 23 4 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 30 1 (by decide)),⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 2 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 48 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 4 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 58 3 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.bitC 63 1 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,151735020720143,46182978195472,81369497767953,151742536912914,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,59379265671198,332092513292319,340888606314528,393665164447777,464033908625442,340889143185443,393665701318692,464034445496357,393666775060518,464035519238183,94568470122536,376077273894953,376077810765866,393671070552107,27651248172,19596021805,23356477486,27651706927,23354118192,27649085489,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,178140481753146,230917039886395,160547220000828,195734815412285,178140479787070,230921334984767,195732665831488,459649822396481,477242008440898,512426380529731,442056560644164,477244156055621,512428528144454,459649820430407,512430675628104,477242006474825,512426378563658,24430153803,28725579852,398961164933269543421546574,55572861007,58794086480,63089053777,55033827410,58794152019,63089119316,63089512533,63086891094,34536232497912903700568,178141555495001,204530908565594,178141553659995,204529834561628,169343313154141,239714204815455,459650896138336,486040249208929,521224621297762,486039175204963,521223547293796,450852653797477,521227842523238,486039173369959,521223545458792,21745864810,25503961196,29798928494,21206896752,56109797490,59867893876,64162861174,55570829432,408630210234900743977504889,208931102888058,261707661021307,261707122053244,477245766996093,490440443531390,543217001664639,477245765030016,490439906529409,472846644777090,543218612277379,490439904563332,543216462696581,204533593116806,204533591281799,208931639627912,208931637792905,200133397287050,490441517404299,486042931925132,490440980271245,552014705430670,490440978436239,552013629591696,427975384820241810414702737,34536448719079703908498,244119770468499,244119233466516,226525971714197,261713567125654,244119231500439,525629111111832,543221297156249,512434432610458,525628574109851,543222907768988,525628572143773,543220758188190,525630184984735,521231601340576,552018464051361,521231599505570,525629647851683,552019000922276,525629646016677,31947657382,33021399207,31410196648,31409672361,31408623786,33021464747,31947067564,31946543277,31945494702,33020809391,33020285104,33019236529,26577834162,26576785587,22281818292,3664450022650534889795930886325,66311590070,67385331895,65774129336,65773605049,65772556474,67385397435,66311000252,66310475965,66309427390,67384742079,67384217792,67383169217,60941766850,60940718275,56645750980,302267762492004626020765893,274910391472326,266113224184007,266113223659720,266113222611145,274909317206218,274909316681931,274909315633356,257312835670221,257312834621646,257308539654351,556419732115664,547622564827345,547622564303058,547622563254483,556418657849556,556418657325269,538822176313558,538817880297687,279308438048984,266113761120473,266113760596186,279307900129499,261711418069212,261707123101917,560817778692318,547623101763807,547623101239520,547623100190945,560817241297122,560817240772835,560817239724260,543220758712549,543216463745254,279309511921895,274910926442728,279308974526697,279308974002410,279308972953835,270508584964332,270504289997037,560818852565230,556420268658927,556420268134640,560818315170033,560818314645746,379611858025047785011482868,3723878398533908715133967536374,290175846307156131593326840,295012731564574974149791994,27451673835331179581693,3367337155829698736959615799550,1851340786573205404646491160354512563736831,311907879299243541086212353,23909610725211147211010,2416152836,4026765574,6174249223,10469216520,36780085514,38390698252,40538181902,44833149200,3490025746,4026896660,7248122134,11543089432,37853958426,38390829340,41612054814,45907022112,129756600832289,116561923903778,116561923379491,129757137703204,129756062912805,402469848453414,398071264547111,398071264022824,402469311058217,402469310533930,391706724463775440139620651,391704363136410020340699436,391706724319651455163306285,31289353326164871090478,33650536567599693697327,394124871286943072905269552,33945864629959086248241,191337842970930,200133935993139,186939257491764,472847183614261,481643276636470,468448598135095,481643813507384,472846644646201,481642737668410,226526510551355,235322603573564,222127925072189,235322064605502,508035851194687,516831944216896,503637265715521,101210296643,110874169668,37635807919851809476934,305892768649057683332469064,115708236105,104431063372,19797899952565706490440786109403471,111947714896,110337102161,111947911506,102821106003,110876397908,3733767402735228284338795843928,3060334074553449714211733901657,658865096222756303902982649870322852565338,295012141304800008190693723,114094936412,29856974723800339790458176694391133,25475964284228668315065503156441440,473913975381508598435877217,494455678061052546466845027,2535607095586705494856107430244,24339961177120204072243441976840550,24339961177119318538449310005236072,23041778044314926414897535674814826,22068380863841420033864592079065460,158197117715687752731464747466059223415,2535607095586705494856107430264,295012731600610359648588154,2060145022143449308805405741435,113021456764,82956423549,116241895806,102822875519,299846663847496232196641152,3050424500902124420003460845955,305893211515041635553841541,116243075465,301056917940763964056211851,24989077512599129068293972283920780,2416744296976998214624686018958,85080409585215455019622469322819801493,5709682305685905030576451060872606052309701014,2416735832577565334771339530647,291385511383846930658562457,36750364204313750999451,461828554846805749273661853,85080409585223917500413821525277938078,2387025268239992790898769662368,3268312835528038054057002471842,3050355591687630447788254073253,110339330470,102823137703,102286266793,113023685034,102284235179,2436495720376259463441191375276,297423793991242605182685613,3723878399419406515649801621934,309521760167592166357209519,28042366043830084112819,301057360662582140735721909,30550979072081988686264,309521760131563357258617273,308311653576219431745687994,30551231273664879989181,113021522366,2535609505025548435034754519487,478750269027835068952154563,484784271504135513069195717,21012873488846466820699227309609422,2535534550296548724926894313935,2535534551181992440463342178768,102285480402,3819501137640591828,2317700629729882809175822897623,2535592580064181918814509732312,112486027737,101211738586,78749971580977664464427060587995411656753576842098602856505407707125875944588255151571241714583736831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8899138293194368103023922780966913747933849998386375789111156442873678300831817353296278336346363637355856274852848047943509751446672362122732228607560634351751485173396540719093922125728755288665268663160119559421774556709491758270599731993578305391616205963955527082421216091537977127766905482667357007730371257669841031379629611347253776054961668344365418206320325440188472402462582041836271483699195267917461351163007926236846255139204930938074943233523677471824803219692828451093805489751727203825696662321083588540792860500951207837004553621080620336697950511336108286405349318008403450788339804339906250460786037775375002215250374761109657788064796501132310839682948155316151012013447518471793708227324431229324456495496420206980388617431986317411746876996318669706488618078205701499798093277361173790890536575084817840018305747238553704191088964805388106351625395678196365862317401250945482959414579708109708687709154551921337856451072657747398809279091810618792782618670607737674635112530508995068976926623857237257660816703912061290364309967489283421253282413175847649310933658004804138018741919036669144805758301998956427289002766703415837352271518822249641004931301762244234299862173310333800161276595753427001162822601392859487231476322832690162940247719283097319288672314365761308113626907426304795491677702845504123994362740572207355029131944379166747160491111574553203007001837423662696921529616005879348380852732442354826786319089972736918863149457948859462526800402254345015945965336408720308536237386675456086855675581355568132043665632968800878405692465479762342665980070234350130125574080063046963863276933675686307000816611519105609145948512794758360032358143231839589991844478745857565992494379888211397412054062450519120951401741790720949918589343051173593056816247173496689532284163740700372533183424432532075312914002601327463783218089910030851757246799836362223509521187381990188747066686246688156305137271347594885194942398108114125221778756748635803696461627324212032148945984748103886108526716073969919645088840286206752387152252480893142831321287741696596589548665782317234324446244263111710570808703163992636671904343462686388120353004227517339855872548343370877568587480882457012984586772712067380810447347508503225277776835088210095304985998712115624659661004437511705421316665601339794325488962868509560122274557922907370894742646586293027998331166185404209101069225861999520074004692349729688381862060348668023944391524783592949956049826774893787513421967735242002311228528450550772150346415301422741850697605733544541907256976563564006714852188051417543648713609139349833723818103289385865598564654905469686584246595925143579371312519501537023619323587797306054840625370896553502502264720124456555420221247050550011471420777626734126277107202671043943129880110104503354434449557269044055265286113193024851192181741142751532011410381063497043330111078590039741520117007964099652121183871458224736842653296164244555546001269374401157779924287794309003088599735598867403487452497526323924798917597850358783176196952532773817806364464888613599411332470039283419513057312963525502927754679576787026189605371295919632481002270859931164855418924733726191791088641331669613334921489434604438152156206936742149603638910249564851583898116005462568159522333937734360931694759132327133139767520267713467171204506638443525017085224805077594434952611287102662901289593207602084684835790241930890224390055831629328580647472013245923924547458935113871834055554524438299812549501318154262772280162018492494193330418182889003546579543852259379186521736407738868266840025209061095763385515271034534373427408695832312932211702588859947828509376430286137880262001123460251722678503000119403990358090848070674635562644068278088035347132265107948734358438435759220252602360134185167184686542617267414054087212949067454139562469752328211712011569151520239591625167270772493295186831986983651014439001523575678352980189921256654587358514649825670081158095626960728352737114652739732182928108227821266001462955528172857716509591041828953525798309131498174526361935037971625739020883269212186540006560490096247603927836223881037759937279799751603431408533081508172451327720415663263306527920777551211995869455522984962872474042360689106939467190334786930164676612478609074336636791766041330131924015354140950530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3773396000105323967912179667518,2535602251470738818255721337409,308304126367774272855937602,2525627403204806843238224007747,113022505540,2535609513438380717716632736325,37783417958417406104135,3783299521305122794240196153928,2535592580064073812629827588687,470287788290532664729211473,2535534551182010452662828405330,105505985107,20771653705709708188292620749050454,8600633083084023788327799076557400,2535609513438380711120369062489,470277161668759962972721754,67797605706495997883648211980384342622,309522645683378482124132959,309522645683378482929439328,84567036514,664302963572076130396118206641637491348068,309522645683343298557350501,2535602259293131225968621687398,1992894264339822927009259099388007521129066,2535602251470468586882500366956,28484961770008722477678,28485214002356463538804,1881890119114936044387171766901,19148922198661741684179673784717944,309521760131563359674536569,24015571433298488652639064568369786,105505788541,3723877189608053071708579172991,309521760077484981921518208,309522645521242299274334850,461828407236833154376340101,3763492480381354750471275680390,111948763783,4120019211105230444883934450313,309522645611327497235796619,3050424501049752422387882791565,37783526058004213338767,102286004881,111950074520,4129922732009881355041239863961,102284038810,3773381483992414502928971338395,2535592586410618522293267632818,309522645737421677652578995,2416724951802412891149093212852,2535534550296548722723844035253,3723877189608053071707773866690,2535602259293131203978389131971,284130628156466261864092356,25475964356764217491936660864537287,82956292838,3525797111177821447951515521804,4169529558678970041954773570319,114095002384,6277679483434107963404969329302783076180085786792664929042,295012731672674566863459091,3723878399419406515654096589588,10385831768338971542009828030419734,2357267556681259363553881133847,1881880445346907620353327534872,101211345690,308304126367774272855413531,309522645665377284733539100,297430878405763610013012765,3050428136091370625695795516190,3773381483992360453135567819551,2357267557714277038278685791010,2535609513438380695726400181027,2535609513438380695724521132836,114094805797,101209903910,2535609513438380711117683921703,309522645683349892941976360,3763492480381408740881655829289,302266581756288516842918698,3050406367162458202950262493996,309522645611314291016176429,691534197451538212190534726467527252087601,2535609513438380717717438042930,309522645593277903078921012,3525793483219698919142050632501,24339961175909654795021939850646327,25475914766626949163754738743677753,23041728504950476403144989771961147,29856974740725743986936139547644732,30830530399284500837764638853993277,36749967911737675617088,2505862680440595813831941985089,4159629665732441675994727584578,99062551363,24989077542822864908519858592584516,70456386216624323759461067773664432968,3729389543346770772,12668048426877066778803791426650396227649049451,2050262054748691116086126285677,93547345568133886388993513140890470784332994352017,16795746760967597517120804152611737,82218700659293057016104913015456489861574372004772,93546631868054978460532993306743048333730423673784,23041728506159402222755218484401098,619653682759182477330985318658048734106404527755138015,8544917890190866764123868937946390277276339581549675158651702615176434472625362067423218830840807,5076202979760626507784751314126119091533037722082019513335,41584254813193302805164153445279050389828839905572084326732799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10599432812288604380995279297753743890476942664568116783547629619382101397135596055896757255602930505378825928619412710409488126497891574210926311326367450410235408992476556822501583122392037741910017055795065425700437131347700549649061945965585163395613821408962245266442325643116595665075881562184271149475577209417327932341147248567530856838193130421873641643480349206980583916540808989517747307198543893443869006869367346141845424092682945784569864924122793384820479300339164487857563484468038967156141447199519120991548909479192332242847980929270239556355748201016206512310801629137837343234234561102346070537988887937178851892154524575197512927246882165678600812740282302015917123384289104386685619152754789984961902749058972074079370187347929207272036728095989897004920300365660998134761979818840089177041900002702917480438483207933900527614108241492705831740512518495109505681589086428117634344870875681923391526069044439176431293563555135768949258200859862904668266616175471254215008866176328116928845369624413587857700006367738038137106342417481440922945827117532047869206439739586627376948047874091363474886655473863662642761685462675134033034675444002399706227159802360018518418815834488461582782579515217545363753318260202218737874709314625964798574077336463137337169995096772017489335124182183293542561546719875657814669348811043404055934113421653717207515496600973280412343056542490777411359122936121960071056450915519952335622406202781347905593032310855725904459833362301641850472396561086281460621351231687968606127279739473668314645745804500338114235033876331249909507130288965261629553026281915515434858433845583674191989803306787904926916099432049858226005205701565564656104296625176600400393076122079485376997041488021919239474712122112215915074178372632495516157390599232207397648070804689168862165207458606907653344819778524989329990487810484333267756721932313384885298101597613555979482652712105479668846444433147658810904332475709222563412971819890618525649184695166969493587508655294522265176532207172496099927469732822019789702034169684459104180627503226519484564696355030198085919894467336801005944037152423547827099652478653469969431332593406927350029175205600689953002456499690668733369214981656947035309466332273223574025433044131451076127394032435862427955856877641241841582550463727215291219836822338065038760613342186097760112186482233625311251435548727607625293903988706506019952061817779587551580251813674767354681709786151023202802010455748651479658686247450804479932449047785152389409292694560300383226849398101800859227550775853756763003051008634549589374921721966436653131929165922083236850607505400167001658964210199383380473650493897202603176891076578214532340216886948795269990789086678649172157643207267577929893861452912060142085442974723579126064568363550503519220241904713487384771252287964997405075482113696577757911757501037223071841238202832522533586489534729569010957606691392553473005612083547593089757348420350889401466199766552883425636918548029925664697366198744177183037895079483601195453603197775119265516046288698557011644396165024862488634194668854186946954505777425150265804605347828917040270408734047119944559675781063866574877984247432860162073181377183179622201)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111946929183,372358007887384040822150177,2535602259293131199580342621218,115170382892,461828554846790351815906351,3367340786149004507199608329264,3050356800613450082208637424690,59818018515166774244110451217749120054,30992789678531565930422283925427281,3783298311641415349487571768402,23041411585044945912668983036089427,30992789678531565876414272769594625,30992789678531565930457468298040578,116242421018,1938453072505124126963317885601132298507552,4169522296563628091306930738507,30506011840789780536677421177148751,93545338348607554632401381772044118536687166330316,479948568225676996370372046,301058541254246842370397649,297423793991242607867565523,24989077512599129068293976579413460,479958604479581744309409238,400169500385016218778801623,70457359891139638563532955323616925146,110873777627,115168024028,696982703006230821012279327862065770960349,24339961175909507221069350174234078,30830520495764186410572067213317600,116242683361,3773381483992360453135567295970,504130922225378620865123812,25475914766627096899847914417198565,25475964356764217491943257934304742,1938453072505124126963317885607733932201447,30830530399284500837764636974945771,84567102957,73112570400034631188710815710216787439,308312981777792938081490416,73112570400034631188710822307286554097,461828407164757958756636150,1257893376615039338133994247675,30506011848043778176258149627237884,3783299521304960605267365434878,114097165823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 52687958017793166449512466442592597088230626511661388019127013354639556231415294819630512117425602873809240213570636990342124246299060734532336999018230446306253814780964550753174344436132583175795259601181431330903425432702817402161595656154530705779817170927461639342251079137360837504304721168932763040207105993867940001308731937388976288640953418252036052371713223516495080149322972876620350190052613348490684970449421670714623126542348453127840988960003139479398751582560280901222970569490060064491341528744013864366414470186503069355969657611595203771643028336602767017246537164177849344957985714687633656336092379968387131282225751198989120860785327763093639329696571936138731059034575984271444626261222021865073030642362253858549220735028430836071050162422844788740686866623147393267818270038386517951916168679826473113682173377803756500580116872194101534306683863585320506818988204879906083306881427967706799727536634756949627954391058761297124447311043277254222785649440265823582723102937261634885178373702016808806251354435337741302029865272051776657112566153968211441129140601823498940630015377820721161669143420072173375213391091267756118592792719853235860079951399920043380640915578416898450990049998914818197811769843363925180411431495938453546865585839084415201309392605349771396900537479654425893892613243592520070285810484844611347750503810713817234965790295461838003563940212962119551195095794380301494547093805928236228475708032121623337527457255500102097710643194991397470972838471208922269096732797560043006166469960091472679188335325772097363825323930784609127453123389439958835229734342326167572859348637504519344430622431029354411493757080601571235750339871546673943503150137103487445368285376900243954952913114285520406560961683927626347776917758863012405665547603919374546279818688884471503970156262169497067407429714471358429966221523809041337849616692312334187519088545910748822723999188509689856811426211241034911663929649336884652073684623119944578159331709002232541344471915107025527705121861012650513561504487322985762040575580385304392395169333657374054452776753784913858514606065710074118208320287074619010936514044102689517740167423272247370491818644156065709499121220908062991984479416256508566135464580303413438148659483207906274107530235957730672646798393482255735235002651375957255269245673729257480633585171776794897070760162568375485917063502069653063222163476013499577054975037441458780259826426763420206191221452630180710704788824184351614454057954283702341549551744852823945543426384534179433498037323949984753082598616042157113128997414480134553637450668000933647239579276259069239961261051156843214016808778887972541872290954170244895294116775798832206506357458708945554093281760502150295553352148302498976211885628856004326803933107407836682768498726961045449730358757830381940687087347753209476095510278677128144870817018681278051624777779259766331550835254101732002100422398705917207963153599336944976403912)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3733780710070000138491606799872,115168155137,3119720129029576518541408605699,4129879201086446822857483097606,296214868171627981108876807,3723877189608053071699988223497,27585315141253940271372237661836811,101209380364,2773151319101256880726643185165,3723878398533908688737902827027,116242880020,25475914766626949163759140548285973,309522055369566930322855450,3763492480676610742045980366363,3060299007143878265344639768093,82955507231,84566513185,102283253282,2436495720376259463445486868003,115169990180,84567299622,3119749143249625618192473396775,379621450313938518376617512,696981374102783336583550534367036677166633,23041728506161468258095874416711210,85080734083956028483959120700346537517,77103986340849304360926141043612718640,3367345621852282965716307154481,124241644672736649911964044204494490398138194073138,3763492480381408725488492254774,3723878398829110705295390938680,3109780340941191465814249510457,111947454010,162184964378319173067663356096038966843,309521760167611944681117245,3763492480381408776077034001982,301050571450086497807177279,36749337333016075900482,2476177510334501825987165656644,114094020165,113020540486,110873253447,241814238730091270764697160,109799773769,2080014525801965717620751525415156205393483,2268127411667032521142139197005,461828554846790343225611854,249922448552422044946299815446302037586,372366714822651027402135130,2466199027616526871086307972700,116241765981,5397335743342004957008384139956039195459458654,356648170878889568489379425,67797605706496000835523644320311875170,2981099858849717077200127792739,51428221658716224063435593376736994309189821897337544159696488,3819512132756870761,34831632655246777521771,28272842544916648371861353944407377294565076662533669454390596646139762287,3050424501049698372594478257778,51428123564037292489865955456327609009926638859947932149782133,696981373615926283982748220930853237167735,111949289080,2416744296976998214634350712441,3733767407458171298338078070405,285340734711801393967175303,189424401348636873194902144500269454992,691534197289090745499707799550777822418582,680645824944624516937202231289189549872799,301057360662648111433389728,3733733552221550857218802980514,489630011036498777707058853,3723878399124258614864468776619,32470161148251430590125,454574999821002989960435375,379620269776376397172643505,37192743583977506772659,275668146031837441188992693,3783299521304906568672933287606,696981374102783361978372380764608531011256,116241962681,3723878398533872701733869459130,114096772804,23909826915584906827462,29856974733472189105270564448540361,33649779844097590302411,85080409535713575534448343484636206796,35420667275173707650766,36601258895891119216336,23909718829193849738962,34684040540910610683605,33059484033738884519639,288967363785980987213879001,23909772878986988361438,32321614270791040505568,696981373615698460698393135481845781010146,3763492480381300700669818607331,256314707179050564649096932,2436525943521749829172438079205,4120019207563023184390914053862,303476393019612087007188711,2436488466673677744489534002920,37191554706249824999146,34240472037204135483116,3793203037191682791817545258735,3773395996563116707419159271152,3763492480676610709047746139889,32026394321216353146611,37486702611429177890549,470287197922664710911760119,3763492480381246595901639005944,459410703171527897864083194,1709719522235779965238426202625865474348795,680637185043761743939122031412482794526460,30506011840789780536690616122513149,304684728561435151883966206,33060384698677232178944,2416724951802412891149093476097,231612230542183924230800944108885298813089872169017193814829439746507311322885,51428246145719072950240238388869410322151530483472550524786439,51428246148714055180540591193998311465595373461502470288480008,51428246196610387731380199390511002247735542745112138648819465,51427902824808628165432793929328116269338219301631000017540874,51428246196610387731178749570594396470848383899152784140179211,51428246196610387552772787982349411338562637717965892092335884,51428246193615405322472435177220510195118794739935972328642317,51427902914614251363368162907486428525861664142372603201754894,6277847121326288386620976866414575848334910450213252929295,6277865080258407908756035753293800266020655982312341018384,6277790239317188058546674649449965322420714686404697167633,51427902869707785519728871077232609389180361866346813359298322,51427510547859457323588226382296378173743393488693902395741971,51427927416582145507397251600524288565160488586590332820821780,51428123576011376341171121468943763804735991785197972321900309,51427510505950166497885054192489165790187212904415721015383830,51427902869707785519690756793438054068709075200422709701285655,51428221667694593104917074722198394177065084642168973707450140,421299188604413393664459529872168939634900575466810469280518674205,6277823170968831047314963660977342710358559992740872361760,391706724409732243803739937,51428123567027525731896570833684466854957563518076231968266019,3763492480381408751883483223845,188758245818256041771140290495912908583,30108185147923100735272,32174472685761461819177,27451601799733551109930,34535655966783267247915,27451890065298370402092,34535655962384952006445,31583672463447323907886,29517529023204852635439,25385530408289024743216,36750039967126250624817,51428221709596941173422059564286691094665456676663572013946674,340930363327552033328273203,442485446296811935570007860,442483380261475680100226869,336094070185619924984600374,336094070185633119124133687,319167042423459685991585592,324003335781555780356020025,355439244338615427194230586,355439244482743809678219067,355439244482743809409619772,423142632894712303955416893,285340291935918021595535166,309522350535479910311270207,406213243949297436000261952,372364058473490014717515585,379621450313938522672109378,308303240906033340366493507,279289906697023172663088964,2971186666981249111185874327365,1267801729533547841065361479494,3763491271455336935668464654151,3723878398533908715125376587592,3763492480381408787059264886601,3723878398533908730530352502602,3109856503562975099229216085835,35049271596843900279592537636476748,84415795567524424396280674722102875981,493256788495342665231177550,493257378863210619048630095,4159609109565641063085958895440,483583611051007752809289553,4278463442890525758129441544018,493257379079431785848837971,4278463445251997265129083443028,4278468280955347790035913348949,3961560468077506571460467693398,4090253029095270880087980480344,4090272371908672979719595071322,4090301392622498481251604567900,4209114615680069486109910996830,4209143638755366494641562392416,115167762273,115168221026,4248692427096181505826641581924,113023031141,116242487142,475112864947218479671547752,475123491568991181428037482,106577565547,106579531628,484794307758040261008234350,109798791023,109798987632,6277802213400281116595871737224932052673729997130016659313,6277802213400281116595871737224932052673675942939371935602,6277802213400281116595871737224932052673675912153046357875,6277802213400281116595871737224932053706765679656261031796,6277802213400281116595871737224932052673675736229037315957,6277802213400281116595871737224932052673675929745232402294,6277802213400281116595871737224932052673675934143278913399,6277802213400281116595871737224934472443848624452668921720,6277802213400281116595871737224932052673675736229037184889,6277802213400281116595871737224932052673675916551092868986,51427755732175102907153381271346643377921195349670944450746235,51427755732178026401066217510425221178234299268067681541461885,51428246178643781390015915359549559402869293677294220737943422,51427755732175102907153381271346643375502753270516139319367551,6277802213400281116595871737224932052673675747226302191488,51427755750139150773044348923689405929901059438155652807432065,51427902899642627430911643089815477733612163079700065285478274,51428099059071858264685512958234952973187666278325296972601219,51428197138786473681572447892444690592975417877637912816162692,6277802213400281116595871737224932052673675736229037741957,6277802213400281116595871737224932052673675736229037873030,30255578934535570724743,34682797512225863112584,4863988760683452299,4863988756925355918,766318296317640132251988947026012013279628964576794513,766318296317640132251583189892797080678531023297222548,766318296317640132251988947023593571200474159445874583,309522645737428285192542105,37783417951811477477275,454574852247070182097590173,2505885652097600298778958632862,295011403236843491831715743,51427657598579671823775084040616110120258540890373635744110496,51426750328292212436240739975796363215207685026040527495534500,305893801810869576514279334,291385954105665107338074023,6277790239317188058546674649449965324044100262067594237867,285340734711818994744170412,51427216218910353339549907648426209810388868411448327910365102,308303093296032159240263602,2060145022143449308805405611955,2476148492572930182314990344116,3819512132756707254,231611788749521431574341218038667096622747060966757236433805451687384422193082,15543241089076526839348606557471102815499835880226537951028127567346599385677109303229,2416739461273719756116578146238,4576066273292425152,308312981777792936201656257,34240327906621554661315,28272707685935907606855826138054576371171729153931220730416691983619200964,256319725251937743998359494,421295371758705464651053466388158823379696114952426315940187510727,51427927428554767098817969894693859847058025264827211563046857,167502525477800362327216208234809530316,3451258266059571739238980553620754143356621780601326043741287729240014,460619628919076135833966543,302267467019820483630143441,302267467019816075650635731,696973397598874853089400212283006481110997,664272391165903886098524722651838063974359,85080896283773049742458534008039086040,27156778182317086840794,2773168248785530329362929948635,2436525944407211570107343935452,303476393019605481078003677,2416739461273719729718365951966,34978377824552296486879,51428123567030448913577194227765859356908742265302435881195489,94767060962,411048357058066173695498212,160190797717480926928280161294508759016,3486308759976618446889656784873,373576969906822835255121899,2535592580064181918812093323244,277153449070441320806481346283101100015,91546621936,1557302272904089941304692975750123599894513,77103986340849304360926145442464536562,3060335275214119078536250464243,1257869190129599562512445380596,10304612958346393861710747389564919,84415389364680805606876328701983332345,279811905220486822755186768686405523451,2387036148572477422148150040572,696978715322273223973710376501422668945406,28883300214535773545715035251447807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 91108355623575855959576239636489620581041182714197544042676747442830993600597216575479997966642326211504900066569248118903748948644202546636835604314298777401406341812633718885660244906761226664991373571770900133195837159706788125127842575825465352854485425739435632455721574180990612704456595017529892525482649780682332959304403946192028846240090825562888771019868096239097712876152805331964802490162815434119585242651904339849571309031595289364028374353818183978286188345555957237787045316002061760107621555521715377015089629343142629448372646439364610828567399562655871930656868794493053055926358751916975946519071050400239945523452917942827060469814285549882997780612431425916499676085775783139700389097974866177111254441235162525285162811205644048625300626243330589972612621583278244491471313313110557613421394910640312161660350243749956117141530216970545479347386814458254682354232224930198220042087290559284471451279889270743822806363105628698958517261015919360367344422130603098992454310338924155287432281909392153345870800774897842716555870341541615654224001124931501111008820165504199314480045392162684909523281552106798157718633652971146180160890432559904239741910128459738341089488571071190902007096917619701070189820931938605723705053147729583013514325257655156297822679498288119249911478646873912477434722894332051057669280813521226478706689924700710490481275736333257972308549630480702518727104324820954004392043498466971100144799313275859857977421774161840444440909372893252176183728480271466507403052888596092401931544203814432126217515741973236581049013420079258168463546755482830320354593244402077197216790019801808210809742913406011359179419009005088658476330052931837850465811897596966713187067760164496639443869643906053587322594370937247284868310006828937383416545760361127959544833846750262680911825922953997302141238668125848270222139528540632736368691618372677715138300323161021668963028552909984374097042576051977435259786286075785614726769780294412548210175201543240353870607627037725617192482305930420582266418129929808875197720360550586603427389223230445643909136647785486677794353151798927763183517280655998825129124511053500441023386493171879545297951325768610916218935803043087101120769566116088776046022018372074886703520107076089905568998819142155530838466220096098941996050147253787148700897153632573174012435256092426250133947897200894509198954725129731543075977822251090967265689523701943971152634471334920626786163361247104257019699786038421716818497444437131543597921872922417267737185981105988607658849777651945647659432610536339006827587310256683594716348222670497608367344657357500875997072437063545977619959824929911431026496005112160201516946332610430292036754094948873014091125936254804841141427571344567634386281181778135517121415837040700056169642460633594169640562758043937250242475058850030313760512309866154754372924957605556076838901514895694186706397830492857941710813472949995415898066392246183640336928599298518962130199772916214679019688854226601818774881710904222375893852929270445473574162766299239794585576304319186820216465097488069274800925591940821041269488935737143706481537396195844712031088235650146615631327477971565918062845481013935967581673875561889622531172453621303915326475597537014334602652312482903697442620095784926307652761623099090762662310656346516239898898348207820903747829037299810699070387921313353207209717379063218677528620639457551519925029289463679302098222100245690855647744689429075119111955591242191287246460194179242189518324330033251453986694644800559255354770009781576712500147110528673761755269895765997575622256201391108215658401528397409517190339853719646252395515342748188019711869359579089305111537878092241593858294590586509603936390259430831123434352360438833036732712372251203924376233566667726763121469982270448154194433485092748299266113432554116617550559966272006650661570293759678503623440440246969523479632932665545826984264688464505379311832889645743460640204688635039003266458901681219896699838569261993980048625081297857347624863060269440982352197322886494127503676235085858034569546)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51427510547859457457392697573480117022957703124584071431624704,277153449228916991009379161167478528002,291384330143556117121472520,2416745504574418062178744145929,304682365432396758633715722,10385851615280202687426567234557965,3763492480381300674281539541008,10385831797359241744817104956594196,279289906678997778231400470,299846662153940440689711127,299849025048558531348535320,51427510547860553449816224559485030937367930700958644345149465,36601637270827585771547,37191933081186291554333,23041728506159402222755218484008990,3921925832277013384419533461536,82955900961,3060299007143878265346250643490,61149356139072222536005628373580257315,82955769894,339717010757789053105084455,27585225980556892053241344731945000,27451601799733551274025,10304672454427731070294098092791850,305890702469599640033040427,9898816217095866442381053704083502,309522645737421678457886767,95841589296,3060328028448395935792596391985,307100218566825491315857460,270822406859797336212019253,3109858921414632362678089488438,3050424501049698372588841572410,22717170333585195676965467746670651,3724005335744968292979558848572,3724005349912121789189585639485,1125473186273193690495435806302118689965776031868655681,309522645611320897482627140,309518217924320449979717701,2069121502376488532258625379062502541662280,6277799224264503380470648893601358654061282930286155700298,4107742508908419147,2436553755900015493231129434188,2535609509748563506628075198541,421295371660634732424833419653751077227907415785901707650881984590,231610242596568551149631612721104567922334108218982329017814838894425005267028,295011108088942715088803925,51427510547859456386935147978441744912381061463472446505392214,421297581519261531353342169604398102192921636650473456920279029847,291381968834106118040459353,421296977813960450527601717223143781329453650141541489932678633564,37045314008291889780830,2297896001934901052658784933983,295012731672674566862411872,29856974723800044570495395249559649,32911838036754411624546,2416724951802412882353000192099,295010370201160965587343460,1393966071032226643761998914712220319422571,309522645467177112707242092,309522645467177110828193901,2416724951802412899960487549038,37487080986365644445808,27452052210267646138485,24096770406033785638477357816879226,421297581323069177414336250780006938438278693193489756985593600124,766338027080398609422811232671252865924793198154520702,34831632655242214119552,421298585732918590192503098379371180933374112705713949923366836359,51427657640483846769326732511352131928500947586827600507869323,2357267556533577324573147830412,2535592586705766480249178593422,309522645467170511610943631,696981374102832883207163850541287111137426,309522645611320888086075539,303468423089315756156590228,3109856503562993133419739551893,28272990836142251483277249357240337759101074425806205042586356595685759129,2535592586705766427472620460186,168822178809387606603971444087015479452,309522645683378489909811358,28272734691964135431825053281826017496593665754089988666667383561152534687,37192905966481298561187,33101942368427631102561061720889508,10385811996363685016678019982039206,85080734113695610434880810926968805545,58490900147502390790198005455315540140,3451291179163898677754566983465832719047843577029912278034420860360879,2416720116099134423836301367472,285340291485461300493064369,2268172147088005049414071228597,24015403004543931401038843736168630,362693684952231313743911096,30992789678531565876414268742539449,3451264848679789750538287545660211272912960431706382405955582283913405,29856974740725743986936139279145150,2357324384901914691888170342592,123626479682905264308842688850356738242,3050424501049752422387882268867,31288488311733822855365,421300393660803059049067923309510502359795686165982762786048350411,304684728399065841694841037,3109856503120091105275994413262,51427927431542441374916764214619279735623921374763034242095312,2693894148418124077380078541011,380830377250577804051323093,2270449032992933821782380903406934020233438,2297896001934901068053290817759,2297896001934774965064701188320,2287990063768852693607158782177,35421784130496021436643,4209143638755366494642367699172,34481304692310739782954165007096037,28883300220580402643788181124978918,229723062631075845329590503,301050571432054504695732456,36602375944750834129130,34093618750726335109356,421297581543766495692422398397585409199417108853890241127807097070,309522645232919560387008752,102820190449,461828407020607583086942450,3763492480676610735434146158835,3050424501049698372593137064181,24988522910625383073479552463050998,51428123608934622788671293103544807070970853223778179870005499,51427510547859457189783755191112639324529083852803733359859964,4050661917871631396599383660798,3050424501049698372587767830783,18243686561005654557808087485114705637470836996,6277787238488460554360276015510373975797196207318564215055,85080734083981415483268999769270229265,3423140386208717075,24989127097901136785827552086333716,73112408130840983329384587631895943446,309521759915285021760067864,188758245887610907264672341348112570651,3763488853161210035830299433245,421299991901754110734788601081369105286194779342251147936910448927,73112570400034631188710815706995169569,51428123599958080668837965783711139788792289062260427038562595,31288920883831541242149,2228550809323755527721458407718,51428246196610387731178749570594396464803459653174458913823016,23204334450932379557535878146890026,24340010752750362402902629859858732,23203690676168195185877944975694126,421300393857010386803946565997359772819979405792706831307716860212,28272990826268621488414851898887996501794277215439673668976014048313645366,2535609513438380730910772795703,1388519555424790034576254974817088903715130,3451292827280049097917650440922149217961682521496339873234034626042172,696982703330798934589699265315005591984445,421299991828203307527664380942229457380885439425933007689773685055,32617663014660034664768,67798741600669224645452894423341996354,24339485792427016597706669793253700,2297837972757563686720450599238,2227012519653604516969650643044061765900615,6277847120961492796663412933065334568830928552698425284940,93547479203727314449488581177599095229110697793874,309521760167585557207357779,51428123617914088848432360632988246683179696096544229414050134,51427902914614251497172634098670167375075973778262772237637975,35273525729731649313112,85080409446566169586263853060223277403,224883226723241147033622877,295009779797257610433042783,24989127097901136677734560738089312,3451269787403884335240650467194985694109112487539991015517229665392997,577178715886279451109385750502753301633383,3773352469772257303688146196840,83086161844304760256977487909752543596,85080896432393560500852723380489984365,309522645683402684265077102,631635859755516942799583184777927449516401,305893801954896804196718963,32617194543530491058548,28558900518836120726619945607928181,3060335274918953139165031373174,309522350427382521722149239,51426750328292212436213512733657915156917105557106863568755065,6277679483434107963404969816120347343640202672802567690618,2535609513438380704522493204859,20528215254729396253992505972136317,305895130138592277502957950,2535609513438380717724418382207,421299991828203309355433479193864898522469770921546742020153678208,2535602259293131206177143953793,309521760131583148199025027,3050406367162404153156858976645,671437375683057604647930438034640251926948766224063353494144981387,3050387024349290319090063022476,3050387024349290319090063153550,262368634679266714182949263,229721881895320141384096144,23041778062448813709110373809428881,23041728506159402168703226862934419,1938474340153056681988588876679491552418197,3819512132757789078,479958309151519384916859288,2535592584787124941598610725274,3451258265255857517822946829014609816578343954276668100625024362650012,302264220284781517201021341,238184952586128548187150750,421300193161385380657452704018855967057636172331510691810361383329,2535573241236087292592080787874,479174071467806077403963278084087413873061,421299188653489168836407017609753818262159304714101185388570122664,6277847120231277195882726208918889009711330603546602543530,34979170576848733149611,3451282949230508771072275320628590156307075445910404390904241713486252,2228552017807249618943145875885,31288416254140858669486,6277847116211657076828375510149641933939554035539656481200,6277847121327760235804079887541917205740905242072647637425,302267762492004611255802290,35049241881443712377145271124761011,51428246193615405456276906368404249044333104375826141364525492,281713809660911340265544117,4413800345921788346,6277769279556430251541559841226524524984028341662878439867,170161387176995477069626962895728023999,282916093842033505268505024,36158428903343928515010,295010370201167567222086083,696981373615926269470767868599715203160518,421299188604413389279954617879460185023846077317961410312721045961,309521760131528181208062410,357850307612056555664677324,3723878398533872664338930375118,309522350535468915194993103,37783490022612004641233,204721720151024572722688134050308823508,67797524626382444011397843746247809494,3367337155682124784364033808856,421300192867146232790957481514078213205877250765095962639464831450,459410703171492704633395676,51428221679674157765768193209084066225698503125799382071810526,231612230326478019807130340198306536402697396894662469986485649166647334181345,3060328026086870378996598184418,51427927404602946400361427427613221910379822007808900831025643,3060342537476944929570284116460,24989127097901136785827550743796205,279812635515955342659878830847399074287,28272977344644560194131688996705139250548930126904942614148674207503260159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2876478091510655647836259571487500880169373463192597127660649475685776268177600332529357938395456698761789243102213740028505952821032570760984087942809367117800382367467561718106847671183274153334666569873306466227939479161054404175905787982605174216933843546924632524323315518117803366010897394528096829332345899861495857960192010814913404637349139330769042510407431843467658249523121952371074658311393224535474397662352979186012591012476119052558547155882714578004328567059355189261763702331090473295270660942333671083563172442417222968163707926653414732986330593324912373794948744877648647358468922918416548992457074125208357387119886952631373750253944377414632912491304156352637357814924123280106912728044391156401880768265878945425251520628519744985701462372874279856329088015858836153452467494293314307674806420786879416839402866631559805541888499373885143422985231017222952016448493235095440838826283979696223173131610723168036708107678493850906554746727616942593403631639434541605385234236051550749318384970636746108077827306613391809599227569639327193675001017647816537448640884849839509342535284754816123150559920406298829104206034747915514651015215357768419482795514878531540842062641777013004331243251153428183763540760842258203361558377860118559329092185567222588419499365201485866492805681820302359864700907696445244835902919477546593033477115127452687263605851399217428389739430424393294029517368665457572276612990574368009304617144006098505552987506146343182735208365331097854391229788663776310693176983420672485607315967427163488822278323648718264989824354138632617626776365202595380706746267283279616769371123780777708653782211029089513569011901891496528214106263737594053307812499242190747964919110575351810257218892550362469996569656186375359631462490751974802162732515004910846021500356234668375918962906952658518192842578948207257363826801468866788776443951645639403624359127110323261297329663605712758477833015882966324856063320978072160531718861912317631528926605199655307925122565216272992265527889204423012892916308400038855944043119158125022823929342407239506132994323585262085764967492862475115986770244974273420340617452805794365572816304885366164203710513583622909499796499547642851163519101304156624996916662283256776984406020792969288296916493120611063943584566638873357168652794951866123405735070889164595867238783107188608378533119907832330802050105130218414196481404616969412334237355020139930823534086508464839782797637956821008687465517034881222949110506144688065583815976167376386463689601647025635525384542833826392625420390639818367615125107374613264029538029034198423140850694331221972613418212108319660433279619560949777915272147079890537437392801830286722359206907226061985205363466355530794145844996584790333326116350303978057438170390491297978620143379599097420913667704725633829176420194234299097167785245911039816124807252415057132359678119093945499810684892499766266253257515873923965160433883533966608727956134079619848359805719673280072943218685262996301428422945676756102878508092098162456122588962474697306297789415353451310631389886841300652754370913617659959923055123480689167538826299955238204788066807793291590991042413369533014953929337261201694901108943409779839019623795876211196898888125535564618112866742395392103927609678642721286341272749980516088363981004250357179990552820414624380786068109813158131511686567524712027192285190013631474007876480044873428019136160827097618054964233751169450813466162828798785363474914598331887490422784158521832521927331157401715065684607939246009639014455878912166085399837193028398629452091647889152032772197449750544426544138637552177223750926414866063022889950484233505969334124825066343047713515323374175938332442957062244587137473608518162969323400009455270386766)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451274723917556313824918404757956018377216797898956928837637755017731,34978125583382422362659,28272977366041945104747062902182701269246766154149693196286053384927484454,28272802098411816833569907409507682928101946524572224658402711437330258558,27585225986602111447124855753579136,4169522301286625155102569798283,3451274722511411929387899220755027549263521116445996772919485125794451,478752777568851908727478936,6277862073949227686875888011128798588259288318496002710259,162184964348604985494857252019271506676,33832128924828120125821589575047925,33059375901157869918970,33060384775652712028925,275656338476170452218157823,2535602256193681858646504381184,2060175245436675758910058470145,2268149173217337386396398689027,304677201370982397509278468,243021246520722781740604166,20771713119577005320567209178241803,2535573237250959996159244409612,4090301392622498481252409875213,3109856503120181183866148920078,2535573237251068084749592992528,2535573237251068084747713944337,1822468997524277513190264511251,2297839182273679124903813585684,2297850062753755709945628728085,3208861485036234814373688154903,253908023169185270478725872963636599577,12489468219446551586240681779738439122672032544,23123185018779166221138430469643048,2535609505025548419637296732972,3723878398533818590357076351790,2535534551182010439466272463665,51428270671624902010660657457205545548098619591176652638821176,2535534551182010454859166817081,2535534551182010439466004028218,299847400960540079474613066,20284826335851861729320266833140555,85080734083975374691255843334925359948,51428246196610387552772787982349411334935860259122004568218445,35273525725333334072142,15416473566350498960768513977293648,25475914764209097524518883861437267,27585225980556892053241351174396756,3050430544645670673623737473878,5709682301696517132684382637595283649372756828,44580974239657982955517181155106943727341463542630,35422018535405181606760,3050406367162404153155515980649,37635663597914204380017,3060260317385525874907511397234,39881383658228796870685496806610443123,3060255481682175350000681491316,51427731248169064108950321493906762658877993666157675978070907,6277799224630012594274565806891129076549989612752570063741,29518339688731844582270,35421856179289668885375,37783417958408547638144,37783526058003408853889,51427436946162743121350309243916473595778535209659726485166979,309522645467177113512549252,47815762257045511871365,459410703171512495842433926,302264220284781502705277831,297430878387744801109089160,459410555597586292834474889,372357417537512892522470282,2535609513881102575493447621515,459410703171527889005484942,51428123573012374044715030277016437567637332883655013896199055,513811036672437910421019536,279289021235282238562311057,51428123599950772223998232865346756404263861501953162528332694,454574999820965605759785879,251485055405562098671164312,305891440501511969968036761,2971186666095715317053902723994,1267801730861713414372449491867,3050430545678850488933465332636,4209143639198070324804252408733,421300192769030595561421228983591745508207960019797100228408417182,3525793483957514632296224037791,51428270716530270746893611541558099368861906983042734016076704,3050430545678742395942117088161,4129922732009214690340228733858,3783298311641415384663353432995,3451282951440342919855129045777617548377541552755661024509260285254564,4090256657200985375872209492903,23122858178429835316226752189701032,10304612958345950833597208045689769,23041778053986333224013949181926314,33831970449157917228006705197620139,170161873905238239389367442871516470188,23041778062452503310179474363816877,51428270710547248419070227720242983355026911026449252233943982,20608176124192823071773857920719791,10385831800987052239343518724266928,15091123008167146522075523541244849,10385792168770284373316627180755891,10385792185695245956060604315507637,10385792185695836269885367168310199,421300393709845909512085002640874105659738632727266846291225123768,25070296340730316931745904729922489,10142205168611741242949953351457722,85080896363065285472934564519535352763,84415795567515960144007297550290394044,83086648750910034172654521025814076349,85080734083947566003203784101304638398,277154422972770233947747054236986678207,236630168396478300087043061359214992320,70456386216586847059251190246918003649,59819560017913150879960194246011722692,58492928645972421558100986094248958917,204721720151024572722417918072666594246,249922448552422045979533735536020298695,1393956763190456577578779753760967287249864,1897368297006196278245146693728273236896602628621103899054612998343436683649129417,305890702577699229794442186,658865096222756300276205136945853451869132,299849172784728667197676493,2416744297419774144188359547854,28272977344648978832385707080787187068180316591771858938940403900126501840,372373503224470152516606929,28272667280571502609170370239451001129132030133796412121848143434505526262,1393966069733677060153206421525444180876287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3530587575372233717463459394580189747963068591144658631440237774300725730344798514974431525752766990282261571526659961125628153199308143465885956013479282821652443760627829489233379040842794545904801678145951671459679832702613365803064572588321266861172247477510620754146239326178735603851596935774364066029403249407215443640173008363642448111472032450257447432919652351973743170616540946018291694364537629144122664938465723510434608646271486032852905799793116611809141252032009485336730877459265486120412619238825607231962980595186304434587286278502743603820766774364305518382634092192387916192554378686654916264112311495606670328052399744473165633002615841273764116600493316902651774702254932303790766900155526553416270197707342380666795633478857527609844640635194327565708298042701127002787332478218555131305809818866337048072722429617747370463022283136832735022624706279768242764507930874603007729982341709371304060432372515786428828847916365747319226183094038886152154680709412309882363866230394364194139133428938602495773154383290435742369527156411672996434521165962322585553047943461612154954858709254298695997730600080401237406582921290066416282163298201848595936362385028219208451255983063541334284722853610866966727464648340115365655361525038545676108153789711954303632015614902626626245603066771678741621531242123119222160883340639527240478558135035096697559035273859474036409336961944749529110191341871102679317339254507653925897578569834447227346118474020346475484513677396363653342513452924922740814638393706896129663781723664662342829456179355894000039134587641802827208055872540575314405163999011703587058988323345783636273587138340553364512026886204173222724600721542292715502656023187977261576846761099409312908349555895039227554018296095290255211560969015923279475982787342689866326503533656201260935836265088286573314354294006894120082276922954606467954844556304437196065188018384464658592038972131484845641345690900108518478186403979363608088813239006491678143113029193698776256541183719016624233954700804682292113820009676605626735794134537252348881060652558637912629194828384579696478817257681833366776643190051336243725718859595090241316624400826656649479302065717076408574593256367765365074921001035243511588041273091520522825738332186594609505012326129844408748292346903299877250937959970826741489373492172021357016624807179920834173849646964570018292455549628682698982348559399579587050105219787090664813232806526990870561926862529132259114693164801636007366037866717583977213818205643354379079703214775133392882836439598395576001507752266243436305402463718120720077600302957566355090891923991503066784042665978059272845544156150337800939294226669947689697580123915229029223041302247751429046294115118320734039406785385011002462667398115827148206213034424699806512010440061764599729346475921391117431650688972445984799586977033856942568875175187312447170386606900138679689722097371752909693058186100526164925934620606815741135858478685131475640377754010710489515416667630657702073585542056438678020604114407056423228538785325318176863741974565696563802346744712684144868497183814248229135429458472722285516255550820760485229914598186474901273768924168255148598191343008966064698430445340633619887226422441361786753092117734623882964402731442631254433891475846650450943591477238015878995395804)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1881890118967272017599482240031,281713808976379604833344547,461847149182795861154798629,631639182581701491216328069953291956657190,84415795537755828520043403888373799977,3451282947020380469954388052760904208270407917239551396441996165291050,51427633159473885881653455294207484700256750347668942566628395,2228535090779487476296339364908,37340497948865331534893,280504588657422124186737710,421299991877267112636317357426621760448873661807574276049671560242,51427534977982853444432450172859781613746458397897107067116595,430393531643407235837729845,19797890041790804217986280237177912,297424236695074984881855547,249915472354366362556273959669354404926,372367009952535204732902464,309521760131528175302450242,6277799219879061815399536284357053674208005183880849431619,421292759601591276426559734905168126304479210615380724302109645893,2525695110135119790055116446790,1238086333625308026694462643281,3783299521305050719057461845075,37340209683300512242773,455782891505944617787628631,307102578669209612637183065,2535609513438380704520614157402,766338758411036650036066536193597899155160425276283997,308309291618191715114622048,36602663981590121454690,696981374102704069735262414358925120707684,3763488852275622205095306239077,30911541116865416832086569659440230,23041778062448813961316353404705895,2495915633631286009389040671848,3050356800170584100455439965289,309522645611292308568743018,12489468219446551497001388614736044697053469804,421300393881485415935249526397091730701262740801532230262041517165,4169484819863274087598871452782,2387025266911683102404143881329,10304424795087642664599623622663287,24502408684908899866776931010026617,18199259295180862886298241711057086235334220924,309522645737445878182714494,3451282951440391968691902813982152544925849974858379696927219704568970,3367308141019678070733075487885,631635859755516942799583328910709858901134,37488252056408373107859,307102579966246305322245269,32322569069099636366486,290175847388020042164214936,24502408684908899884795727566806169,308312981777786339131890842,112906711133446840616482313857502608736099880803485,291385954105731089848114336,3773394791769709966293831425190,309522645665377289028508839,51428123614927875627955993245368567648732150816669628640959658,309521760077484977357626541,309521760077484977357626542,2535609513438380717723344641244,499305106455786810968022278,2535592584787088904016773520647,84416120086088964778120943507185507593,6277847114383843377086343007761772112564523132583832624454,51428123575998221711359767801990199548547632587493324543663431,3451282953449089046937084490475695344737601542896475634841825131797833,421300394028676834914873406085098919374747497822016653835101445464,51428221703620497164040608768734354119260986784970798831934844,2297839181240535336186712071549,10385851605610567035968202602880383,766338757518985062029273208649727811403169726377401737,51428123596963097501884534574727605381567966893499677215727038,127330231009120173604093139128538283133076750579210709943215012299598597123099742357069311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1063680919338843489132734293526003432711414392582624347652355144751744632424930513268490327263438853512136531055050912130325695372703630174285910313120513072555340507158940642941910253943758306558342508994316447125337207137894679364471677392965624763080971875667569722770154136772470053218734471580337746386240240165483303982251381256372850730801024414289470987923403458850581658017342643144732081732626000245938656104599727575881348687284903801955400306026141327864444303811494729861339485529304572479569646823484483435159843308217426233431473513819188978380769243054925541601808225900020550407785833052250954090698978610317077971361127204853518412441244729330385831147654169954113226768035003375609264285313200018394493351897335260918740543256993077183581810160965219420018035942379911618351886900372325779642765755065675791084290248967591527423857413227155965418361928213363508386540139593521598106598979217012240364133035851035802994887626345603515994757609512018065951760186927926670171952724089357325444136913478916738221148330454529387345333283591311930612027645259353426786747214566413721982380215093986785024741094836662022905848477810349174020347307273664205808868235206835925670494630588557259471397957875150323754767983834943622063664929329788192915887779058313320170292525273254117250566981638596234395481227193769507906655882352292915562100769511585587854861345095287766766753877907697506001868900594949421046370137229747374163491840751714510028737362593239467768234861930822016308802853905183164797560627570534203029980789922669821038501525500838377796341794410413544648225025383602730336727798533456964140093173079415105841999845119702199230179440583439783266126292075288754322082826483753203248242884370221230555685605384462914530871434941892336918922999556812392401064474003018058376133653812409114845413786182387803394266742375856606682987886330180557980898997157625929320962810874446281677499831849172583141266803942900317873805174231200414408220363185943067060695790602529014658922020884780134911992747841970056168043414388582938071175197748757156845425777378013651560068827458951227505888905372735606889196372086158301284958215155180757992960639889624070524821770952530441903546112014738850796558790008670744958310825460566560056651956898305896843349196533268549491818587910653694417644730463505614375428283902509381676138613624883227369713790472660421075041571376700084403957341155825416982222956026635054166618094196823544988458540427021226095809538002109725167417064227231703659696010412905545918585408217094530774417528480826884419863069223638384711187321764618828751027223636471874510512249408448109345446974476065465919367837829630315985372490444446047886832741446857220058172334789871587259216316089798954236267073044471846548019136498634767141399465801650067378775330164070897679909424942643136330182823216853299391411766858519216695215521628581192794186182354553029980189072521768594140515686522731984970022042548620948531743886055575878765768658585694130101570715988348276074845918290150841252193517241353130999830292454216384048156970091327546834)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766338759080059005991985230439669447334536503665008266,3451292827280318876986815383391767970363891874934090918840084754505362,279811905220486822755186775288039218836,61151384419650298246720488980674387609,82955968155,2525699947904541684425098731164,151133585647605209121988253,51428221709604614547656221237849430873103330521727306100481694,9817280530720710820997326048698020,380830377106427428381630136,168165597824301744315210542436638367432,309522645521213707139391177,309522350535468914121023183,3763488853161210035821708484304,373574017328762976316268241,168166896056856636431974375341049618134,3109856503267827200645590228695,2535592585820268684139981971160,20528027078147518160488147792011000,1633525522932239758802526739803105067900671,766340221518501846510338675312962878776866003787030290,93547479546852248908002658763006473169338884267853,9168649468946554667889694307884961,231612341010548934820812871390740143497515216319019168470114565172332369125297,421300393955093102247600302608710784293296263911639541741159620568,960744237887994462465027317721,6277847101595525628143805638351985508099666787708032098270,6277859074216938642900511562938135124464956339387392958451,169492229374480452295250998450501033980,93547479203751905248649180468975480341269469044735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16493464502348867720123048303119488170193931270483613865119547438017111173782235141778768024363427374157181912733401902213262021037879473508043098893063909662405117743580747792180288818924311365956203994436738609991343710043183013412132878156092858762734933242664953430729846063180657625544558649164352646834942896330231375752130190772000007937612740584869076381964840361479964739736566938909668859400695310157490904783672131353246661937899627544522892024979907011618398096234451402842311445398908680590944092731124515481208028273157994948676494913753456344788546723671862270143114083459630337022519846399178327719982598653017107268139308623963965008169581032302027539283142064965791836141354224343652552780190947835705806861795367425277827921409724294713936525500887676267160040030199475386215827054620293179642932254480921567499374046724443421292267926213249528922269749734419330832001577683408379884547784960529940502618834959430917480479240897880645333083929352207163731557553919219223020942166184977732577051502941507281366560841960868041966487545647220672901412376734863042172792543047302675277586906361106063071762103630443944783830318844299188874366078736312374165323179996784162355213902373460800747521918473061780183578261489260397117069139299927386485059053644581256158013636215529757625342137482682862681952697368858605912218088906597106351179756579335116366200077605503601884579566011197822505721377008756194831665300190587437987018146043351884443728513712298956969683513593190876054948684298757964382230717984387948247186063842205750116345295708281171965071283377058775869712369127631061845872292691881594700588364008741577080847193927891761405979441881098794781082055277552129915714654424679599380188401145661101789266791231515772349436286978299281127489666153828548140320744591104632289060213922632265675576656238049214145988897948841686216013204383565504734082458164441134430833954204810672827114526739409427100742375203514108712837452889420372333602107029677909313033261834663792746676473934533065057494540343694599797143852398694744628225207598861295382834254270743022231366021941989611727823159447753507048109125637257978845190933345325171504620752048643380409958155227425279652591045149331659782062576168223649225320563812312790659471136157115281791132502905903694416530202223756431123908006390624725930525337593109169385635374324240017613097893737184749083248680335664116007599011733697626956411994110092363974653223105121530088396018607440884702707565842273773427639216511715238389255796437111966177331846957404754039887551351754851329309506049162480895999871068528591121797839610987433195298352657988429341922261861787763459826793912718370991610195946643866623477405422858166285824591393042394220851419479020825935755392221725526935547393735689879649669319790349458176053714664539857134559478743026900505950720086183901224444530074461225402813907543457659566495002996)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535602259293131190792571592967,459410260377623521054335241,3451292827882920643583936736720003754991827850879917041508632067744010,421299188334649269449617382345038116290071747924017362504334614798,3451190793944258260943878588129310771636973340619354450032411064836367,6277859095409381444670173954189542578587871511034857955636,3451282953449383283092159892794803679640278919354931657556902333030711,28558900518836120726630940724339001,51428221658716224063435593376736994309189821897242984011669818,3451279661435736203589342094329763121248236686232908991342466431361339,3367314186239072009213235208509,28558900518836120726646333886996798,19797969280835569518415182232166719,85080409446566170472139975737039692103,3723878398533872686337485447497,299834856075577285537210698,3109815400085126236027799544139,3109815400085126236027799642444,3050387024349236269293706846546,37340732028266162757971,2773169452988929417928004313431,3451282951440342883936899431324014704874232182712110462690148125942105,34683914569881133916506,3783299521305122741461758976348,3119711666549271614484414112093,10304583293725074879822016734470495,295010370147117773816504673,187009079671652464341149442855584468895129979733839941413915609718270257943087279551684963,19797969284462789789188843414659429,28272411108421215276693918298588156382931963945239763473051234183206281576,421300193161376398268166660837535380979238940873345402833892450666,696978715322154330954464206320450073665900,3783299521305104727055732285806,1257864358263297914518566248816,421300394028652888209162967809911441596511104725339019605972525425,3451291179967637466990836295962909835182270036347814642740350347026802,51428172615864298608054964335395654489832503594530856162992501,2822606057120726298712267989366,28272154982345256440962752785404408357204402061591756815286655319590183287,78947109103706331393962292755588915631979402173361093972468088,78143640081576836256191311709418334330718300676469697554817401,80554047147965321669504254847930078234501605167143886807769466,79549710870303452747290528540216851672004938356232613367554427,78143640081576836256191311709418334394798010736672669636665724,78947109103706331393962292755588915696059112233564066054316413,82160985192224311945046216940271240837023808160926679643070846,79750578125835826531733273801759496933240503670252490390118783,79549710870303452747290528540216851675633339344732167492510080,45169180346472129312871225360525319228320592830795831505746362715842224513,28272154982345256440962752785404430137934341032837331474201313870088380802,45169180346472129312871225360525319228320593236845000537495544147768189316,28272154982345256440962752785404430145910682662273232855602447820741878149,79549710870303452747290528540216851692554906366184052806295942,28272154982345256440962752785404408356540193771335464569303976169340805511,28272154982345256440962752785404533596403498208098059515663772266843545992,3023870635173992098389635861938540762524305681734713005399538129836112548731691401,84415795567524424396280674721834377610,231605493615372340764366870818034028435599311492129406791988647253283784827276,56377825827973983314317,183777976978065778931409294,3451258260233710196988727982912810589911961992041315775680803108299151,411048357058066157857317265,12489430095193221919969641157171050555648975250,61151384419650298246720495578549461396,658851137381501042017714165458304762814897,10385792160306032856728919042073011,631625222361400860412625312357990850503092,5174273821584839267129660755574919706605920693,673062790694701563453818609174702005412316375804436236976959726008,5709682301696517112872505862614483629014393280,10385851610443909113157687534592449,32765309057824266592707,233349840089919732853711300,37488107906035925950918,30993245275525609588985824818373063,3723877189608089100496201884104,10304662521891426120983331533136329,297429254335577019732664778,664292329748109851069134687919590429303243,31732093114755835896268,3050483738267285536828725961165,411052931922660649335398862,56048241973015719967489332939727348546038009511956296069423567,25475914821029053948445597155959256,5709649632595450639765904421608069172983701977,10385792160306032874743317551555035,2535592586410618531096072561116,3367314185206000234111855010269,309522645683327902709424606,28272653747941420573276373584966319518170793643777619846591545511572316640,20771693319791555742423152992592353,64474454409112587928980013229250781668,2535609513881012426525422100965,162184315222353895374032518914072781286,2047364697973504235706489508288067883639273,421299992220567070993406381594860627485749297007439960730754261483,3549170796561998316,28272977346294886129639818962216804375658357351089541032278091197907902957,309522645737393088470426094,2535607091896906265157354627567,302264220284781517737894384,513810151120622790387409393,27156904261108635738611,29856974723800339790458168908751348,309522350427382523064328694,6277865080991121192998957907232105081060241716570131702267,51427510547860553583620695750668769786582240336848813381034492,16415341244740042831715561625322480507848958461,309522645611279106643567102,304684728327017047778959871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14064719195160936800164460218542249362681716686912361024213682262366454058916094771485991259725075118216199852775297951566160122894234905041250196777520093668655344746825784377334756108230206109710358804954082783165257861920646155352277366141778818079225190278628595072625349953472700223835471234990767246220872386325746272395422587278303198939862100734698495770355154991022539342092196955045266704676263085895160679913899782852701037942183421815371231417294848613838866039833886662595830973080342414901890850837689497461551822257846301370876349717527466003387361351543347039649760268713677319586781103249918269011254205542500377730966115190761666438358310390013802756540707323172731841830538353499400662057867914637070271325015100000022702428725099602403855434848735420012168564175899749008783029613134285502023941661111521545578370725704098681821507943337039374927450340161627869640913328193664981467014563520547152449003903317816936729076698339704771047862162054338196617482343524208085213541657452944902004848753859027192686049895100037595454410650058882619236110103041020350378632440490858866757427839437686857462707969075690767920737399682033020888688265950609307212306958637578968712413797205386235008656241947928420228123944096178095374511895402291823411451877537046589158902208966126003422798015837428356823940263195312324619617623432048354941655375496681525263162020649308333274671444653343249150475148792658016389571923913969611245844842949615155024797830842156416940206761723007130657460717100396645705314241338183591705175266040175253188183914861791670153786791705032287022251350407243137562759464959378828536778464872824785290336964704542585283106272800013946471109951993076777415151478535023905277819818231613862075602871056363902574070571783957621350805206565177450949818265076403999108328324637842243504395021246163648745213644714268730920635157876259165532548631986831479071410514315225956743705588776943686153887344675659803664024313950974420163339057141205863212658966241673347998119294681899297094164706917938963516422815003158795398943066129010565970641940842730745728434873275852735346840056853250067860672369893767383765000402964089350789905687908438489761565266200105515133776841787769551225558956807379279138064745361842982351256961956522013604399942043542986501364863253498331865866673732296167312560968029693304330309948369890970874790094963500446221001376737770999522528355934103464667553962658498746087513941586431038859128916170856434883659052306004761882974843817682729472333174908251128431453024583179824665767696174438980046060181018147889130629984972818561755443077269051401431207575597757091474412019682831090852520388628736898559457303029403823192161125470720528473657027370525323464541817617953490508803028088792426624369003817749051947370815575275478254682115289822903095455633816438527143253985201490880764748230362777972295716131236588379779031694703106009959618816132202295513651228342472836609986473602797131609230756840831338708916349494781103120956195523753435045921398166768470286761096744734497942771222142424643365320758380224088038210206200132193495896723890985922787010132081098270262131032639348820696966193774797168983123908417083732482642697463605509356784613171313589098843743544042863955109809463269827228222560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37193104151254522700290,11419310155558386279198849672664795923077014021,4248764971648702724182182470150,51427657673417325735415184013782480473951005300106338913133063,631603954388920033909855359428586725712396,28558900509164714169720502517015054,308309291618191715110461972,28272154982345256440962752785404310333947789246431487252457776576020488726,2535609513438434760912161186327,20771713103856247191075945637192217,167502687241840722303115969454858445344,2416744297419774144187285807649,37635645818847963882026,421296576962238661816584969779880102212575777976620167929454305835,3763492480381408787072150282797,231605493615372340764366870818033091624622576684983596487502944165954710544943,421299188310168263507502361689013348128966406316764047121571029552,475120244689819433395429942,51428270743472322680270141387265146187667661537965604221657665,1604554069186609504696944730690,51428270716533924500986938798934827351041132919667455589524045,169108600464727334672267779732465667744965554407587440087308557268358043827383164723208787,20771653682734361600893746494284372,3451261559077628686128856278953660413147086105884755729260528176374360,28042366043795988652634,23041619587989897652028568477508187,270831410996936424983110242,309521760167611957566513763,343786037819720927832534120254192486008555000430834006879528617103020998959724,3783299521305122723869572932206,2535592584787124941613108077168,291385954105665107333915251,162183666145628870042725544627421127287,20446778552776890976761374972977785,1897365582908397124241126869564761852171546501479769537800887912614179904962339456,17039163277808304429687718822376240671274508929,37783526016212301488771,6277865080988846495208642215279682261280417401039756894852,2535592584787088897419703755399,2535573237251068084749593453192,295009337021345646195942025,10385851610443909113157686997590666,421293763937871932547050633298294403777670440201025884393395626637,1125519959678420549609092317427154372919569816514994831,2387020434898185766802401927824,35126762546024131371666,37340155633507915408019,309521760077484979773547156,309522645737428272843039381,287751354254497071139168918,372356974671531139325010583,499298908349729660140626585,51428270755450792017720088843983330271801797966016190266909338,461828407164722774384026267,454574852247034997724979868,6277865080991121192998957907232097825586790547952833569437,2812717047605735539791866274462,3367308141019678125708656026271,1257864354426267012416873898656,421300394028676817740712591544925817539304963629866533500503892641,1257893374253856096694876152482,421300191690045974256539438754898459896505774328748432558826889891,10304662521891426120934952484348580,10142413177600879592782470374498981,10385851615280202633383372511421094,5513815960262711097762600752017250882363205064235792529970813194150567,10385831787685474004658636735685288,7302192384999163925776390898786985,10385792168770284481455795869622954,71786750255154611560057517348058440364,249922448483093774197918239283424666285,3451251678215505441073776072383583925557958208468947735179610276930222,658861771611115532760543810088627452715696,1257893376614931234149139489458,1257898212762012445133373874868,9817854989305323991041999526208186,9817646992405739255553899744895676,421299188604440332062638813074757269953737201995428767429150810816,85080734004689179900673186410368115395,28272640267968086997956476251458776012343384221288485715519925997368943300,3451269778765635974340239777044592056413513018563469704558107111629512,30994037578915696630050186018562763,3451258262443348099534269452480376727350450472639956049966057653707470,307090182457185464495022804,37488107906035926082261,31288488529444641350359,29856974723800339790458168640316120,29856974740725743986920746115441369,51428123573016758549627022985689849659079855733440692205560544,3451190793743317436640961033374553591592201017472647516347354711270113,28883300218163141336404689796866786,28272802027647888960973939241897266016613300624120416473620741638772400868,4468072241212072678,286550102550648480237822695,308312391463996776758846184,37488252056408374026990,37488252021224001938161,1267801731894731082500184089331,32321992601750800540404,301051014171944261736047350,24989077512598686292362221400662775,19797979183146072394007623774642936,28272977346294484346103863779831971861727761577079655881063535081013289721,110348280337824833009084591246181799307020939502332,51427902824808628031628322738144377420123909665740830981661438,85080409585223917352839868929964548864,270821817014423907131368193,3109852884902137712962876285698,309522645665322302977319684,64474454409112587928980013229250323205,6277859094679567257303060781259644662397181399515910284038,766338757518985062029273268070849697101422921535365895,421300393906032281160405984669784965699901900740577304045166174984,22717259503954093552173531802116874,3451292827279852866643556610016503267615922235424310514478678172672779,2535592580064181916615486481164,25477222246514202538200337923613454,3723878398533872721526152504080,276868955662447781113242388,3451250036929234045833544953377253061260288455481610122729334764905245,3451281304528831984728204233123017892507402488700094442517194142556963,309522645665344290794283813,304677201370999989695062822,10304702140810157473084920944829223,308310325320560923475485480,180784176036588914836150370941794525996,421299188604404414198399768804639496195288366623937703230974632752,154206675261193696308501428277889606450,28272909954654334453843347340401272079510764329310426152562806026256425787,2971186666981141018193452114748,2367221859996695764190116356926,164843095772086630362388716330688979775,259947093583189105867465536,20771396152520121184184271115100993,251482546468226288100483907,1897312203697130215541693405741334760944467677350794283499196313633364125086327620,222469359995307095705199429,2297839181240535336194228265798,70455412472758985807693058785398694727,1897368295791475390221613020280350147035924022250651332115916616657925935331713873,3367308141019678094922330579795,28272842526813486525596556980612195358509615932752104965588973347419890516,299841054757925847232586582,51428099044096946444123277363000055863307054883742016123347807,421298183900282914595478553085635041009516552209591502555401593696,1263279692931679371526087973231216596951906,270825063785559854794875747,379621155166037741365797732,20771574454571847336573745136378729,210376116743724018434483051,28272977357814220494485555409120261836349333541080223938817238763016987503,24340010752750362258767647353643889,81756933848534357692519516704634184565,1851340784626054464984206805778353072546678,228514431472867653446968185,126291751455543287486705747296751395707,28272154982345256440962752785404343017672878870244515056865989598038336381,1633514881237727916396617031826245684044672,1238062155109366094078000538498,421299188211977788990188114619060123145781443623181570457011135373,24340010752750362510993420037792654,51428270743460630488749197692753121878980949261624297009882007,257528356446190116398080920,188614861694848129923720090,2535592586410618522291388588955,13381797519076174943850510428585764799433319327,36602664190497867604899,299847252864026972618662821,2535592580064181918811824890790,199404807841017963975164590217865110440,15543189207887064348615412691539145974204570778828821908386474828457408876293230338989,13381753907099467091121092775522914187027948463,51428123552052978885330255055890988648108264597497971838723001,51428123608934622788671293103544807070970853223778179870008250,1257898212318335824243342091195,204710523389291458094909532870942696381,2535609509748077049690008298430,3119739471695386651181347021760,307103759260823715799802818,299849023751484437014684612,299839283870492571018404805,6277679483434107968858793337639910788093901953562861544401,2535592584786602444881293976530,85080896363065285325252525538802050004,2416739461273719729719708132309,2080014525801965721247528984259043729515478,34805882667089428660296255913108439,2297839181092961383599183143898,1257883703437594990024479646686,421299188211977788990188109165235709101117917635417284698409706463,29856974723800339592255804840256480,18824027328157957710540156440847329,5709606074459535310808249161839220602975069155,307104350853677382245065701,421299791328803567605718475345673322666820392310668234651210261500,51428221706615114554340090349889155125935493662654481008370687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17187510276552147037354502003939098031400908368707766215501857480035687407787676448972526524990286249525603143320688686729485237930385746284843063981148135125206461573175383860852762958654378177188882010149667508048331061427148389772646659696686908205197509009667609834258803756398412681046258088204198226461051883197177535665422385867596059394856811788968233260434661667347378533655368587421826852886407081528510839974762218124587116600448586645882917806165860229572175594775363393810830910944544818870167244543562782308522904472005804551144372014482633488290991605936478899677632952992099231297396643846482033081786509240089110013640180333144800063429718058278756805101134084657134783095153855578730179845487572129619299054332208129162576224979303015316564503038596000274666474404745934470852991356544533915922296262368053055227460493867316053187897139775262327185800952491130649496332896136941636667525233417973302261798730543590374092219770169152286286806074973177852155115363303944999668064452174232783364449737769413774762798781343356382858443519140262374520633121816562210125404177446971591859011397267607427705378681437861609172615231622834702669627010409079604034707599364506198507748827098752796265815383249911404613374385872096143575782784436319751468265418862751001687862472437747360869895980177718034496080589681954738442356966501039190747577450922407684174978525556977136335578927660245863211469230188803749715677088878016310045661978132453903296344990930623031313434048254032434317660154081932469250924289390262363739420307547488429587163495023388346424856792932130086599475299216884692348339988750921252476947718033898144279007088927430588040707278072569696723083225817225961629831931141031996231142085333645127966199179676912985448075942704949084615702418811169186849942909524647253029080452838990491596936591795449138438485318693221510958146704105314995936233461892437851266254311634269244740348126045113195111730063518085122899262684788827063505105237852039174780543400885079980814624829420193103683357877740929128196078277532146034575928519928511254773795975735512328353702188907765714931233201925405221811765354165452098547573981905797568910453790582888416805287792515030043803765238214300941224988840453313334353999522665477949619592535227481999007384189785840570135729548400201821737276120880987815813409666294595324145300579873564783382087967696603078759775827465376954861866387835667047498210099421093049970147322628439435743005429304985245030271081346656658988500063657342192826482169437932701096232845231698028914451465926266592355587466668159369773663327991405212597711170129358263400183899223475539378905860229376797706904774584079008643478627690322053734056980492927914505306726079102322398487250591316654431116830718727693520221690977777769132720455254899413877648313566468166810334724111148186845485396164662269159274271281318143609088659224332114494602870229511596856397301267231071311307782892963491475952299271419058230133236641688475825159825521295789898385316008489584344539496836056767018615639588201826173743232650766445333963151705911626543953654906599142020766889428502901293496083186327616691880317532503221871035377537812931468533824093742289869164987310480802843763262648962914004534216876539123446898182039278471281591425347017477984810506084850805622890259944768223988175956533983060777494373195086559346933729244865833340112965731668957275526419199485724603685501678434903388867527308242913747164514944342750268145116063615217084270314752026595774274124989736421144659761233428901797410158693671052479907284381572631664258891165854078364194832456899482007946408532300140586675802019094382220642310561676289254591290086643161254506799030819667813891495162061771709524354032524)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123456270545945759509613793509982154644501030437188445217,149212513993561922393955079145647794913414838654952015461374964431898132887748649180242984,28272154982345256440962752785404430129958810630491161680657429934536598614,170161874024088945789219328237215917242,309522350517465499452089599,84415389364680805607074517873792263425,664272391165903886100738620193052010521860,328834907061401578908132614,51426750328292212436213512733657885439102312606184789584127241,37634672962157171811595,2387028896198043255503705384210,299836627539345956842382614,299836037099420410060481816,61149518437970387446862592061469238676,19797741476890780271250157168895389,93544713905961930206492089818886400560805986084337,252572792570507286845427869371210311154,20447154954256502023191889649477108,291384920277302867188098551,77104392404992857814493172601720219128,3724005336778148101696511550969,2535607093520453959427827049978,4558181610442860028,25069652538158476732968770839553533,549936186327894802680859423265760572122623]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 46738078414598569145640364713293065685378692076959722563972268357231651340126749423791147323862444612409903469398686575918870211263567086248980027325752130224169495041243414613467018614751516546543600501125630529705367702848159043421964487465916235005541519842712935223866578299542732730267599503951918183713248303740463803959011166611104617293741495418532505685471253325928744535442215880947818140561144971799023976931918350190883989739006373212794717312444393432515798984595276125091657350996803074155047341513631070554664880383359167632332818257846394879344078227941074595726665218414429981403602031936134863361876674167853487653392863011493560447183323827822705994809994285804444484310387708934934898299161147691986807856218114193182858651373029134570841593819712846533773759979111263370261837955470486545612748438910567353117759682390703971363335250159709628477632502746052659905594629677078366035790476379330107114490514142600275886970202691827822722075790156457553003578668722810408013084153708722903468396808882285273991452108948996727811910158337296455768866445886981604655820588977117961749491216408817408435226366090361226847053218898936678210980260165978692459658831974966817404998886098166378653766867971637879720904475881438402036371741212222190558997431854056309074102620910171297891138539753378121312188258022685415822680702929521972931604907313384656993921620772663600642556344488200494308382019387722725515781886747870161414836213615909687860471703080323674957406995752735101669309105432049688291950496921500501102607606987299963736646627679446179740992162885150316868788771694010425850772738288670868919825451126185557512274364968283566117067631779857072025956960542618982595940408843685796660910188931555432842239037877952559012189423086610086536663938642146518996491369286370403761047088146213326691397522386964547104671088640545097977637190298913081590513361278204728843314680109117498046841805728741820013428317262493095929854967283588243093998226611087341873349356859755128059061624176338294512990655690398916322502773046712274289067052138699906782314466260278040095677269609453377362441774535254731269507274093179555012104942670145000356218732227070368158369347472508265746144349393436693906582897311623105174686467651942412190057572863868770125774906931876585746739551439316128213245048713830680490300055215217872113905602203844480630395315372721438646831706152478720957523106764348963442429316653803803302437611300038457278021805390347515029220914333897656411402070190795041584672256010497674588110924647628523158964331445731413185902178232698242202416992770467027822084582573875405318441782772616435411898104048298160748869067097509884103525443180963043550811670304712229035437863414596492008062451220668366350847105817814179216020547020741273972334274845379856060918479876362211851667939373235630912896080277569615479270144731764804314817)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5174099594354032917807671943572576848312837632,28272977366040940694894651487184009892210367127811776965307773888717301255,199392961962955412395102782254962550280,2416744297862550051749986870793,25070088303933818263084100803044874,37488324114027913455116,10385831787681637027841510403778061,309522350373323932762285584,23041728506160583048569716004267537,2416744297862550051748913128978,280497946928776286155482643,297423793991242609478182420,379619974628471217819821589,299844891680778949317240342,2476177509301538271429877999128,19797890041791246993900453969012249,85080896313541645766305691673683797531,469073844055673703655155228,23041778061239887655308564011525662,598938176717083698697919056325898242926112,308304569089632041884657185,51427486021943030324568704989008813751422584710924995877316130,309522645737386494085801507,279289906697023172663289381,2535609513438290658918225651238,279290349526967332749223463,2287946543324916370087401498157,51428270719529273489364606704179107206772218992675914627065395,3723878399419406447471489754676,2495990595001978371718526412342,4103816290599479792122311665905450514641462842,380829490689837608955848252,3451292827279852941474998203033979462891437237576265805290937467184702,297431910666723633908622911,2505867516734332337680407635520,9219876341950002712525980674395161955936046458482236532294,259947536305046874896705095,3060294170850177880286506001992,1897355630921327619670294417754187222814006211878059452039491294344913469828408908,1897365583239681024589725359109860608110060352418838756222553637373061536436102749,18824057038719933631408865756587614,1257893368645937763517066946143,80427868191254431186042182980697106018,28272977344648175363363577585649416087134146000563450745701626416991741540,51428246196605270646765205065382392953349225677055172464256620,2268149173217463502580470621806,421300192867152224949320815140799682847864186430949041764698596975,309522350283232149005575792,2416734624242149623488997402228,27585225986601521151314490605479541,3451292827882920643583936692102178475009171870069244665214741352195703,309521760077513567076329081,3451291181574771691636990884603889642983728566509843139358468840269446,19960000754931576289883107172820618,6277865082452845837781846131667198015485800051223825917579,2292222449743672630152914331697530260072078,51427902776912661257758460163830285042698145318635567643534994,18700085431538680590855063655655469666498491728613724723165681912927222124442882451095,379282792566003331664353530291124187738290154641929009356787691274329560370511345464860205162048657085202887451911848,766320854123927758468525243221087979785305538782734010,6277742343715968036648845740207172807752384366156198979373,1633520198149631798884113446452857670870831,34156647478486546852604745595627312,51428099044096946444123277363000055863307054883880554588448562,4961051485742204234998744608793895373153239281898721182745691619239832,607242609750461371447275160685718406798102765394285955839688091572,421299791304142959188625872075691629153752351476194539884877621199,421300193038654023936194757566214714444402982026942985583086446569,4697640687869225816596909461315561024399628331563799482509898568962469423677267209879810533697171242211518463]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 139420658118198692970419061721486929507634060723539558448269056735582127955866376799336308506092314851869248535282251665465411338780195828750066729479234728423408598955765605999889395940318445251486650783735597842512030022966683814410989025291745485662233179674024958427407687197527592067373835258023645045335253418516510809116030987885136098269782523505354547571369427272703656207852611425001877427152954758370257739655253472345543773720328061097145709429898426442576754216109836785168118823178762633315070202304418927910137531781580842049445291554833842683123012902222767673838974850057335571290603002238528769176186333070148800137578570620163403000025974002399062289815223412712463121960049652859945412716607791417007933639406962546314164389378735002546816147627876603999607107409144565652496393507490815166298395701637121408332492093023520348069464141535452909970738229580644039596938093047511314236882507406632474790433510558123485390983942303014649395065353924171128882261956694791955280491141560646172457141647056522843369249103618149237448585176329997535908255841566003978321669102716563700239110248100235379644887931992833907258964864073162688099837480374269453378067356252232854375766339084117069851625530773635028557817877668636936669440699211621693162123098588901581948755531878226613501969855464493322180708723096295823878481594976224680751262923227992677663263491753815386051970385470349898532768522254558816439087151939058440043242791969849279423268328703928308055725167462102101552581679899616735303846877661778824980644366835631026959107641753376657737291800962519948882861304462109395123013917391703802024771427161687214915487090292824448125122674784051543611572116740632096224933632335040476936319991406685266944697484908202908102855204476910328697334050842558412730882847208196940928939930718785266574845435659466768076302083775258812396117497998808433677957697106794196308089778083977807981410175527416543091690648285848521402993489499059529267898689427679636068493595986697799420519630923901125860546539306078935252688311480185999837817612095551755823565710457936570281908842544741995241147462147773180718292379676005145242130969276557078939364281371001596455171502525266609912941653030293261273596249112450616614308035644832128497347667240517825287980442869191606171987410006074759605739060924140262250325650055966490525870066656780995994851456191553710068566435100326290701024503140149672010203091861584194588620179690639695353798630260402465865562810192553199621816818736977066743101603348453034445446217259620264010928663439107480239574381594843332512061303817173459248731096620531935253387890838721191668388647687108572576549034135728214657106715873530832965029920931068565120527059026124743426220796773568922536430507771492440390839715648799703747064737740551888394503575411455002822140743540529621292318461524242606094213694626877020956657445874803640666900138151266321594830200477443493839194485373922429169415782551873053876744964693795084741724348694200940054961921719360812615818)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277844108440172374454629157235163509915890563352815380510,51428270716535386002624269701771762736085141568270709279860954,51427633093616794735821796190362022607490054751049775742101737,231612230488254149833312929668135803084971514678484724982670935635414534760692,1677073688826214799270886108572612496599285,37340155626906278734070,6277844125612995035389875281226292835134439391947063208183,33502710378242754947320,2535592584786602442680660109562,631603954388920033909707857540188693866748,766318296317640132251583170080916172401932056379238790,513800557462439842638178695,200723731946773708741708341159437511053,257528208872237526721669518,421297379548468521023557240319242696062480749877439143921735412159,421287938689369804277461112647679009474486449490537634804112009694,3451268133261054124224980912695236165818749340323180323464269713877480,11419359132954324889380630921573728478650673644,34388892651112068524525,154208946891074142031993160794826156526,254547205508884053223530528178489073158874261583471449938795448828073810292822355807379523012765413166087267208578413898193054207]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 67989742988088731959036638710503080056314108848361138454349301405002801090547360481037757214178798926352837313001440238010152244399945692155880172478096908164969525336453564985736458516854820348808731870549271878238322738296000943965752485840012963876151731799712571064818824185101183600058025891803601748913603646873159687969278870499667567966366272272365259610698897314195314016989843295179534664138080534388980508084819881949074771057209257728828984403679725843151729062464698906967264481256316461650573105823066921018213032968162193971379224376795301175518002066025419193134866219565158613521835355452484026408013795291703591063002019081844718275660144284030946539793298437110574867736878280556812044543984350718610818212538498995634754313087491545339390937418047286833300924723747070728036091785053870670572967016009425029737886624886747391817182643701640854081159878485870245372482193350805788132369271527515886979247510652476559832433306122168623870177340858894294477189972920071983205039973755790292261868499102775724908872603524280248090252059033438751874853344384171955072659847082150794839921295520485681021109575385667515254587894961473271129967190365158764548903729903737061148109572700794367807454082606532201342280691411406438333280685538548201224541633256413161301368422672213077328189621796157556712726945438653899584311639047729703720476854242324405350117170438617548634932017317092757639154541761128777309926108062667197434582081093354817674524064061365825665919846630137229242094364851735996101243919816422726693534881281831556138541404025662354521088632754533820346735577112649608467768944252540279228375284664011211687216561236213396576582016874204799708920982610977917378605455525273974880887327019382979048353564595074768625803738282441200990562769354711598450798416917044338840427786840750792315513559787106224948996907668343188330607502076305310872329699746779914591002603389087274330252508391543370548238602369892185516977017859993584391304227473630915636891093496862854156918724807574805930596766304356432021969900856691217367017883410837992407110816439424429479513179989283428427265329035391334379145137498482640530262235366496447813468349864276905962899468049146270476077581342958867302525957423499765827517793215130821550269323003306887854175740663406126873731224241179061845567687549541021299292438324626132994003836815255625364163619332104386605526818894059940972404000872875656133700244525113874811585830845094677136435241155165851974536061664587304337192801424526767661554758242462431748764021292294534919930917943225449254790874724203596714927512728596814555535576284774678083520021950220902350409623452307831764896681757418966430892545210098701886098163048555580886553332856646809143547058565495362554768453062050051990865780003177081487583487576184536073640825117625090249892111344629305726796)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535609505025548417440689433232,308312242935166704253446980,11419032459223868433409678490175398248865573831,28558900489821458225924685060418504,85080409535713575534448354480558091212,3109852876785516261938224769998,372367009952535209028398032,3451190793743317436640961033374574196898023064106824163020960875195367,421300392557301506630323881498165835772071047329959537309109365759]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3520253357003558672080511491364162254307229652575428760384694216314654972287138319644739448275370153178232574735189631603305416456792082975321182126408136049084063054293078040480019513803227408411080757975015936834914045875448903021772265920574526812242865324627200597948220556004691228913582211527627739539677889245704160460273465963336962022102393512161446920311811417425583565371835125576723572786370152086656460013036725209660091227116390537331975234448339985723328185479133662027432468753338848982951065634207371530100398274525166214057781083014748493460798948486285226102517782461608533531470798190304837049961229465681816874150472994349684531959872376944525626564240225506008538507387040283462727674962946596459598299876696299374039234280203537806443344408942331705149762423675410914450874485966111325828319789774946536853625557615952126661130076602639540091025168727883385924506325683681948887382960314539572133404409222072453330642386326029918500663626509938393698907007149071596135465508127204086099721352357479615062561197204120013042307122453508921952534946468428447694756612239707946931193731880754987198727079442456926097322019652730451664405715531228445838153377554870252198000526913757177789405179890445136410760234649241796920487787686610922095945233504821649212151512102660481287970567606352831090595060527497312278455343669530996216892305395346081012403243904255345302717294455570206628619631097704522804277678539744975869727160428278582078360531052321448573847727353231396825700743185225352785761273644161403323483934388173972642087320588862856485102182390391388804077814553059024470493346533186797574723412110015603232531847405780191444169858571589522815219564449593529770833341478852714537041472883786695856771275125778096579009126206051027193458579932863454243696878944196033331681478385550731748147048316967745500976431205322309862473492921841561125116766512127445636697227664827901950293291160202570554840424207551558052470479212918926091067925229578503963828420596697620862047846788625876050050238320266841434013309762918198350537173345259536994158900656508197730343378253459706292895757960931707193092355987038002098513124369146310836601039786037901772677686767379354376690623419775967659223811773020457909892746074900242210380158649243358012859704992160629034671722192664578303899613085887716402599663983020685771654153027614530736221014836369527295169451955121253367052569959842915527170698879657397834158617701759274223101776704131092622723030013991729543758658149072939684653160996421760157640266522543126529761090039151552509952383705567947199067039423837174454215116726880702658337293655278317671586581659164665005744859271729331880678763785055395797340177341013867146503038151918552823240693801325573680599099789435530422089141180105992206385724172439914948)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [163510703383652418382148116492952480840,20771653702077174606656817006423151,11419032459223868433409678490175455425618947557,304684285785520988619189734,290177175950145438522715623,30107896884559181426152,34535655966782994689513,27451890063096927399402,275661653156333624854228459,34535655960183509003756,304677201370999989695065581,3451190793743317436640961033374561567041552986034150001866046791888366,81960117936691938160603471678728595570951949272629131123011055,78746241848173957609519547494046270365907543285063545452408304,79750578125835826531733273801759496992483920156177790974471665,78143640081576836256191311709418334389961717162394998139170290,81357516170094816807275235894100659595006123149960583809773043,9637098279261026781489537689891225052731860616865367862772,9539018564645609894554603480153605264980261313045617323509,9833257708491860555359406109366464628235059224504868941302,10029417137722694329229274528841704203738257832144370019831,9735177993876443668424471899628844840483459920685118402040,5513815960262711097762600752017250882363353617040506775603804042472953,37192905966481294405114,3451190793743317436640961033374564225822063114360025814721840071978491,673073237336756725801098724611480820600977180692845767818702794236,35273525729731376754173,304677201370947185488080382,3451190793743317436640961033374564226795737629672025495068658181254655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 56198849145058259264303447829844510058168648749940231987222372962926268654111978439485676052927493233120838857866052332089937566981002464181544059497334041233704174641970198186270302643868043939183094678211283627485115540185376225145088808415312921350935703889565102455158450403949465296113652447978780388829408869435206331628223706118293337937384073911851511636183561865649201010636659163894384554577996664745963550803333788046395207080691811619368484832413808787312757527931533864130477092971585621681978188741423844937212908010810966663305721436594488368101657311839720677044573453677964015046322836901343008639283043573308382792191187306928972367789414505377935565621317222903432620380673394997547193272987410780409333458338923131341968438919742736353329459184352438557174328250614836391833020939331999124236971366301607587937741588695267047945771181899210356163670700324998873930193585594879199038437077567166870311547745278668686895956889960761411461284770132016553350403938723465885488282601146528641772268525403842425523268343304581874983449531571328064957066191728254296202413398486579797764035762770575458729342395793698739994931037399840996047877810330066675327906965014963020618979304361626281720627233285194098954352303297511215206475027567624262078137564979017898663932015911362148550618421654853888711777709683946297216897057820616287762933209193982280271102428577831312309144336355624776326246334926117983502794923214073556054892303223203892187272142916806042611577649172311999589189188203959903890337960617369672768341557524752905574514519033164882756602487909224196587162599154030089399271475600292744750504967786711007271637565403462018424061629774088455707286735710254887780119785819211344836763249175083993104161747179010081224221334394148828393867000883887215143993247978362426391900454769348056004037779330500838437979084108968825641009217017159238042721271791283569276642146203052611609248604286975214193502537565030945195116992143630820207743339733346846704429497649676666692852602634191863869946338775700680461787324227239603767322167907471384874948416734993006079577524132302058760657554568408275630349303488803545384352104279356008000415572272992355889683991561011399270641978385419634804913827250206431303566790452888549284180302032985881392669696757421758276488337447993131203388317690570640417375575526187257297592367560898388076425036409684593410322487425856228072055662976272420711419509321779606199283045547117953382790627878001984605960318257114356522679763313450646260919426792077411645304288260843369643201367043241972487190592455654044177549485601479420357540550040887579957096204045929435381186857758128233099112288231879555504044662734949889283984373692592351313423057201634692337385337196706032896753300602702365829825128664267820036846490483186085277332344959322338420278598990044413118152543293950771943129217854958967131174525062103838733591389509550992492506498162728125324446670302)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [421287938689369804277461063644354686156735027678704232437211901440,2495915633631286009384742071810,421287938689369804277461063644354686473657350765704042522870459907,34978377824552023928324,34977837320018503052805,19797741476888418943878138688876039,3451190793743317436640961033374549601311985991996031158747287179636233,163510703383652418382148109888631778826,299844891680778949315309067,340173277391804101698401683580871063874989108865745930321516680324730843868692,3451279662038166321701669635971881800288143268597953680377412440206870,3109777922941762106782305299991,3451291179966950786262216449332680737602282070648560313300287262993946,1393958759223435822679073894143108028837405,3451190793743317436640961033374568214723232758833377642209744583405088,421287938689369804277461063644355660039244817131529900039136751137,3451190793743317436640961033374564225822043279512922499595894834474530,10004897209068840107495540976407299264032220356994745675299,9612578350607172559755804137456820113025823141715743518244,9735177993876443668424471899628844847715322271490431692325,9539018564645609894554603480153605272212123663850930613798,9931337423107277442294340319104084423218520879129932770855,9833257708491860555359406109366464635466921575310182231593,9710658065222589446690738347194439901367790322284330659370,9539018564645609894554603480153605272802491540599767215659,9637098279261026781489537689891225060554090844419517754924,9710658065222589446690738347194439901810710369223289777709,421287938689369804277461063644355984597417392518667310508628127278,421287938689369804277461063644355984716276566122037387092785802799,421287938689369804277461063644355660029354597805311857346344005170,421287938689369804277461063644357526248745593549282232372131442227,3451190793743317436640961033374561568177447156839665425889759875706421,2786652440900392299013576550119883848654180463162659725727598785652442841798028855,2519914514790882686857399042434478815569960391634515525211518689938328611602607673,421287938689369804277461063644355984290380456301252075768911408698,421287938689369804277461063644354686384532922672864158191083204155,18335834982584015237017963439052701009986875579257021925129540282220219561389538618940,187009079671652464341149442855584468895129979733839914162794555086520879594061582450339390,287758586387105632583102015,28272154982345256440962752785404544483444992085764952124270839961841970752,696982702843813119293798148591810379394625,64475022336393367392896024818330775107,3109777922941762106782305398340,2535607094258431808755455012422,2535607094258269562618756181575,2387025268239992790898765508168,46493614582774980989597156449331418026560515448457514501761145282654678602,2535607095586705468466754137676,3451190793743317436640961033374561567041493541941640713279969357278798,9710658065222589446690738347194439902401150294770071285343,3109834742898240070094595469017,664272391165903886098524758687232152711078,658826543985984026232959342707104159674280,6277775272809358739222495787430135110956841244739698601934,696962762638974773157689732799422651576272,30586943388243852857990029369290705,51428221703603322780305729560790866261385316964981489979011030,170161874024088945641519272661634494424,51427216218910353339549911636678134349436265321925496047841261,170161874024088945641501245066032459765,3451222059133449130455800841237848335663257272929200973991077273907199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 205701133445841510720512166376173572421677483056895068602438049979189056364281927187544767648361935099910969501784761583395695639073204888839088082799745444593532472513768466281869618004364843951406000247667833104763849533391986593197704614389803875586300116824364551759878259203802146974748370147881983511815312326005484945929972833032845728589344517433550341484360529992385497289592409940869293918627853015210840246648846175534040813838307549796536118247675215264343935139711849005235745793906514324797631744238909169512774482007034368375020148820050562093556544725272757504713458348947997614383573205379582413447271711442309825416163630865282990613719156440154215417905285740310921398610293966732705394391535624475839053292248629229152029039059393980099064563683144967449939969831419816737655320014601086676134259487409765517993908143792663559807259124367174318202306653085508272026697415784439490119164608914696158998829782127776375484952208215994541938423647510825854756143199793239199773224558096574227516840430206809786987443257177456817305175353966867987832253269961709302893003039062558373197084402371283092325263886901881347485921507110483709063386443366213013492107356684723223980730963514465708288944376307812977910564957306944585271616127480350420567093044542966353272751223590847455008246930541292338767088691125127446333962137158407528755340933735718095499519322071073003949187708477081955149068006583752828953605916855735895771771180328172442807441309815656011624406828746003475005089604948621948910988442591521623900765090401892044900155717396650845415500878258958892676002309783406546784766160780316167784891667849197349179913367570782239496747821765490383670958300548157427839028281366703109830873131495619785901829267210284356897640230828118332882647912946497145868136187951380474848736340774018537906059039231255766214467499827047421765686515758227459491927202921396658648748395529450520341745931080958464942790318542481182444041500087317215538013799167393643476652952877854091246777703873573829085335924660696409737424236653213462779380687405344053705815916855414179074543432685193297317830924873823109499360619227891795282964783096300414972543336796384435780997742444139453669611141160796123936057112449723660531167098890605543413233310447079507620581115589978571162826259625553403595115658258603499031782908089813942042732376863788651868284974350843090083711961514295056208846632181620946331781124248582801078485447842986241790728125145832069621733686484114733017379154049563472026775127347345047450955525284229002673348136499549899228331834502104741409024159795946434817363435349623537025562908333248309764962638630655278118352566795702257863180944816127040804251401805964406513061096036735578550841041094046392279642901301528312476193337730269831769890879011475974997671872312419476950144377552685183145413672949908481869669549387789026631314597768328138154030365509652391076350366950065951950293969333331357392305400722964231144599351537866304435657958270979380203445885593974225804078676960526448334479288789278474333893863880698585559123996358109727398)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10304583307029900516083011270193174,766325238628839751177279765128186230837716120952549480,1257893368645937798705734529130,170160738040838450701179124436231827564,3451243450692718835043565297537671139292250745402998313744380533846126,20122527442520292859427885663563890,46493614582774980989597156449465244291774486033777519359355066061633138803,2786652440900392299013576550119883848654180463163389892473330245787704942844326008,1328616569487780441114256151419234424533114,10884026937243897611336003677233507154977894525,28272154982345256440962752785404511816338416772217828211433916213134536947,6277844108440172374454629157235163509916052719327679787287,664272391165903889725302217531119676829976,1137977347553899399700356156388746272846108,11419370019986244439633627348383473560346734877,228514431472867653446971680,3828773219036456563842826521044631148769647028292825158811857430655269,421300193161361429567505066141840345452212432583135429416545858027,170160981479276131796170146674503889390,64489218489476487715771900922178207148295426463346600569060019965211380666592092057115898050763110791456817295871]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2114677911315095115688950808570098912433654183374261104198070061679513146009137355439402314698291318913346272938274749175194730675433633949733550524804500411899659626955185317727191745440009489590549044561141779574913207022846211372194740565231016331694699349882276982196309556988681344376453456892285080428780950038897982194161431994404929183963648216234592415868398514304116061514152085375556422596202776157297485719720950496661382648124367264162491944076971453096821089773574180339933699802856868059961335463112730138649397534731080858653011362228401277730965438594180083940709490342711938867445836626408913225824246809573724653158265074711703700923662119052377071492085542107511777480885641869326572090923615297482030131840482388588220139055844531966752437709311728527605119578241424660450646337880905592960317942725065464469563542222619667919996458410609276508466647110744258641822591243651143714730524577614493965681271656853203351824173252199634089652696843802363819448435050590971107692466111360755735661832773364302564266577082451763372992485237353786661320740325987638164340125858402512496611685579670698804251443126780833569619771849646784868537831985298657129484554553863929562706571608953289460089426556289158773072300758343645018050796296773839827150787166592530808719911472944239484010656401885701118766495819411750490017870194391249357265191440624743755601395158862456862442587555366046018613388440078857826588258023426786071362762714244061752861212541038305936762224434518279701291341222211151441982046234128446596014527228258199912390675570886564831090854061182596853108319663015589942728155397341663785397166286174247733036212228206778728480541225614707622312021066446460688179587060464266361621549178229517963833231477619968186258533627553339211769654071651972480830869430765973518371866181855974599661810968903989358764490574203215707594828076943062393889628473560442707237154179776674286409259232072842241656881642487978102471822575683113860862444226779403253965989774185656690451898506418612136999196730307051069976796753055283147513617563425202075260116404881319092209469001469403431849761835344683740560093508528005245437676702631435638512752137987129061293345658228570456338567883781537843368445014000620586540975458632943255518708553635768253918803793122454681503267129056956961372574899232434697487664519548954366888554814470015788067524079443020018564720446609340717284492522800434932375140018224586029653417387512753248142532784769362287508270976008056771343762193355249603711262134324965963406335291996468372882921295571612097610083219663762231696965772224561133402324668558237452028843013601807654021869731739126434848853665015983466837160466159499717762349849004903855305681722474160257811404165873700183380820849875730956059875563810153347123925617658803578387757171197113672485133295684064055842705341)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51428246235517751740700495262474233324630077701463072530936499,421300193161427284832175248215341396877744456415523783093173793506,37340443892466804994843,2535607093520399896434646856503,2535607094258269659375781163833,51428246235517752944962516048696344275958253041197489856099244,1897367392601543734185807866303740588616037968478581141552088716549079925310010291,51428246235517752632752083269267620294458197224120428772373438,421300193161361434317385387467274829614177257987950555712821048285,421300193161361422259818457190188919306233074456784796310874534904,15543233682904618880316542697899494551333114869187139565907828410794829308754677183484,92816639350966804356692041576316594793806778315775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1650498581252431612908257543861128628561809800719454687755061647076052091241322237587256778320454963978778546524366717641170447553978004180102632557238219382105377526802572021303694923471637754274754329756788585275775235044050803503084521096787777448816052319116282973592257856879319629066669700716490791445741259439951203161637606168650985921636510363521076313555195125036678702959070077149699807757230987618989772499298825931813097943638565979691078424896723978090522711404087687081778784309432622412840074862941352593804618651640910069083593202084570622265913038558634333785400785682792239591026949890505525889257541360615529131422463954859251442241812947974136884268240023691221673704941329423229323992116679442131092450952480535320670062413837244317700944736308121829618676595416367605334258293230407133723391882519841208439321522909867488743407155746456574194413577905734394765675157867662042111265865658362523768114974954750455164153249241783008916855856556731625177124796681194918831939546318046025881145458862172752011558261332063654569058058896632255723800994059552586455725305644767325950710787805772259905428537592799296787071867321597075841146689632038531500539972225423028588399331281429987892241476761240641627690618260740182762225354124911236722725669690675007287234512127200079806085186543391421528301974542915560746812754249657908512928083453834912827018049267978524600087908558847677747647057356578561455306760825911375839048170088200571183533194841408498636893675677476529058029367001563679656534443687812370986271808245438560931527547786332678829965008400357665052885205005916536066996389258783219101519680978400483584646115821618730374309921811901597535344081050078477491980860293144802756849687423255355732153942325368575703969829555937304947831712506009873523656246418125735402768657434162696092068080545173504390069981881460627107010648925076241651667305928760825049264575025341591735948485090716066656023334308692597939450004581013644959742683532660509490771164223596740251769718723910960692033976038136244106221499785303630371167238428727199259556140034109385651248451797630506192380413312706318850224467043280466941605952545124394718193310871478979567802562009259440296289248072116884776248217141162060439651871670239216457206070403122860165669806792850671085256414996985670760591444772887263252097815109900657143234154986307962665353259539103989475326461365225622035103105249414429397022220946697146480505683207061902495371773279261408092398958010664120189182561929470967398077703247857901746932337995936075492941641001078610293622026166183878153457376663238154966269333342889175148000924594911736598218917451059670161527597123647390883095418215677362731062598518484338956821007981682112645013006750670155476018797928658337197450088628151391387985117517201523313858893825390937293)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277862089296600554284728425594999183807269843821552645253,81087938364829725631864089626882389126,214867255595061152127273711449924832066438863193041687278437947191819798592407182132786318,6277862067372291896589688044084672527118657772012774536336,2535602258554342601146195555474,2535592586705766480248910165139,4576211425201861782,37783454024602115388567,24339891873029890508270741239018649,51428270743477073943259449196135135954453053482003111293138074,506866831778543377069680912265583719462964619394578386089493836956,6277790239317188058546674649449965322420714714991999497373,6277790239317188058546674649449965322420714684205673919646,6277790239317188058546674649449965323453804451708888593567,6277790239317188058546674649449965322420714723788092519584,6277790239317188058546674649449965322420714508281665303713,34683500108955326231714,34683752310534458979491,309522645665344293210207398,36749391376205698675879,309522645737445873887753384,6277865080988846495208642215269778740966134358840563905705,280504588657459513487668394,379611415068972046080717995,309522350535453520957977772,3644649025913052998198540940461,766318296317640132252070076665635545780943780803163310,6277847113287717149088165819158541806668407666606687564975,10385831787681637027841506108290224,10385792185696278973728732050404529,34156647478486546852598143961937074,9168649467737186072363105460237492,10385851606819492837555239128577205,10304612958345951031786379854623926,6277862084546541826997705696447898447206620029257208214711,9817854989305323973027599137682616,22068380863841420268078161786582201,67130557571836499440585700758889477307,279812310759717196690323006113727820988,41525058275366711633105674265243049789427381453338126259950760041984603326,308311653486127635640923329,766338757117223152782361646199694621348031172199462088,696982702843813119293798148640189428184265,39881383658228796870613430416479368394,421295371390864626283477444528131130284046406733829273072145183947,51428123608939739382468443905940518011082714621429613019444434,291380788206617160766239955,3050430545678850488929169847509,421300393930582152330437691259429683223407990298500973144634209498,3763492480380958365525487563995,153552027870888401300796636,2535602251470738802859873711492,3763488851832612033385630971277,6277679483434107963404969816150062741172026348759021958632,10304662521891426229021343541245419,73112570400034631041100810131044087276,1393948786362079039887983111166002124731887,2456268906358843221425736300017,28272909951356093529502527827134143378691272819962106414350655944262071802,15542781572686890725725782514139228415753415845920656144219302999900185744275833533951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2025819636199261983755073777063229285376809967385620681541828707786551157136841194844386090976804435769589498322627224793947776094113134552905160436800303616542320786592954899785773492489833679818375954360989903005795179730019041813422874882996279177513844753136922999244394027876456676651410083645846947945259232990465954622157962669219100428515717834100002270275076399795436412608148059921865676526086930259990797425616191747789857700559308336564702771209421271760636436602714889648677018828047792328593257328830068479914508728328868266014544292004516966286220560321074239764309267497632753837135692239697909980053908066852324635495779795222002310578099801030236845683912878390948811661955669701255326754724496394130079619881144461860936856295633347105159108559193088092043359413963056671475875791522067212110394882518619763708712365596075036419000666326819396615839221379923755806163826557648152450757495454190205506504741541346302272978687258619458975331713418314317756533512514607466744167017184175737995665544265063245531548240812813171223337791666585068934218543439166540048999146149307922132106203297622192956075549898429656384544256119667837655545342907183126317653826116429715963655031800094603295469836848982329841003465072820263949550348560898623346475463047842018618060585556362241402817298819515576977770669295358568274287812736093039451323935351976152774266506517890545999584766194755204598445942880509575142143671151297766118828631888541331117497945008333428868371082816479363837372656507792604488492371155068721809033652927229974085924893608378839670132995483842697750526083336001510248792002406845785336268967319298145206195327443541872037225174751330895406473715832146219574529372772087645690753952344951275313081943404233713304982182089712659587437543599135493305374544915850337877058322733750627083980187737974533212292347700810435554560909750467549681228870265590028259056026236754651350787298461898994125443359412379649382272083661932028065914696503095939243955154505081398976841098283556110780468091695884230786513299410612165381119834134771694908953015955691688596924581016927305508437278624403003149800707632865606620219396993538668496190268295776518962203693772195973079631970152112444643654573947377745886375464832578115785347205501040207140033645700687091025350816429498752445743156570250484377991812312663300252861342138271907006979080545538986454721443415508597110761270361576898174497251486437215253223054656039346895898051963481720352691309821418554131199127179942622007647777702530145484896524255598904084583609413982613722384548956681841375262069160613970364517896975009314418362009839967624902111459727899711277444431180123673406645871842972149817180058108870593158152577072470187704025190236308456704795164251239990901797409355941898119707373061746136130086872969711730134404700825376999590096622782756133866003693941562146270182189915542421123168164533749210632805074980559216605155427526258349842415379899500192587253329884171287975020170201861095111672039890316667907678223708770289)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [588077058089870051169119714449497123010067,6277823170968831047314963660977342710358560030124267714069,93547211562161029392378130639611159832523335939631,6277679483434107963404969816120347343640202681600808761022,7870416797987819178001300456388287,1257849847316485728441354598151,766340952447857157932354264119531007749731429821888267,10304662544862787635142154567595857,421295371047564671945874718608168856897581456178934078107844786063,6277679483434107963404969816120347343640202685998855272364,766318296317640132251583229506878337846704427832358829,373566785970898900207187886,1822460533715320677872888362927,2535607095586705483856695703472,3451190793743317436640961033374561567041612411994100305958568387033010,5621570168039597766992350106707237351600310225702528258646064382130106,309521760131561157966477244,3783299521305122719464814524350,942913365810355963420096611293244267070381677083441095,309522645683327904588478408,85080896194686101006411829217623586763,1257883702847082989287178287061,64474454428924465145944010310200113111,84413848149140145748191436263905867736,30505942512520507678364206554200026,20771604168764290551527236701272029,2535602256193159342121871718366,309521760131561158234912735,170161387176930189171688992230809024482,28272977346294082439842544764768127302564188097993090056630565408897153001,1393964741804171484878103256286036162000875,299846663649194882280241133,33059375942923203688434,33059375960545186330613,34535655960184314312694,19311171596153290128352622249687033,11419337390776704127111054375274216567612389372,11419337386788614451940479583725704714811881470,309521759915348798266423295]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4403449807700857715767087826205068223321218437030092685668217046763618836426860294655390842621546152530700344907656099970701398702982112125320451772340645218417758473783005597160000418529444714215092399205468120394999109378040791108317070295462322184082748892343765501073559410424967006255418904836012854075935264147148094818800443736073542031267970404800127162086045233575648337467372618877570726889194122064335193106897391319248504149475478032051713810741249080179636871796100177770025265139280008728489782453220335306140024178302645352510381207489256306606512347701476765553894584852990340591502501110872938622747303485917083777632647518584391973954238740775179058491041261659867968785918714258001891800462631482379599568040769418452510288597988458649200869264058993706803287098468752152435159480829082820380495852299151169106479542115979086155520416865085576133569101153611332468753317858435351680475933183782655086976172452704531186471852106706257006714660044560309721815187598689020634069710831781818120525888391235014708118622051027082747956458877071587097522082832048266480533910177378291957310084964360818516014280679791160699130375527052521125308279005828054069556276305963391155489194387159281253831940298700728551858245159472275158648057804479400484318043208056261173604680966577893423411156418188590125797007678234467675150544652233584347423846385598203488882186036604601687543404589628296286394362551521643565997520479837213520417498316261207493316380785093006907468843871039249095745313398685508014103895786886448724687756078360381645924106850789460870952205578718701965635654211177129708215891146757421018814563200690936384721324963965543212574584644602981037375057340362021798906210928165750695439575243875829367122648583490804316666188180435371020565660524429588545796904076765900417224787932665937028250426630511210964342467447307033850948369104412964076345367366705094203617711270018873236794106571622375462910357986658932570441426657233056929800798536478482183972471401105403103424271728636564294490476762591820652160098757770770512920393661740800520006268823113073830341575652954922808723292181191503662518783060135766610636025899394690457315939604011015925098443297718018237919444943253286359120989144778265089616527841717353673837596860710630782199539447205487237389372127972456342299279936243114591526248358988131172951682047164846197175281254931654553132274032970698921601833000899977796549591339622722709152812986919820417579177434499032013612976742712975485428261091707275950307175098495396794811496051413486544074668941742785138514634673965052148567448504421275580272287960158784460303434129865548644969256754398301742766128230061563860676419030182589655897932571009658126036653316965653233304395777818166219290889803704233332170841164498265419846810441888304215593167227850230553352185240175251217138212768962875306179234928373175297886351488495219245960240119277208531449417578207773193453230056)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309521760077478384851761152,766331816322898932928060870294185220022059876499240963,37192960009647294953477,309520579377813059704207367,6277679483434107963404969816150062741172116420751569369097,766338759927525437819943465138498028361195101573527563,93547122446337720876808011800690047109938363676685,6277862089294994878850368652267489331779881665339990652942,272040927094223846230603791,3451190793743317436640961033374553588995973346743945090144436356266003,18336972174920491789004526869821461,51428098936341892091532322056070459473231713148589626069792792,6277859091757099336641625147593269802941711807323324200989,421299992220567067704135646012322268140477714353103737580842039326,309521760077504773130827807,309521759915375186545489952,309521759789221615857088545,1344948128933344516610134174673606121273379,766333278002964003490706999172965338461142057645160484,588077058089850242918679794960739932813350,51428221658716224286551938378157336245418673208196623781771303,51427927407601217946085968112793815727328942040220895857260584,51427657673417325780125567426957837277894110429694963603650601,6277859095410005925428088089132887711642146654009848936491,6277859090295240887387545739419320398733066413883295971373,3451292827882675417372154600521884568472212458729280337518893014104118,20771713137706170122253569954396273,309522645683363088961091714,51428123608936085717578096777910084829954217650092650749769873,421300394028652881632405599820848309670018581714331042214753089871,309522645683385090199992657,93544713905961930206492089818886400552007744895314,85080896392775852466333774888106899798,421299991999866755905588466095289522620898396497073405824359741783,51427755765104927940747989109828705438783771151975841055291736,6277859094312764578497563523366345887935588463379533806059,6277865082450348132539545133414026734726190748648608643573,12750704599037305821810686114253908218840267161522707986445632038016473979775041088620430229256703]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1460784514232149079069588547991329974868141562875394046636613942770643502160560567277845022435632006958070488025527154749475739633148962814689604414015544614472030161425776467920772327941147640077164678850875595992253088882938202499012594442548302376986404096833554189742398689110680436595799750213580200525855009540510658153881583106915997819758933958832219036971260984027157214079725509305491038594149459913620862243539858812665589952394634251878239524411561695914911046555284719149186247566017790818988461641639737486432956586772656066833558214212086327007245620154839891888994411974973170498843685507219048382180499474601398124681239093972914053767431130810921536749315343440942172478265859406266719319707564916947779922534557378349325915555165541877660752226644422835405578877689915574182832227020843853336415862411645395487719319043465542614346880152552630109255497112201504135370064462266955459286925077905437431199253955125346254740024260181567369050336547071272480804255687867238725823973400979641489067410044549207078992047136028822372308983304321154551136916849205636603628104904991196322989519761955356088281350884494301513639816394843574726251767400993893414144648933850056229842948720498810260445208833904225793477191203418485683602190137585853463755644320636200712707879696127118078636130541000869538005542309741937730728320680166088906814281152702754553275222368020461545469331358157008505306468240480985784910311022153991291150186497805549132055105757203391512511258400920516520731295375337247655928536419271353199087641567993658651775460283970305616828192779777194469638965369681393330817881299928964230285882344386650598463563143919567897714481472563751969466048648354692998923165652261063490092593392288702459409421408013493871388235079998430187617658256642040470642958921056142968405153227952323991422045380519915425707315392462854941781928586612779727166145834563465947560584209021977600140678863985947775690401540429317424062593936369316856369043809892383251407358855905665265110960351970934611114062789694657159652715397417588335544919113261461925112788736564541223296380666094233825177953849448992047170074514952639362827163646514950624146107438268790448027784734447813826352963622252688385135131849845605320595509509952292433394629105892077267133999536648229111127977113442140059006764499127056410250992460207313685941278163039515957081448852837398730628276194150017258249303961569478139993887214282972490892715432027230296114892044076544405158974482729944489820639359657736441946821550444966862156359243773219343511962841968708105087234044000213658572880805200831986346474093225200950522951125921314202135067520891860885079088465382109279797479260617982894848710936627969347553423585667447193417075789916794702597784228855154110343271007121427909126981066660205307242936548224584467787542480702107917749561370747186291028767142751953413336103759359387991475660736372833247334757651133928705337948560585130788)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6896603640647778808313998771927784,2505882024434643667563296504640,51428221658716955171175075020800176937049340985596620783926082,309521759789221615857089438,10304583293725074771731227631074207,51428123567030448913691531761750704893195824843313245851139022,3109815400085126236027799714767,93547390017165819449730389758022652766059513002980,6277847115115664762194405619346248395380561952868421516262,6277823170969544785498850625763408140425862751119033678823,10304662541230402149902887970323432,696981374102783342633197795423546388790249,3451274723917629882591807885649815040197748833162452837545452865240042,4209129131350365186308995202028,5675490061373899046581684136897612828585752694506548491892737793506286,51426750328292212436213510739815891738756108430436665600162809,4199247374209700395489915485179,2282725268539592216530195623371055002308556417986735844410010141643905694838930431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 23910173279823546180361589346647820444672478607602435365047277646054312325137512445264294341247226550770890813930148109892241202354152405772167639765246305810259815784239084828245040457859001910876414086619095035515707706612842430186663184799458599617952011470094110380666548474889297853203375602538235926186597080784837164810131955010452045446097212814588097514323101569479015424753559547773028240264174934166559952454480881778134651678700982513182952800386979786467799521937202923152107981588474345088202602675945456534332889489691209527207353586545969969301336972799752923113758226892645460106892120726052038218177634427925600563203233043928910972134031442572072843407938361522979755338191336316563966256548931123388212521372481111869911237767228133672744465538107065240832466269906980902445273093588086104289104333337205277219825566136999728556984504975780558752164312037467221467747286445971157837563069725295486968829007609215121733756734879486916163928449553889548600150004900689043432281105427485695732993955174656134513434991169241868811897964089493118463871006258177157646895518154327837388871125348293327199274592585463795119921922112012417663655277103614830452779147310140674474880160320161076941935757836673366351692166986055181775319436394822671019146985869650008731356699662170764337504255006191284282013373586432204649082988461716350859266872619437413436452332204884916892233323692348631056330491571210036839603531525694652537448897075767394880659208658844841409585367178699717971138149837452815161826465950731291139085706750761638859163564989739928181143232727573257262369213127874203394480464500428895990525993747146030421091108398571134017507934381348012218001871374317793434542218264728441420688143837928740109786026748084261625183062740238368674240387297091305777714241571845147417556086795832975973941838112892461022094404435920134050766153850549266846896412917703808246896810037188359240418926611594108057406289159521318486649502670077999036635562057369936910976175207823134502375597587401685095421857899418675091699275967294170893917977394908240103651074446457285926423926485242648391200315520833637513926135775202163775867389676245112489676076322516586529292160935662938613336838963826402794147915255057014996563354139040153622863846353301847326773692782749850808490673833016748900294085155333437924226192733855491712121921055351152015235854476316604802404485261894329959187246768592981935425417578584122668234645023078144239491182629766291892026340961750192416281640488280676898904678732613072623304851762457167352918980006593094290693489500287851773561660513946171542693680039503605403004834096842641468665315773488271190306674683653134165283341199803529314657710832195052423266153049515903136994853234952383970961166048914680817754214522150645161569713049554437403874487704851399690804783145234215133757630420)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766331084635389074788952579867517095897772335016885255,51426750328292212436213510739815891739965034250051294774869359,421299991926306969213274982228637406215842350169585691726037040496,307100218566832089459211635,3451291179967539375303599466061218195047946266948272546415131204435316,766338759303180795511276307391313712639105695485443446,6277772283673937836800515002238145564443824214840398232952,168167464004140318298998057034499407227,51428221679669773037946752495395864245884012147082297007848830,766335836299906133705439900021648280073066383620357503,6277862078334535447475809436634267652872551875335838678400,6277823172431001843117427965660871563361575349685119794562,3451269787403957907001060453726078420522495315712199472464479294766471,217630704895485827718135176,32470161148235592416650,309522645683349901532937611,3451292825472145736372430674259485523994916379718622491157368451546511,1897365583239681024589725285538101294383561729060878983782153709491805652042300818,27451565562001939152277,188613680544789860449140118,3451292826878363533911798430496554945914146714864936994803993344916889,6277847116212147823893830780909338253066111467027632143770,309522350517443509487975835,766338759124769389405160587243612552464199895146216868,309522645683363089766399397,766338759124834723619609407428597520388826794642816424,3451190793743317436640961033374564226633478340752225355566930177703339,500954137036049498683407419134532070325682,766338758411036650036066546114045093446288275165068737,766338759615276890756720185836526685878123568087612900,766340221518452861802915921636120241634310736192126438,6277847115116021595895653592256574628528899202285682736615,28272788547674555385654041907988200191564177884048284794571227609168657919]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 47978356215728178635756891564436262296443873408726288560134107724893064768565991604863760008549389686763157735716710982506591056996628876883309108047192705767326570647882953103562429414202450229195120836291542036251999295878352120906938200806082096404319310221143922897940444955706178843760656725457379496920064831477033412812960424690361125767660640103371046745620364980190133780808020664533821459823626434748964956966871200022117828629747393857151106670675047742483437056167868401631628747866674624908266892093181132591147491159253140806600615067789534334748176972081019385435599295244631088959356077154326329462410006347583384214675523013752099471213661043522825496802869796039476735945940498433615555138769164584356956329803315078031723418476523463773069494387542022768127883347386763274614938791842949005467715539371652014096809242953615252776281583754647016876211394328702648060351281817908309501492136238444973595647075554484579839411732319286763479511988716706786799719970594995547813528156266264894995832970479837310098595349321689624936268907990394750917618436799690752055469688537567098157416507084643964389983950249728823110495416232275440907062405914677853569263210516775598970753199528697825409822356421071134203382289524001491966870581148439657358983831870761576094780759660832120352437484790888432787208112141356181944465245006027882362062460974439415265545799137114776088136412838655329646783631227957954603908870790631897164751726427311684471848929419526982301700622956450621262125024872210969243772474843513580957202755840343384438820946144318620364239230231137991560791039840127486527886308178020252797473621549088323701893190545167328480470612416420415136004439103388974647472983191313042073186970298941467131944487680803670530597690395269360371008282806908939369600802459365175241767563148900577816363779188013789759334594640911813954143000766689597818888239549247724108711773683976151932665563360261504530516621582609163886529530893926912239620888004790531049797353058792793649775318062243911570718790600582892039900809990688852413163146103204553207056409682103377835831126093965070574692849726697539055343701169895843951058155504190809966573450375769861350689541525460258937747590316911435492682043911672443050068765007927443468238273261735361950902445456104337350188014943588282591578079365504017333818700002692467053033678150070344490759001747104967495073846329623245703248055428564053537333909525994269720403299069157929183640703014936354397545462246982643483359474912556685302698025571624562080962103377589786955941876502003605357840095870178968733108547825453370938201956547780304555727976987602534682670630709295525826588085733835208140965334902722278758383446623985295619195844187360107385582208722077788848854503549738930007089376408433804561006486026663910092443185981524616276416013195075820617424414167280814865127018522244655706556207980423894034168564157738)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421300393955045198608433513050272778302466997546480091500276792837,35273525723131891072518,421296577035843346936215538570363417855428742126043240491187093040,51428074524179985673474075995934858890626275209450047281741361,6277790243337075895436423829807431698480347326651393556018,2693845784153945568554172956213,231605493615372340764366870818034073124225258814936265752488430794869950561863,280499275220463577755434568,93546810197790657653528709829347564038404877762121,51428123614927877055225466016815651643329993251233033113484877,30586745259802043801457001245654607,4248792775613703617042686033488,93544713905961930206591137111287427294016407256657,421299992245066042444666010210405896030865594783199696074590043734,631625222361430574600788342190643834666583,6277862067372291896589688044084672527118603766200641437273,9655496677275328908412272786718301,309522350517445710927609438,34075567362503164062262327970938463,766332913118111172777373661983410018747780991225871971,228514431472867653446975077,421295170008657664911973047848306637998865392348366106706757205608,17850659869133548515177047356358252,2535592585820304750312342208129,28272963871259070341872869755094824499569412737703166579579569154725166725,3451269787403957906999598015435669113749727706248904561630025983901320,421297581372121008805137752296671131082055318502914354736709156489,93547211720097247318855778343945056049192175582858,309522645737428285728439952,421287938689369804277461063644355660039259327635998572504708071057,93544713905961930206492086191518141494603249630866,766340221607590508382589594017278146800277282719448724,33059411727627567546006,35049261689694742664409618054463227,151550166658256470671679849866598989601,2416744297419774144188091252536,93547211872543747699436209975536880178624334315321,64474454409116213820670880206522466106,2060180081139954184440602869564,421297581470203715114049443666702413792271568212099585818884489022,93544713905961930206492086191516862454712863833919,2109704938332592719011907387200,26566248156187234844481,46449475634423288828345320907181107749731933761218085842441035798928536548886661567559331702802945252700209692486,421299992220591018794172622985737480024076426636299334994523242311,2387028893689268060276178304841,3451284597346806391627957741459932099840752130188319776033112071782218,6277745334313515002711805279429139773587697751540645674827,51427657598579671823775084040616139830819483739495835276590924,11329932922270741581255285182204738800974610254,51428123456270545945754055789379465318628656736744678587023183,28272869511440713338970207499011712904345203283461310472534470613506899849,6277859094679567257303060781269565109591472527365799067618,766338757518985062029273149215307298895035738067746790,3451291174141432564919851214043601525193317527084439693819582885576681,421299789955534909508970580493611111668579081118711381791740444656,421299791328662887842480093809425181588157299004390281753247793151]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 180614488672805000218691226784074645801634830477681779575393586092893921958433294245125330309523197028767900191405118948922543096220084961371045532376212006110319534968560856025863959903208177144167439846050738074890139672945244431686187126406560139389007760453875530669582294891131754904234639590424791986514282988871195325602314110740675176321807020823305426297599524002321084416980856022454021043601046499075283047081362963769879174917473573398573164469123262507433111677286843232406962291200867808194869023325552915272452676323297635670988798465665267378128631253653850192362943693120187562541954477085341809300528145269936196957521489359403243821800905394882698493971296483776986770844362342645041617918924374922819370656034472144224016989005045940234031425560922459300645583596223535495042377715773431307009521980019895625835875110812362603387470898421712345620712121823766217915984256474644914240203602970488139718889787085803419476885227337899088090841420782956508227921006149478865312427721534342248857058434560856792451358321929197672429347878890085943832924725877166872871385077187384003559990562176319169123459049049623155213556367736278229380603040661139795492673412918148254596342216310345785644887794566649585913165776885922178786368004989660840056873807354691582259970674555717231170986990666103567540864993193735321219258164539842881672077440906707531563907515998604244328675003653987868003230392030503840165452587562206233009452788932236490431778132524731105777595895560985523582090036994688847782509799088513061439201553530928102258868482722639877423865079233298433847368011403516565834525795616173473568892885631123509948125460515630194588971552985685898202785876603134430317075679368169953516958639706683018116734410582712633777899778497634735513403644292638197396873100986299917938765595474843646523469381457994048268925830735936549971516583559571676570236981549250898621119631944972040758447960406733911333627994396328795365727682085108174518377264501483394111071876832185920072601049782730515105274516577832315735820912064769984661584370634222405998082142436077104978362613758018285495431905498078906923384579689297165141180063577514421104479857184261585810744644855231181594564137638854601383683906619457630552686504545612546553534884138699119322688262440089207702956625162585739108810278206470358251568867845165557241024456638278774285470382299628599828487668715104405109671225275180007664503864158388178696960769799175137038357809711791358364951313853371469604132296751232826905907352185450598822238307076721221213786349294702800848091652583449037214120916592137487189076997738546060620725935109496993084905425625548444000444164435491729033033710322803631294900385137703908568840716503308428851217151242670124635261963041987117241013262540062964398232067829754427099072353857554832600318560479981651329277818992597266296904560973131300893236095432258485314031743091883738772524541776396621586465296657141127311846717533556268402229751418185255136964505700775183845773587026600669621302342951350323567878230116064)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51428197183674668926083995826345847361835607788595459401367553,34241282729120212598786,421298183900288907117567019120325405767294353846790987346114691076,93547211611204231204745257472276471708911985410064,228514431472867653446975506,28272154982345256440962752785404549941922028663932644020125062198656942099,275661653156300639505399828,6277811196885514981813781266970960622922872232799928500247,286549955661304589926711322,51428270755446406799184249782248778680905190940992658468159515,51428246193615405322472435177220510189072247108335804716859420,51428246193615403672195510420385985929466981009303669935882269,51428246193613942170558179517467782244634264726284014003339294,51427878379718357590963727631775533483415458107617940698742815,51427510505950166497885054192489165790187212904347551294472224,51427853853795354771229295579210705544123313968755377798823969,421296978868443102110614927148086067496458936083629537201288036386,51427633057697468861324834941852286906214686859359230130307107,51427853865776745194068037702644513802731402163894712786141220,51427804813938047062785828112105836734229438169103467923554341,51428221706609633030979714785700470258802472268574699048845351,766318296317640132252232395375675903038662277951045672,6277865077335092401881384919760566658732632806376735162409,6277865077336965686258127060506338100867175279927382949930,6277859090295508360214322639111420878613785259399720648747,6277859090295240751271940271633722449994513479061648883758,93544713905961930206571330070658861165637556158511,766332913207314153571496154549552891838374437249794096,6277817185387938705523658303212283378854361701123234381873,766332911869269441659658766057409795479472746890969138,6277727378304577177535689064025403373825453219029666152500,6277775271713589344927560657208955338223784883430041763893,6277775271713232511224318598777371486420007343939099476022,299847992139194518105276471,6277817186119403169815528310656537379996867969703537459256,766318296317640132252232335938837391263507755249877049,766340951644725435125791259948418577576169436926623802,28272842543269737694708557669006453463270648391637650752336008152360599611,51428221643752273282162223116185629257178933787598563791257660,51427534977982853444432446184121039621667092925848615057276989,51427142659124391776884706447282089102614744674278619914715198,421294367250806256752409460629275726836124350055664274918641942591,51428221667685458541261459442286881637233676109096267378245696,51428099056069567857138034068437735428199325490963077022531649,51428270755448963222787558076133583603991858073254350881734722,28272977334767715857418863289519229945077339461060759038393434453963096131,37487819466750417223748,6277865082450348132539545133473463573239623375172499062853,421294367201745450280409938296515925446756050706653461782010970182,3451291178963252071644139671147509449643989671383017192399893754724423,766318296362257958197234558780852812936216192558219336,6277679483799617193552411255434713025126321048366051934281,51426750331286464049581353004521159198314508339777393451778123,51427633057697468861324834942339114262766969686088099206447180,51426946499695160943116290402384123567700425826362078461870157,51427804813935489434920499031998910945413358615622348147441742,51428270689595160946294403484793689292208791776563570348048463,6277862079064483417534048224901132341278017984430146502736,51428221643749716546348482042872159779758725634586151325450321,51428270746467670285985273429998586221937677505568190693294162,766318296362257958197234558780852812936216192558219348,51427534977982853444437900008129376638143514808325762757083221,3451291173337963542790356076310742074382574663091550419403109331026006,28272734691963934147667868760779410713204189447022467282808269593176883287,421298184071967323464554430206019315192756144840176226359162880090,51428221643750081029706226761808323729929859363069079892443227,51427142692052023978193060381692875279730785540139913668116572,6277859090294750134877572597924608664192515215108517314653,51427780294009393208564094378553402329282500269277512985919582,51428221670691767587673423881704670188116828697529994597285983,28272977328185697628134039120899353214847856281780840026328292613984534624,421296977813960450527601717223143781329453649846321439198357667937,51428221631774902791674748188447775536754987622441822010654818,51427878379719453717191725808964186247039995319882682648150115,421299991705618630035159540719444100941545301032277971220110426212,3451261559077530618387227650490814910591554887603802777053183513903205,6277811196886094801188943063172640551597961090199083991142,766332912449088816821454967737338470568330146046460007,421299992171497267150703144708730171049270814468194848741776343144,3451292824065976846973995324121224944856520975565506771951517464707177,3451291178159684969800029116489593469263670750334164096204677586534506,28272963871255856392218578770408690290387552095974828584787335145730785387,3451261559077530606406933175457773828079298164291893221211660904480876,51427706617483430423990036142996417469144712064222824939044976,51427534977983218953662593626047171435544253527123468744048753,421295773493228504942860213555539856217424128665620249553917100146,421294367054586964414510612975878171307002406382901157008141369459,3451190793743317436640961167200844062598884283589371903323592244904135,51428221706609633031115830391168255856751210821509520695935177,6277799224264503380470648893601358654061282881907644088580,6277808194960973498177599031617181937931368672622437384465,421300393611733275668904119625200628945276464248928775384834949401,3451289536270836372797796252889301487406919106508587049555589122670886,421290349194524887941101782355354105379782309102887245906026348851,421294969901531894525297924583133228555787895475746453025948352869,1328616569487384284585354351132468401586560,51428221652732836583210328814917340019406541941431135249023365,5136291128030886250688343835157220215113009806055737042270665588523399,93547479220146613572222955901338537492574054564263,4278474325141597772667568865704,421298987565401614501091662023576138365433499057655186160660955562,3451289532655103179554820297583013926480079029322181510436939248353714,6277865074413694802653938856621270006815337460277446099379,51427755732176929784200044899994397981543648642434852265050548,421299991705600672930943030200227953053277719262643717089363673525,231612120114242375581510587023291268764128929237370756774706542837010580029879,51428123608936084290308624006381801889226891354719398739231168,249919852403992775761147759165726048706,51428049896484949892319002030648293951519798041569942918578627,421289344858250220323792898353040592621778813804320625456991093191,2357290526124168016922218381769,28272977354524015658124695910105594996847635248383229152783981960209285580,1017791214406245908844059823295175359290639370769023438,499305107032317927720141266,20446540870703805225507399933051347,51428221643752640084841028613443522546281396744186139334066648,766340221518501862463752536774858967577780910814577113,766340586893736967958919156990210510139599431436517877,1450538720593314993568356885829399549587276056664406710811929628839552368386552959862263398909,102812666878012600464267778592006073170647079979109628975614198951213975620227823176060459105250853375]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 129576371753384927137629187548952115061390506414868061368872664895129351046234416317297601171174429008652212512607887444421542732612996229711771129231351128676752398543746033735625280098216184939832830071196588054976497210139688693159152380289295211917989236669323358324492149225656375671411140011896965333675501315940887501512038740997047691166032224744398337842851279561040102545049842684165231030591117917319154560941608425493830694310515201191340103007334974870037493138126606424129808084705880687203128413988883370558728749298711520452671419015145957737831667046499401384398209769219396386868662050500296486026039942438526503104307254061183949510675263581672306016188422518544368016596884190291773134214068877580649239765742630900542864420531080988555463347549412291533758100773659791928332944781389568990589443414980911925893141344730375461946032582306409966383561900968988617435835134667743874238135840670109041355731023551000552036173028906579961188420182732401662109739248264979081832843961657052601511412880477817029656481800461863069160769409612722591931230914552895808878735638490188226458576008867046308634267369836662064590796581048576949192144773045541419598461249782127959162433866111435289604773539752785022332535616005847849685974721489232145162973277172113578289291776012316287125234798723513307356698956049491327080358695494578195668551449620340275432533547976431569556329081081827715760393699804632097398544600668169492072222704135911894047616280191625282738403924181084157481532332059514161734537486949975182665926458235579693909893633012592413628253175430380139869601153113000611776741841209878704215012418721732771755047379208029251192353686794819049780313952587177021219149837283192120553059360796091818988364206799232522198644178522788299580699283121694703168748667396459454959572439748529564497001822969621386748472407183836447819764360153031944925930997111441792462905127518198955406180872634358625299297161532754609554115568854088599422626682492361706005154718395607345780925394769772930689732148087118260265644306578824786403038140222431498529870519024314043287588009302694582520689542618612439341786854700316786061328144838910372224675104953140614399036828211430648679319259167841142189073162553249891951301936756636549386916891729295047899072218509502390281482992437363844239016107260931782641337914540043158187057815241753802707986697625670037599194275331816687564981640898552338325396129975591173922575077149865088095710547809027263666627710017199379492279487975567931205121896642703705477379464757378942644727657517015497007391459079385609120678536293376556674572216579394760372415013465868154475103290020442848723798640663735699584583221128567771278604035373526521162864657517507541815257000001332747852731425553974448595244096932344194758996801776444687326748127744034341865091756886401418979590643233314691878980207559066045333429280196521463888544637691336916410407701669462724345227536913151923642723293065979316487508870923700632916454849547410454097551458861317753712528232367922845824088307515339128683176264885876157083130267328551265100661920260129822274045074466508892734888301935503261343547734379769664475885653610710014640472561255925810545032486645039993255209750684673860234486048854325467952630689974804340188015914752286556833895729505579763127028596684071780099698540726518334775402464277941564594518972024595057252645632451303110950)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93547434618656216510976672829459198223313370792558,696978712644440504751394697443645699277428,10080231884166537601965803716512645130684175747946839078996106832468102691265443959794759735853690,6277865060527645150278864525231209927998967550063575777917,37783490024808610644607,275660765694750343681983107,93547211611204231204745257472276471682523706344068,421299991607514970542292033603823771651887856705029749019566850694,51428221703622689282692133931927930717742945864812730374341255,766340949771441058383650454744974224958911028548518540,6277679483434107963409623168919644539756810039144496939669,28272748132439533598233296475744638297705188012493819796043388673081131673,10304662530355677691620838175621786,1350395305665283495510594019418558080533150,421295370875916191537326180710886141725645141150787778703913304737,224885882910272572060254912,1350356087597945103474522778592713399354127,11062117069602366287664500413639006307021013785,6277775273174734148555221516981056319135911931482887078873,84415795537790888402028072233670951903,28272896440118173365079715692414505672523096249069434231749661747955155940,51427534977982853444437900008210565709769265384421038667252718,6277775265867047539603570658930744186022360495107691955183,1897361962085974640285557014122750299120105627996777580699342560374177296359932918,8544983083797454411683379710994138856175270734747054531813388814242743608632367613768102914311167]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 75622875178423049537964151418760444093504605587338792880100448086615857274255453259948515153850911017700412968912356181144638322125237555580649520937085142609990926201523918654958128636216474897950321725953065047627938198207298240053588526411850149464142133114530340066011946535129798693837650699569265090321776504642694466063844452575362030381858667381104157891256734354738776046345687682707358832697699472723363832863795227499449548015889632730060289786465553542359959862499443642498059979014082303092579264138415482942548128650966519710291890742794526564573822489000379529787519586867980107772754231197247749994362097733669446408369623098302137408794996511071808506863102414145589433656586622237412884213560961665465732868685005097527599200076327017176222836861432557328001056249063676927023960755917092510136314552644007854218930461644824039485433603206652642413272187276781888235832608332936894084270378302259535452914513254391351497624677786341882798609940480214744325030410232830265816319669245445148781295686442996203622222247428460009792804603975673520926574308474923519558179334599814100677744107658009965311448990394093198935921567836645159297228334661802052235304396487956434894205839697189563024695758847171641188023715485943646537779286110995159832494439487115473678753355181620520591305533844953764858285009049631129673631276001960368504557095969944136426944964425597749732621329831838075788751258531398457992786874181559789937490179247314394477328902648707721851503253723203928608243505462341927316503719565114105790028268194465386665408339652588013810376942112875594730224611330723851876208260165272358848587001928923416054655143980833771450181990680510164436226780219929710240303716311182083696768103295970978685226491657934328568920448722111188974470129155523873499931334830670271189764414623174695962082886055058357978115768057735677059092296461682613387909357546969208211841964891106417343122331820087793613035780700731606170567598218539263077665390893649146437975047126319631918201373412245542811853335679039728098551659779336781282866410776348526659708659951601896000400719878537080547116685227372244761762450340465688099695225432283014196503156068512105637884420979309814694269229552316729919664826856448120103598679504729036670849636143857508716979424816784011673391627203788473397854243411282847933923656376119155395987986710904101600428347228659629414738522463611874747832320744167593246505943863589449331276800654268000867675502478923133909124899686295844584496841765050903113498865657908143459886316323326827007728340289627042707871716705905809890378012487022853516411894269197891555765682929986677506688050120503973173056508881574578595602007917558590952215700647627605930408413185783998131261133168586423711876759820379180244408780237929025023386654601016149552715971648588408255499929025558096145669798428684901752607572689181863035351238761371065143959758072981698287985286718)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [25680462072491843961891,766329988509161076611763927103892558757461831938655271,148888627205600517945539545585414587435,691494980519578966802372186125661133751340,421300394028509199579250308984797615449965475765733832818553177136,742384380307689552066494459898543342439295507451364422,279820667696832383607600020340551238738,25476548727341071135821434448659540,231612120087246221586331131001398602195592270683747826425921410050456902485103,85080896392756503602561770654429660272,231610352997525467147736299829604296238843596925983250244427859352396492096705,3451289535065583817705177555914420148693456280307446533547015838025043,36602375751213969360212,3451281297297512693873318643173996639728313746447676528470723705357657,15542781572686890725717552379832924557495070508364268306687152307481898895180219041142,51427510458054199590210712450730904116090891154254176421987704,249915472592065362817667309528788977018,766318296317640132251583170080919715455834097121150455,202657471225145348544504895172702773914244450353450825516901883418216818853375]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 11656624484221206078187466402526199623893028045961578554682452902062257591120474521225712234996288260444939890793544348162271914763658124781542011090960931296162195228797422540079545155285519447275242747337518521845334956626153946717333089948976965211237065990799211247079838823156868156744522366342384966198479739705185839433363139470131562886569069648441235422936062545681819621727614912881697652789888181547500602105386592596747593175689641624552500591760390251476889164245218058270627024907533185167816133713692037897122310808794668497173032986708320354596069559309297553568982992530767943337205281730410581272663673256612502609880936975124275848861796580631203222407417060461180672937935204580127044740681294594452482143146584462533996016337618884011400045394345644015444839234150335133710376725157015815831958364096878991952068396168516772753260543144198847050165633100810753378977155612531086077743154559590803562855068402471250714881905503707653908482590769514584846954717894921148594193214277799422739587198709961452789250248920367548447679070718771463224146023110099703234447545160679771196073586654556193187624991664357396863349854091357643933505946088712291865272435756610659709707893754775557511420595735344210664181795105389005267171905606253900619413187851241998669849945321226146355273633650640843401904732913838135769036008743185803461382039612279002750606868889755446349446786219334182722600802427608579350809917698808084013878311171242171279807427000422975482673709850618237912699822572006367196454545249262877603310412089492461404728125929392022695861453929499388494833715630489499621419942391888918982414453779690142998269834721205541525825416365646296816987649012215032438039955228375821219534318568895944246577277044955772634094299055929441764677747797757884170781528168227960003852013063928467022016557446775657607398990239877058700449583829112131202749414522262276031533281404593223263171224928645951866492861338707574517148044670030974512048114365478344637886342617653356067988405111961308579790287376489631983597897978718802085144806480534212421650509002072600660913423643967301346276805244582134018045518388329257640725541800164085961822288494227795126387699806193497920260412514766760764256379052470436621959375862301276238469070687005908410879920663308479984558870402666181645512718953872963174754725206470802755984791297959513508363698760303209629754471445690543428560039722174904489704690825833412479408666823679715439226187677137140854777088502161146150070037304070046293921495866038328388026376963922630033806863326829400746840063531555748393795134256975644125111990692299309870673377682117790595711380836321495887749436578786590863844835767609538403721934713470579432667631254852840534893924579098327516632354923479447395432033153432466340400758596467816344096039977602388300490614130615453420910413040)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6277679483434107963409623168919648167124744837375821530696,93544713905961930206492086191518141494604324062863,766340221518501862463752536774858967577780910814578321,11419032459223868433409678490175398249940567698,664272391084685109956017619599946867590805,51427804813944258444744484449508133054409656313740283742701207,6277859087371836063196560884009805141633039769242676151971,421295170793382193571465407717546748164080290096048400641060947621,3451254976455914842437278184925979656451503094086334281849061581965042,10304662541234239306888192411355066,93544713905961930206492089818886400683951288403967]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 42093104352899991178848630232596298285010102719770153438087061587795858405546088667882008624271952025908703318824965963725175388856558586273062397034283648653673597031974414016020231329027499666783673340671589043524807660406626905654271053411475727877511005583125763635488373779944170170668656577288430290652042371855358849040856775003617655122661869137018900030789280258717988081978833162057310551999104718241921607303842529694931002837969147617226591698063537902777918371424034283030409862439724785474178653511807748428791923312367655720317440185916406812762841159008925955489337919765556281720526003239410990024499048843704703257824961495752066436073259984858092438484813601307492347074661369147774158582836123835349576861576449306777560269905772487372582480772358070520939926812596842291519849607517750053260390165208702045284940076588995038793066285492898682474135713024478687689406882664404786947666244320934138328068568913552980110070676367118013739265319203272215533703059763612141059767705828935386530759760881603406532300782702262472609748642638081978710237601881893834203613202214284721391744372314484173845532096384863969589627644860071906273173159051877696314115203536988616738374200074999985566860689020366445408430749998509307266836150733483482576922352617768543450644645149775188733172038874781232333009795165710435796659146554495979106074375503701173648111928911555972666496545518113668989004735637952401714771757162263083760717414391290569622254726692099904498795430968341930061510883959455580887326178692442333487197270350618862112279951593526174109796697439336158947890677672391450618044465980094383059953553129795203393000184082477751756030405882061906704220666511141545507791097836054079116001207193171791548711783240072666228229586652775180998357461285313591091907020868622118502012445089390599356866617510315210420002197887590694614196916013084769075492860083179432687347719791460110776396381806196349362888862834311125124079784568908387281306351882507464353895045063895296190476311195943033696955126788933773795689615542691014405764289077650771765968800243812212954767150176060493410029400422708478886548159974617458680608550503614504872697868728358174428259654278181744205669161101531972169025454496536966288055299810372614336208668114672139681194346086021949664033755813811838648871015825958343984377269994903497485097108820350481434856356966648501549874683544419318168254105373490172474023878834189394785538626892106433656411242549377269324255315951721953692852440532531674577439976313690012104848914437401858753529526127773439093385332466731090878441149097811002420307787204679332883453365914984911135064746990230536629531000379826369272574032046128175067097937920725598977279768816714482303775808787560807372767777844102303205442389656113544938436239620250656529569741104803896553889450673173039800)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [11419032459223868433409678932969531317383776332,1263254437762058349035416018315208904067154,127329077423441099772288425929643720845424269275044740668956287011025608640341706015131733,93544713905961930206541619509716012107209698101338,93544713905961930206492086191961367960041855305820,6277772283674250161570828415807663351286999300355642542174,766329623133751743886034376188729599585193692990195807,93544713905961930206492086191518501980487680444513,93544713905961930206492086191961367971036971583586,6277772283674250047233294430962127064204421326929067952227,766329257758342411160304825261476201102545273964906596,93546408784377748959728697375998010619421712107621,6277769289787967568917078245728614959890416197600649070694,6277739354579744291066164240386958548670382974779262421097,93547211611204231204745257472276471592363752867946,766329624471916239843812866484148628436108890913294444,51427510458054199590210712450568605215509014678255117294651503,11419032459223868433409678490175398248866334993,6277808193499115027143454054981913253411308113475562555667,51427044579409776359997771513072351522728334875286320776136981,421299991779187397290149668162448403224670267328524710985711667478,3723869935610143257401710397719,6277847101595570245969751371008984029096754362899668322584,19959802654301111958844889001019673,10304662541236600490123030164850970,51428000964394389129406284344517136319122045669063170673002779,3451190793743317436640961033374578185555982095384097258813077912471837,93547122408223437082252691329403381146252287068446,766340221607530616027312098635145204159437963477305632,93544713916852960033483374641001947685393058416932,6277769289057261351742023847873055614230878106778670123301,6277775276829647902412867973354947538588590824026346539302,6277775276829469496451279728369815252842409637134298695975,6277817185387938705523658303152846540342244273028853057833,51428148134848491223177853524745869756717585872653577090418987,51428148134854337229727177136418684496048451004732200820590892,51427878379704838522396119643352749263757377019998318255065389,51427878367732217109381362937428163114145586522976918863005998,51427878379718357590963727631775533483415458107648727024322863,33797732151842458159409,522274697893261446858852658,10385792145795233564399451903838516,3451251678215505441073776072383585255353891175266599768975997903751478,766318296317640132251583170080917058025809173330446647,766318296317640132251583170080907613220785840002091320,766318296317640132251583170080907022816871493221075257,766318296317640132251583170080917058602353490128193850,766318296317640132251583170080917058025822369080592699,7700023915606543264524587047573234255558499101429172455741,766318296317640132251583170080906137229014378807347518,766318296317640132251583170080906137265069560884087103,766318296317640132251583170080906137229014378807609664,766318296317640132251583170080912335479164721034676546,766318296317640132251583170080917058602344694035171651,628634167647029000315634441245653542045228335230352720094148610373,421287938689369804277461063644357688577295075691408574961783818566,421287938689369804277461063644357688636791157471483131273887402311,5149771101364461570585677342684393816434510533090924715282185315600713,51426750328292212436213508745649131883438499721683442112088394,3451190793743317436640961033374566882006246524665388542698575467432268,28272154982345256440962752785404549941921298259473414191780982375654017358,7700023915606543264524587047573234245523362225745979951439,3451190793743317436640961033374578185231225824597130501311566787004752,421287938689369804277461063644357688547643759640928933377983564113,421287938689369804277461063644355254381134717559590858265044371794,51426750328292212436213508745649131902786920645720318952393043,421287938689369804277461063644357688626877960142670830852868327764,51426750328292212436213508745649131912452719392434542305134933,516739857749186989449096536831753707339893456738471785920070076758,82964454214353807082817197986441822227752209629931060371310935,1230497056172673047114966273988360001304220672356791879760266947322766441804863758022287182168,28272154982345256440962752785404544454198974025320924684297865907904334169,28272154982345256440962752785404544477462492202428092677183428659700877658,467374721029550808184447461355033191883391368480163769999944108379,231610463452417088030492822617495686843958291915816775771031893394763860592989,86780932069468908987229357955752083408741851444354834649368933,28272775131884135642803378519669597052977938508154303222085456233842002278,766337662820026536623612838834086073937624976768551274,51427853832845459907743170940278347553044732742840181809662316,51428049992276517261735447707243402087843396951722668582160753,421298183017493644770308379144548468956664310480170520633704630646,421299389128368963662426864649294016387734226938161271946517858681,51428000937452337552841677675381278547076395435265178813778299,6277859074216938642900512049844716215437040521020049901951,51428148134856530954048690147429322410901173459310639121353089,3451190793743317436640961033374578849845411886358004526530601885157765,28272154982345256440962752785404544493414201955097275215105141257024752010,5675575640265614936530602842539368666405295399572408444905191400851851,630279672204350206357789410428210892550203817540456122632589068686,51428197180681513572830306649864671109032324687834698100951441,421287938689369804277684141877735798705454715881522378777683741075,28485069869609223145876,766338758901653044403740245307383701153406786221820326,766338758946254534800801491590455137698703509233781161,93544713905961930206551523030030295112025495751088,275662536672268805509138865,51427657577626488224771261628059500929127567160382819078162868,51427608537769180516327794160954533069519009692710317824330202,3451190793743317436640961033374566881843977337061568108814078055467483,231612119844614925087343308446169034388716331642555220414803540264947203623404,51426750331286464049575899180999699049944948760453528370989564,1897366485767085515685674881907196402813315578018974211270670142816424875632544255]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2688657408374237197644656227918795879171608425052230283188897758126681202608170113570299555542009172936370448091936944952354962698433912567697331728655113507459052128744356397844865468031146195308728628213126463761216150164610793458365788954363211520030331539948613295981446411896427983149698656296589517863572665452351594733226015619664282103644906749314956538200121501716992873622171887076541848372690302682158429266123134932204603712245963151015095964544339126925283069198015779959179444360043134366132705547789248124038236358796012196970864259338658104486086105539140815127933870029814489679718385975088842993175981914115848142056042968879354412348744494270749601811843561031072619806627799784573190000821100611087141679708225992216293387700035517750206289533116649748238231732618290937648912748836874028366453427702834051128854627663229986564774299859827575659005811133974238333557216619723030751821238966562055056066990345699923957074991085537099100720839937400371712332697849250992718753545355931416837067324369807450741797035988818293434055317508611781704493309324451632475617748935645023081610772271602618114015780445045482992793325391352793721791181356821825740255305600220427829886933899295542348431280396722034021667256318697628956467378056433985699728697523773684808088529286604593859099617784572317979156776183492531564605861101756629210804251319568874940309820204052356779647830701168595098690955901407265348079870997288083842439272979236648893000698333059754321959968227570190258544937056234927651687082216327762524948002152816601328015542892105431685861398736018634187452999146824394376594786702236231555361451761811378904211254172918675235308769831270015814168871598560959549707797068146382132425986805538506971677284864542459257609256844445106545576308388677627156967287404603160912002257221946614975101450862622438924279438268446975566427781052463681204332903423430314381151746283074986859080127170939003935424053297897323390860893998846811555650695134148599053994977156990380280147022444978683536906424457179756721635828635913135539125392187731550874137458034688858575096700008390995565208817852280858161756100603578139488709563090370353518352556532000779272604814884863126788969830512533274738448506056227552448492683315456464169502828271373741049205136565672206391062714304506574733054081915158914463807608057410453825651601160264096752742651651392856035667434536450092894609202738151446551278382480077282376128353589327760143796247329166376064373725742546926722810548826314829934159145659628446788324239668592855235953640258864232596897876872115838769695760761737979855707029958372931478275715226850230759994175067502602705679880170780297043245505985760598013597964966608346223671608953935190246307369538236028457229247477200813941076123247978720996254032442819632007027069641312514804610372997009037990665013489459671957758244486668299133340755911341827006573501995034705403306100589770657707716766979245030167066337886034744489236362358422299366691677786867732689690422203447127348204762209805712645167955029648185256664046193865708217671933773812810319203088716954999271263688285612661295535143585563891687272062307673158820294565771569377528673435119237389990994219656140597208687606616443379796100929689369060558929465081110385237895101759332498483192389911082375729231896725760352924826824645449995031196235949969473200166)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [692808845382556035959678239365390211739547780434532157439836211726,421298585634731120888198232810626559810626441322159601597837396496,28272963848212364052814141787436449307719289753452026147580503461832608291,272037975254912675455912508,766318296362257958197234558776016518893443211387128529,51427289778696680411445256290522827393329019868506823153077020,28272896438472668807758509650482614723343855901881937095999556148850740158,766338757518990508541229405485924402079692313383586776,766318296362257958197234558776016519235716783067286506,304677201370947185488088045,3451251682433791367039587063695939907765830428885506390087480747936753,231605493615372340764366870818034073124222600115407181932731931088719732067315,128285918066819194714861400238260145143,421287938713898713494125793321979194862603835655952982816127372281,960966705306494947012999313028170066398395104848337910512823280695279767863639690428004946514912077302783]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1099555937420616173028136878362298244133030089212990988500976572671103665940559596555501471590222318332291086182913494920756097455028234666535098077274518994057886059713324730926935156784508327189557834241901195755436830659624947696406320891489709903662502550851185793519253089292700129730387227013657133550394171977961832388260352020516703031660332337343935808932956634324742034070059788548310125538365571370048270721075858359434387782576989146485170676316877041027427445251308456867282110141727502970834246665002863505745052430398989909087979506827224917408923265222857030315804236394235404295657758530117317429565729095815887750184800241382034821421006499300935886296541084982304550217500302500181510416660041105657267523276866501374945365853611857885862033601234507476356678738665871964865733716315406317122669981636651367997600592085489914994147544218703275803145104083789207172340397261210673779639654337848365412159699008047487703064336565219273178482230514944860539120539335892405426761988430716686820394863121436166220896819578627241174508284555529797916972390369760089455961175624869073248485345516689821601092407979651483122040056107520377083176876563546550846560763329950520708164162734283961744934005672092020856786336986373313069169615154145801648938407624914662430487435758684129119987497032404860433874338352387228795367725093837225404386631708254833727931137740390257052221882130089604553848744939613813572720976550832178282875916046127147812393092938507967560710935885643557748183174417597860531166764760005674694381326602113218615129094109151119379936994371170959385906500161806938162347554588343611534670049547054020571344687179466737878631317791942462324772358627604433688410633893791390836364966399075973525609577495118021048848753404876842552718285865754812064719044817948763549360435606108677857912044078185366684825543042873807955977009460877871232898538285309241494302415580790004727560919934463972161431097637937506642406716332709091279102436378794022871246506725118101791252186147693976075638528359062824127074547006886264422707640268687948650770305436696417738836825766801319916516857707309053345515441999547434980973913115123931456473647037793014135451683107675458397308466541116956595155404702034883559704266786049527976642033508633723964818815430779072246910111784073959354442220688218330798503331957017092786349745625053572829594347836386973843054014109073168239955156658578713806124895376843960325821456366498310133235819424610478619847842006562790221319310748877817211404960941356847510529036758466451610960371395985225256018012521843316804624163264061152704121805327193808568597036276104015515885869786273341892449436802120630230515194169420997833877318903054329687028749613083496935131265914663730181474813158985419583573861299937505522961874561742014155437342858780949625653344146178403491681051825642058662409051155014829)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11419032459223868433409678490175398248866303405,421295170793397151675169657879052566166756766202993429172702334383,93546274979905892918573312972109020451340455169457,11419032459223868433409678490175398248866139570,11419032459223868433409678490175409246130589107,93547167009713834143498974400839926429781159497140,93547345415675422388484106686586107625469300362677,93544713905961930206541619509716011909295726054838,93544713905961930206492086191518501782573439012279,766337296017347731126354945528056140172663466768125368,766329623133751743886034376182684379740750112409570747,231605493615372340764366870818033983861346126509268220024032472600035830844876,93544713905961930206492086191517943349415933038079]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 39701049163542378706147441232207892899116514265510529430079362964086395552294532854654797576000606994381329940616525462981957596962930598307935733235708784616765351179782398244422147941865742037955522456276501265146316405101719378876304448220153976989471195256586159895262355726306137366779544892407557502593667866326688213085766251723274243886613344077916870487231229949649209139809726643337340245215810183753675394607417586077940583659459377060507473245308767307896202505728468545796625682155761634074471172788491770221359332487251566685548559465186134870061498328513011674877044539429432340131513949911406445516286632732004632965626305221470159972933655458544818645050723801769570262272425546071748230614117478397696077082304153153108947180721423547675972139603164607222033826109993694864275687497043297400929543140921799902516885040532723732288941629054545319314182998138257986190215233063378889703038247965350171463582369855670808345032934309415973861409267764196328277560162244892410510089961578425313459260784688698742526726778612160021989499099816853981557162875977831309154369588241805343686971181748149833820168542585072785564867056465662127024072383625819249346154031706936279417945689531004607077700950356884831927609311109775643101087723925820996441223877346714048914548141406602761796548495575768328368338795417827878200304770962127220137542591888612178380836435912727650747905838561413550047137615908205063755868375363749533530304446848220016166606247408686178020384575141992001998589653405017281686697055145044024462617802946764885649272701470999764427855992992904305598216098742161571154327248258443621652652212167861828336198135054698407995933278583585441479361358165599718834210393308447256366152055763517942333512797838941181452222439634574758862923657482584300204482425661835251038277607680485393924435843000801453227967655817859021082003551110581175640561162339041062097076291272344890200064560789381674140104386269713527425305148176512436862981899145000458025089780463704193737504615483929184927783081754644821088854488283396541428296164221511238537762777702500393568613281379215256439917786390958470172904864074294048977502695731284799444983478337813093854090506995660722428999428624250582497779467794495322202657185059754500011497559899191598640246566598013686850106915820595340198927295474838779275775997555083949804880495179757382365969244281313411185569364939589217565520650362119258412328264518334750554908769230460795355426799153493559598176339539662358052002050071554128796694536358923661350282365530514400933256886079427628345519924003898220612938249392402478606909194121467207695907311847606790353073924948287965147191391369610322469518197754404034585680098428713650431238756979019862708842492166487666872192677499527467152716123133611229825398452512618983817704456435556595860)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1393924860745101127125204893820239044070968]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 57 s31 19968 (Replay.Compact.unpack 57 19968 106563683427723768360901603035188994554556137654167512963946144848151376840129793773832926223935708404033622920268289352565176033051582300474773281723385621423613855734021916167791544349504453753324276730368666880373369501766847881601298926131622777004607770294174601966079966624304653362487744950105355981)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437020166623712839630749137568110275231555119319691537940480 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20024
  rw [show get s32 20024 = 115792089237316195437020166623712839630749137568110275231555119319691537940480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195437020166623712839630749137568110275231555119319691537940480 : Nat).testBit i → i=45 ∨ i=53 ∨ i=152 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437020166623712839630749137568110275231555119319691537940480 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437020166623712839630749137568110275231555119319691537940480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437020166623712839630749137568110275231555119319691537940480 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=152 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
