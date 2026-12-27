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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 112709673787525))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 116008611373187))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 84023517546404981246148614) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 88520954929289))))) (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 119309428072601) (leaf 119309428007049))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 120407194820755)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (leaf 122606352326807))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123705863905425))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 55528894308389))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (.fork (leaf 1384489) (leaf 97318121824421)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 128104984289445)) (.fork (leaf 128105521160357) (leaf 128104447385737)))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 131404458745999)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 62125695672337)) (.fork (leaf 91882494649641645491159056) (leaf 106114751783085))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (.fork (leaf 132504104607889) (leaf 1466419)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 31339638579221) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524279136309)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 94300641436780481776779288) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1548349))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 139101174472885) (leaf 139101174472877))) (.fork (.fork (leaf 9298010295745849426076) (leaf 1564735)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (.fork (leaf 106115691421881) (leaf 106115691421873)) (.fork (leaf 106115691421857) (leaf 106115557171377))))) (.fork (.fork (.fork (.fork (leaf 106115557105825) (leaf 9445602264933327044768)) (.fork (leaf 1613893) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839118407)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 57729259987013) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 1744981))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 135804653068487)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 1826911))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (.fork (leaf 9371950412022486253726) (leaf 1843297)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 8634112179769926238370)) (.fork (leaf 107598678076773038304280612) (leaf 130307497681061))) (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (.fork (leaf 1925227) (leaf 59930564976683)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 70926084186217))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 132507192107217)))) (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295481) (.fork (leaf 66528440164409) (leaf 70926620893241)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 139104664527037)) (.fork (leaf 139104127525053) (leaf 9445872513900345131228))) (.fork (.fork (leaf 2089087) (leaf 70927023726687)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3326217))) (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3457297))))) (.fork (.fork (.fork (.fork (leaf 3490065) (leaf 3424531)) (.fork (leaf 3277077) (leaf 3277079))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693)))) (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3391779) (leaf 3457315))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162407) (leaf 3326247)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (leaf 3522861)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3506479))) (.fork (.fork (leaf 3522863) (leaf 3309873)) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3178809))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723)))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3211601) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (.fork (leaf 3539285) (leaf 3424599)) (.fork (leaf 3359067) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3539303)))) (.fork (.fork (.fork (leaf 3309929) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3252619)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 9663807495)))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12482723847) (leaf 12483354682)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12482723851)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871887822876) (leaf 95667980976156)))) (.fork (.fork (.fork (leaf 102265050841116) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 131951865233436) (.fork (leaf 136349911810076) (leaf 138548935098396)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (.fork (leaf 14227767375) (leaf 14228774996)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 27] (by decide)),⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [57, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [63, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 2 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 16 1 (by decide)),(m.bitC 16 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 0 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 23 4 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 4 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81369497767950,327691245096975,362875617185808,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,332092513292313,340888606314522,464033908625435,464034445496348,367281180872733,376077273894942,376077810765855,393671070552096,19596021793,23356477474,23354118179,27649085476,57720213542,62015180839,53959954472,62015639593,57718050858,62013018155,230917039886381,178140479787054,230921334984751,459649822396464,477242008440881,512426380529714,512428528144436,459649820430389,512430675628086,512426378563639,398961164933269543421546553,55572860986,58794086459,63089053756,55033827389,58794151998,63089119295,63089512512,63086891073,34536232497912903700547,459650896138308,486040249208901,459650894303302,486039175204935,521223547293768,521227842523209,521223545458762,21745864780,25503961166,29798928464,21206896722,56109797460,59867893846,64162861144,55570829402,208931102888027,490440443531356,477245765029981,490439906529374,543218612277343,490439904563296,490441517404257,486042931925090,490440980271203,490440978436196,34536448719079703908453,244119770468454,230925091967079,244119231500392,525629111111785,543221297156202,512434432610411,525628574109804,543222907768941,525628572143726,239722258862191,525630184984688,521231599505521,525629647851634,552019000922227,525629646016628,31947657333,33021399158,31409672311,31408623736,33021464697,31946543227,31945494652,33020809341,33020285054,33019236479,26576785536,22281818241,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,60940718223,56645750928,302267762492004626020765841,274910391472274,266113224183955,266113223659668,266113222611093,274909317206166,274909316681879,274909315633304,257312834621593,257308539654298,556419732115611,547622564827292,547622564303005,547622563254430,556418657849503,556418657325216,538822176313505,538822175264930,538817880297635,279308438048932,266113761120421,266113760596134,279307900653735,279307900129448,560817778692265,547623101763754,547623101239467,547623100190892,560817241297069,560817240772782,560817239724207,543220758712496,543216463745201,279309511921842,274910928015539,274910927491252,274910926442677,279308974526646,279308974002359,279308972953784,270508584964281,270504289996986,560818852565179,556420268658876,556420268134589,560818315169982,560818314645695,379611858025047785011482817,3723878398533908715133967536323,35421892403824187412678,295012731564574974149791944,27451673835331179581643,3367337155829698736959615799500,1851340786573205404646491160354512563736781,251482546378130106297258191,311907879299243541086212305,23909610725211147210962,2416152788,4026765526,6174249175,10469216472,36780085466,38390698204,40538181854,44833149152,3490025698,4026896612,7248122086,11543089384,37853958378,38390829292,41612054766,45907022064,129756600832241,116561923903730,116561923379443,402469848453364,402469311058165,402469310533878,391706724319651455163306231,31289353326164871090424,33650536567599693697273,394124871286943072905269498,33945864629959086248187,191337842970876,200133935993085,186939257491710,472847183614207,481643276636416,468448598135041,472846644646146,481642737668355,235322603573508,222127925072133,508035851194630,516831944216839,503637265715464,110874169611,37635807919851809476877,305892768649057683332469007,115708236048,104431063313,19797899952565706490440786109403412,111947714837,110337102102,111947911447,102821105944,110876397849,3733767402735228284338795843869,20203726429766389912307142815322403,295012141304800008190693668,114094936357,29856974723800339790458176694391078,25475964284228668315065503156441385,473913975381508598435877162,494455678061052546466844972,2535607095586705494856107430189,2297839181240535331792960917806,2535534551182010454857556201775,16771488997887850175413305056244661380996305200,22068380863841420033864592079065393,158197117715687752731464747466059223348,2535607095586705494856107430197,295012731600610359648588087,2139382855178826834701491671352,113021456697,82956423482,116241895739,24989077512599129068293972283920705,2416744296976998214624686018883,251485055297462513474867526,5709682305685905030576451060872606052309700937,2416735832577565334771339530570,36750364204313750999372,461828554846805749273661774,295010370147117758516138320,85080409585223917500413821525277938001,278084965896596592349352275,2387025268239992790898769662293,3268312835528038054057002471767,2416750342639168027681126224217,102286266714,113023684955,102284235100,297423793991242605182685534,309521760167592166357209439,28042366043830084112737,229723062631056051436032354,301057360662582140735721830,30550979072081988686185,30551231273664879989101,2535609505025548435034754519406,83086161844304760700203810415336296817,478750269027835068952154482,484784271504135513069195636,2535534551181992440463342178678,102285480312,3819501137640591738,2535592580064181918814509732219,3773396000105323967912179667324,2535602251470738818255721337214,301050571450086497807700351,2525627403204806843238224007553,113022505346,2535609513438380717716632736131,37783417958417406103941,3783299521305122794240196153734,233347625940132953938497928,308303240906006947791933837,2535534551182010452662828405134,1812554594516146522516192956817,105505984914,20771653705709708188292620749050261,470277161668759962972721559,67797605706495997883648211980384342427,309522645683378482124132764,309522645683378482929439133,84567036319,3119739471842978618173023195552,664302963572076130396118206641637491347873,309522645683343298557350307,2535602259293131225968621687204,37783417958408813056421,20771653687573164220604610439745959,1881890119114936044387171766696,309521760131563359674536361,2535534551181848309879687385514,233350725533615477018628524,27009186215327559356845,105505788334,309521760077451992008266163,170161387157184808187556202357419348408,309522645521242299274334650,461828407236833154376339901,10304702164991478401066422056653248,111948763585,301056475002715806500065731,10304702166201142054406405964435912,20771653702081897369456455469699536,3050424501049752422387882791377,37783526058004213338579,111412810196,111950074325,4129922732009881355041239863766,102284038615,3773381483992414502928971338200,2535592586410618522293267632601,309522645737421677652578778,2416724951802412891149093212635,2535534550296548722723844035036,3723877189608053071707773866461,2535602259293131203978389131742,2535534548968130914852006564319,284130628156466261864092128,25475964356764217491936660864537058,3525797111177821447951515521507,114095002084,102820712934,295012731672674566863458791,3723878399419406515654096589288,2357267556681259363553881133545,2535609513438380739706865816042,101211345387,2218609808767145331504047919597,2377066133795674041875507909103,297430878405763610013012466,3050428136091370625695795515891,3773381483992360453135567819252,2357267557714277038278685790711,2535609513438380695726400180728,2436495720376259463441191571961,308303240906033336071000570,37634654943360616010236,1822452069906183584195434549757,2535609513438380711117683921406,309522645683349892941976063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 317713822547102067986895033578407731986095586222694704149601640733338064607443637243082573522641113538204066085700938301707455834983342574152468146032497221609328870052286751154965418548951793863943670170971195468366412229046426588432657163313440424868087487274708506933345972715139436856845398304112389063908596017806849898691096950307483633186078956507075803081159027720901688857747161013961588367939007370073025854777791953872057011534015799084745835646212112102933251378495936834769293795708741829151031163940654423103498164067813024276546634977420237864039802100079218768971633403181356385833188665765126675422848699589529675407946820009336213124429886713770006504506410758467126525438554859224536256720652826177049797647305232186935491253724658661193939275780089017480892252219528945274681664936695646349489517488561393198116402334993416383110063878362915890849454640133624446078961426389082678130455767923756757103700657069977099971562322335176090288665690749731035428491787847965998584862510221012390899908837070401135604873185827823863329953522082955779814271872368214432859414000856602560952783965480646909475980942306653199427198840708975685008408967633046263806274668460431836182219781699790261174503027107156971092453595222338631627073413191108032744852160324201259618385164372720273560553697438390789043794474969266732906318128427364139962326683916493919291562492066149012900644122862577253165997947649206563150347907407028594094001650012656337712045184280726611136165904182196238195215893900005035457788840434494711072257552049113048521076903644293122783831815161952905198886686419247157142451677944308613875637975437302115356644353779409969140620528615425226568478137972533584487914381033676846931176453992102410558803085863106874079088963520305197419555517626022903907181387305403774556300285304955526302165403241568439517366124402271990220757581580636823302680551681503474289504963035875899422425390778189708440575746962956929087736734407338423084788034722306707722150418343432398890838495315675654229390903471456248293039199432989879751339270717958311555669932079930716689319417238286975029501002085385601000510995783505490970728883460110942073708827433327940920555093897142413900414856138249644660304755428445245195683584855526132262321406913085053042102899645406663123795023529183497674880968862397199939452827605149492208830024693863353276627318791987499916990333010485489535309984229169866455982809905543241632406697670987888267984791735296934620836925163512383588688383623412087844749561329723040822949093717581875032428624344102052636548109370125063772003506968612031681377786661354098381898927235311263521208982779477587231396745832794577217242588096647786963047962581671817727145300048375443178289864333514445135629654361539773864461494347344719787474656154792422039224158582252476818439119799758282755915936439995259310523930772841062987902738212822782576470959428170858460662729066248603665444699997621358719361597704810215508160557784919303754102419604729745485029837097241216524621893722006666285533009265155765807943957792661977569124439379646514857896649012911271251679639671374481477714062935550134994153178982726667109705156549835087790574300323751531605010280110079534865297292251680487832404724751014723706555653383982549950781188858232334379805971189302547505042475413990497455546020420342534410590746414389189384294799199965119371114241500783062810821256455479951700246822769571001455158100977541052290193552613018887411107079536355073934019267622752130438960922589216292163986343486597886309519258530361231633190329229807348827313868964025743874653612422501810683966794381521296368971489997060110740668162538418969219845766464453978470570842407832356822690201330322289323425241070341781084954821851424966365223244908461181770800973132209142051302980516001085789133924624884966395542407428581693597126684988025316420850768078586024037473215330993441434515223922255041079679478659114805323082277944783065835168829352673865296108535987166496053782187444462518587457606367351732292586975044377895146522565874904573801945930724040216110426906123311457838812072258301021984491044355453387397647562056257793344517215205446112002295477865825815923751325151059851392723580253151248010654523425569349229055161926365789575399541524744643573391650104666849276007554735085565146252701166413520905444230430722)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4209071094055505535069445362176,309521760131528172617110018,2495908377567178724837772694019,3763492480381408740881655828996,302266581756288516842918405,3050406367162458202950262493703,309522645611314291016176136,2535609513438380717717438042633,309522645593277903078920715,3525793483219698919142050632204,24339961175909654795021939850646030,23204007592449161808782309384983056,23041728504950476403144989771960850,29856974740725743986936139547644435,30830530399284500837764638853992980,3109780340941191454815375233557,28558900509164714133691707377095190,4159629665732441675994727584282,309521759915355386745229851,99062551068,70456386216624323759461067773664432672,23041728506159402222755218484400793,309521760131547963826410212,111946928869,372358007887384040822149863,2535602259293131199580342620904,115170382578,766328527631966391333271632714640368451486457871635187,2436495720376259463445487063796,461828554846790351815906038,3367340786149004507199608328951,3050356800613450082208637424377,30992789678531565930422283925426964,3783298311641415349487571768085,766340219645065038556617262193302098715643705331979171,37783525989826707559334,30992789678531565930457468298040232,6277760305205715407777435413346449555840079854762929853367,116242420672,1938453072505124126963317885601132298507202,6277721389070733591024339081695064128271211029021724677119]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31205906064647934705719456850806796539280289280243413456974400985056858757287965750184858753747927673968504510012288738825384952170177675538700952953636046909615243614076400716924722451097042521807098613918668515177634765136439499441884205708768116496912820904913623086553502704796413536669857815631844102886575749120046753380129757679097804158701512269310409421269268938477623013319699074916802563195887495991349020814859342593376819566854059930137803519242412060036183994922044199720553250046872940652313095744981903138007600528599684380153971089451981438915997728120293778873734695218919607613719802849853434297286467130228065433724661358209504515679164321808440258011079435209673821497709625658332432295921454531686656448223214159037965331037455605810841926571930478905571494295705700099124468202129872427795855505832907434876191498219507794963888696874446002705512527476141753569325395777404492470037523171332192921011924847528904540390086686974918209564135255369802025262470800315610422095009851590187128167694931674064479097340592360150524934785394445569372237270064222751304976212792952332036071676421781139606654261247519262913522262333672377251283837683388712538729160611257168395026794158271584078366584967762338307216324661237983560633584108656127983354274459439281423766848497353971861914565337234223320400643948790592239688755054256836406831710172416119882736293548480744688042076095683791260840735942026397219437133208608527687719079679814876417826432751376386367969987234550868454740124154828542515601449528676573501266094562944531862898583566913983672962714680875427993107310881959990756041606445541180046753183398451073663861721933360125607208855758770484161835234244020428981447886658976170915595872980727541028773562084062898474448285572073335983893759305664155599201925228941416931433386369991555262052875757830905775784009128267726298483626216289243565353053668945694249477768214982380878492754699591888016858103745614104333404517477385755049710612409722642662873684070220898625427418107014586577858381693537951028084456338567431547626224334413325813636704013836151583689649579325365106416666830460951950796743341700107546047666563049472759130042280888514402224016139944584365765273337030910852540228104711425475241057887498090849038132903717384453441530381283174549684338817877739910599047445524674386700551286448401163871615595886364168633575185902912741495494546556320359170033418763869170317480359130140753162945679772640404757817662213548801481194288455118591366398866778769443985731105666486711884430024336684411753953237138112122988520391403292162672542306832673292906412403979429474247374755101161757561783272212408677142007846909895279062532092573195145579265324444815179276589174387036562961924938095465029348784195760034071073423439086683877966437624965576933699196374575343625392381340821529003785570326555557080987233551074953615168857881514280321488755071573168865161403501799146940425189093631125254946675341025353650)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2436528362258832773967503987725,479948568225676996370371599,297423793991242607867565073,70457359891139638563532955323616924695,110873777176,696982703006230821012279327862065770959898,24339961175909507221069350174233627,3773381483992360453135567295518,1938453072505124126963317885607733932200994,28558900509164714169720504127624229,84567102503,73112570400034631188710815710216786985,73112570400034631188710822307286553642,461828407164757958756635695,1257893376615039338133994247220,24502240263406274219370601326875701,3783299521304960605267365434423,114097165368,115168154681,2436488466673677722497690833979,4129879201086446822857483097149,1257898213499594034883698889792,116242879557,11419108685132758133838057674797557022851503179,3763492480676610742045980365900,3060299007143878265344639767630,84566512720,3773352469772257303688145933394,115169989715,84567299157,3119749143249625618192473396310,379621450313938518376617047,680641837828544599656069614922436250604632,28558900509164714133691707108660313,23041728506161468258095874416710746,84566578268,85080734083956028483959120700346537054,124241644672736649911964044204494490398138194072675,301050571432061101766022245,3763492480381408725488492254312,3723878398829110705295390938218,3109780340941191465814249509995,111947453548,162184964378319173067663356096038966381,36749337333016075900016,114094019697,4209092854719988327434923938930,110873252979,461828554846790343225611381,2416716485041508486718147040374,249922448552422044946299815446302037114,1822468994867658184605565195387,372366714822651027402134659,29856974740725743914863152077509764,5397335743342004957008384139956039195459458181,23041728506159402222755220095014022,67797605706496000835523644320311874698,51428221658716224063435593376736994309189821915351942669177999,3819512132756870288,34831632655246777521298,28272842544916648371861353944407377294565076662533669454390598845163017366,3050424501049698372594478257305,2535573237251068064956504904858,51428123564037292489865955456327609009926638877962330659263645,2416744296976998214634350711966,3733767407458171298338078069926,285340734711801393967174824,189424401348636873194902144500269454510,680645824944624516937202231289189549872311,301057360662648111433389240,23204334447303388507430738125690042,489630011036498777707058365,3723878399124258614864468776131,2228553225847625515833628431559,454574999821002989960434892,37192743583977506772175,275668146031837441188992209,3783299521304906568672933287122,2228553227175809090343743526099,114096772317,2436495720376259463439580763358,23909826915584906826976,295011108088938300936131811,33649779844097590301925,85080409535713575534448343484636206310,35420667275173707650280,36601258895891119215850,20284846164662158320711406885868781,34684040540910610683120,33059484033738884519154,288967363785980987213878516,23909772878986988360949,32321614270791040505079,3783299521305050712447506158840,696981373615698460698393135481845781009658,3763492480381300700669818606843,303476393019612087007188220,37191554706249824998654,34240472037204135482624,102822352130,3793203037191682791817545258243,3773395996563116707419159270660,3763492480676610709047746139397,37486702611429177890055,459410703171527897864082697,680637185043761743939122031412482794525962,6277847115115664653301389505235727523711995675365252437259,51428246145719072950240238388869410322151530483474749548041485,51428246148714055180540591193998311465595373461504669311735054,51428246148714055358946552782243296597881119642691561359578383,51428246196610387731380199390511002247735542745114337672074512,51427902824808628165432793929328116269338219319645398527022353,51428246196610387731178749570594396470848383899154983163434258,51428246196610387552772787982349411338562637717968091115590931,51428246193615405322472435177220510195118794739938171351897364,51427902914614251363368162907486428525861664142374802225009941,6277847121326288386620976866414575848334928464611762410774,6277865080258407908756035753293800266020673996710850499863,6277790239317188058546674649449965322420732700803206649112,51427902869707785519728871077232609389180361866349012382553369,51427510547859457323588226382296378173743393488696101418997018,51428246148714055359060890316228142134167907000700015520159003,51427510505950166497885054192489165790187212922430119524865308,6277790240413894105920013634304408875633033822944311547165,51428123564033273360363295473302548876636669099658276844770590,421299188604413393664459529872168939634900575466828483679028155679,51428123599955156728910225574020218013306775121246341444310304,6277823170968831047314963660977342710358578007139381843235,51428123567027525731896570833684466854957563536090630477747493,30108185147923100734758,32174472685761461818663,27451601799733551109416,27451890065298370401578,34535655962384952005931,36750112020318482076972,51428221709596941173422059564286691094665604250616161690359085,336094070185619924984599854,319167042423477278177629487,355439244482743809678218544,285340291935918021595534643,309522350535479910311269684,406215605402765844656952629,372364058473490014717515062,379621450313938522672108855,308303240906033340366492984,279289906697023172663088441,3763491271455336935668464653627,3763492480381408787059264886076,3723878398533908730530352502077,3109856503562975099229216085310,454574852247050402700891456,493256788495342665231177025,493257378863210619048629570,4278463445251997265129083442499,4090301392622498481251604567365,4209114615680069486109910996295,115167761736,115168220489,4129886453165805148516367045963,113023030604,4169481191609535217681524430158,4169524719433412293938318611792,116242486609,475123491568991181428036947,484794898125908214825686357,109798790486,109798987095,6277802213400281116595871737224932052673729999329039914328,6277802213400281116595871737224932052673693957337881417049,6277802213400281116595871737224932052673693926551555839322,6277802213400281116595871737224932053706765681855284286811,6277802213400281116595871737224932052673693750627546797404,6277802213400281116595871737224932052673693948541788394845,6277802213400281116595871737224934472443848626651692176734,6277802213400281116595871737224932052673693750627546666335,51428246178643781390015915359549559402869293695308619247424866,6277802213400281116595871737224932052673693761624811672932,6277802213400281116595871737224932052673693750627547354469,30255578934535570724198,34682797512225863112039,4863953572553266538,766318296317640132251988947026012013297643363086275949,766318296317640132251583189892797228252483612973634928,766318296317640132251988947023593718774426749122286963,309522645737428285192541557,37783417951811477476727,2505885652097600298778958632312,51427657598579671823775084040616110120258688464326225420522873,2991065041759606170366187476346,51426750328292212436240739975796363216416610845655156670240126,305893801810869576514278784,291385954105665107338073473,6277790239317188058546674649449965324044100264266617492869,51427216218910353339549907648426209811597794231062957085070727,2060145022143449308805405611400,2436534410725430145565474788745,3819512132756706699,231611788749521431574341218038667096622747060966757236433805469701782931674511,4576066273292424593,34240472021809630516627,34240327906621554660757,30831778316589461103425851427263896,28272707685935907606855826138054576371171810283569635337098387772624344473,85080734133505068915752721102109676956,421295371758705464651053466388158823379696114952444330338696992157,3451258266059571739238980553620754143356621780601326043743486752495007,295011698492852656843920801,3119681439271224128102669358498,664272391165903886098524722651838063973795,2416739461273719753907621893544,27156778182317086840234,28272842538332822263704974348120695908189265631968665842071460939656762795,2436525944407211570107343934892,303476393019605481078003117,2436488466673677744489534297518,34978377824552296486319,85080896313483610685307660605617280434,51428123567030448913577194227765859356908742283316834390676916,94767060405,85080896313483610685307660606423373238,411048357058066173695497656,231611678321573300906772524300801934665663925412226512721120935050445323670972,19797929666752836502499743209002431,297428516934256593191146945,3763492480381300689674970961347,277154422952952319775224271699651990982,37191446432920582395336,2535592580064181918812093322697,277153449070441320806481346283101099468,1557302272904089941304692975750123599893965,10170179837071863980279166879947353999570539985,3060342538067312729345789695442,77103986340849304360926145442464536019,3060335275214119078536250463700,1257869190129599562512445380053,84415389364680805606876328701983331799,279811905220486822755186768686405522905,253227345304788505297110627480798631386,83084944444126711705341313534976759260,696978715322273223973710376501422668944862,295009337021325854985065951,2387020430027524740010880538080,291384330143556117121471970,10304702164988673919436088834692582,2416730997464582686614689027559,304682365432396758633715176,1393956765381442145305264538322552485975530,3763492480381300674281539540461,29856974723800044570495395517994478,24989077562165678022353925388539375,10385831797359241744817104956593649,2535534550296548722721964987890,2535573237251068084749593253363,680636517184281176642360187802761217316341,299846662153940440689710582,299849025048558531348534775,51427510547860553449816224559485030937367930700960843368404472,23041728506159402222755218484008441,3921925832277013384419533460987,82955900412,3060299007143878265346250642941,36306615475246240863743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 83156990809771561678868144952656740717288966758359389176844343820055651338239479969009196672262666972166781049241775966904741961827707579945569031136193896257584793280302738176137254632586821684710262489431702201343490509867148597404507007430250648844774115289336623096438287211423144850436237866095392327541225090394067734961430805956911023787450138215393221665474188425919857486004100222376134357271216874147918336113287033712198286909778786222575843531996765440291171389659577592070761180165206798050116858628315200816750702508684469071687245590704490773502397468719368184980623295245933984492884977761045483189135153493073314793118022190501344204052125700700327431579330964690174360747110615082954484995217847305002739223758023728446152064770441659372708818315211558928143567502250431157047741920948196582475224461388797517168089421805821325360787181117284372834151874742779749931027937335633389790680024971899809767240495838004293475270143585240204882489941819256543928939431070798577070345256449548239183104415831502612467166165780859620273838191617364135301380571937484040462319483461194852076852948645545250413777726643226976311903840701870752229746365094796779332754317472555954938740400274805722404834043596080656496392664529728491000910652556002978231745867855048274952896590321398150668020324753194629581613705804528730729515632457336513377888600513763027167783495309919327565851321335989406118819379887586673594514657147845710674414421525130641699406558010276835956338515931232609793712616754598609403146443232511123863959531170463562835452391773099689541817918436676246967936024310572186452089362484091340993416522734719852613753712459348731814678429963704609594045713114462895248781760996914142922605297132588645247875052392384431382366077003578882145821014305338147236040267689259431950405594713518766766329468994613658193029730229814999039074289897158906007252769639449341071003212822438201820456975460682513740837395653395149181626264970895005647056189164429932054791742103795047373430945809244007303886057030107454154949299783935140142038697167690195843179489806159746290377911234210787190355108130145709939613782925924247962656221175565320125785215566782747650629222731965656249639659701522765911983414585885272253045673872974143588876008801344251118932578848259279715611890592853932661482909096425399349791993958482177158453753149358698421466547855888440252661457939339603457938358550018776719255274423114982607729298433298845004896903000681123550431254376294786760574700545004453279792664073216668669956514285676029361036168950478354700388173017600301237081826206830048620119110381624788265974077409520411178283002594434953688334950430650715213623921030326106319907935708165089276856676668258541951441412498998307455182984772521152363705605250389492181142161103889876020416207423742726682171900677301302154180181198377778826718865645008689699370327096834444475654476530864794260041801108299733302810322590197273169187027931169885000956400305134939928451035672591487186859712724759105206883421162812091034778833812598214938689476296914332924153665880772075066335425928697757347574613955865033248962598564116250480545078990534436534924541568375036680107070024684169356479708690534442350243241358618533594644611177105900333662638946988521496621198155205729320788066031408398992654772602604251021885874016864930474220589793535483737921825814435828019914384974036591073928328591083849694818175675378527860200780269581983212176433987852146747758676676545805209841747288518530727333279782558429335155186134932632623567973308311019415013647133642565399906868498123091012776690760776374510832678701079603960449031930224619398869986393922074017675315253264981485676489466030618072435989427243748309541726629242997179448518132690024311656470190367390171223759517163413980165586255685683660557398877612750486316648832930404464054174728694249340167858786317339796002182048335724066355496623731255214493381880783939278731499915461719890585552700385769971671460874046)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535573237251068082550569997824,2535534551181992440460926031361,3783298311641415349478980818434,9898816217095866442381053704082950,309522645737421678457886215,95841588744,3793181271361012626553894802953,2228553227175809090344280790539,307100218566825491315856909,3050424501049698372588841571856,483583020178604684298753553,4040787420632753455921579234846,1125473186273193690495435806302118689965776031868655138,6277799224264503380470648893601358654061300944684665181733,4107742508908418598,2436553755900015493231129433639,2535609509748563506628075197992,231610242596568551149631612721104567922334108218982329017814856908823514748464,2297837972314715717163786212914,2228552016921805903403476981300,229723062631056049825224245,51427510547859456386935147978441744912381061481486845014873656,51427927416580684139564391888789823729542081957475244433643066,2228535091960079097015898347069,37045314008291889780287,19960198792695831695346796050290240,3451261558474806237173387197767180198640027202866247640966111069378118,2297896001934901052658784933447,295012731672674566862411337,29856974723800044570495395249559114,295010370201160965587342924,2228552016921805888008971621966,3451274722711960413875151487300477568699933018167439601551124184077903,2297893588806168727225953850960,309522645467177112707241553,309522645467177110828193362,37487080986365644445268,27452052210267646137945,194660524026999681231361626,766338027080398609422811232671252865942807596664002142,2436495720228595419067758450271,3451274723917556313824918270931704761625016639076332874624342051690080,277154422952952319775224271699652515429,421298585732918590192503098379371180933374112705713952122390091369,32764840562511371802222,2357267556533577324573147829871,295010370201167567220512368,295010370129103360006690418,309522645683378491520423539,3109856503562993133419739551348,28272990836142251483277249357240337759101074425806205042604370994195240568,168822178809387606603971444087015478906,10142403264407387126731452154549883,295009779833293012843763326,3763492480381156550297638573695,37192905966481298560641,85080734113695610434880810926968804996,85080734133492979066594167933251491466,2416720116099134423836301366926,421297581175901711351403354609951078761500513009577896086131349135,85080734113695610434880810926969329298,259947093583189105867265684,3451274722712132062360309782344339393224126361919354763667654055466645,51427534977983218953662592961027525351013431294785157294626458,362693684952231313743910556,309518217906306064357267102,3451291176753270920036671595370527449828256642736913404172178749298337,29856974740725743986936139279144610,123626479682905264308842688850356737706,3050424501049752422387882268331,696981373615817302942164531988236096935597,421300393660803059049067923309510502359795686165982764985071605427,3109856503120091105275994412724,2228552018249989541686609057462,51427927431542441374916764214619279735623921392777432751576760,2387020432536444081214956377785,2693894148418124077380078540476,380830377250577804051322558,2270449032992933821782380903406934020232903,766334738389482402046248148516437694050915281909749448,461842574372319363671725769,421295773125354737481893483677343839515601001426923168609080874700,2287990063768852693607158781646,35421784130496021436112,229723062631075845329589969,301050571432054504695731922,2436487257009826217531498338007,31288488368915943691993,2535602259293131190786664994523,309522645232919560387008221,51428123608940468795220616715217621810301718373871202109658848,85080734143402544010713867017989527269,461828407020607583086941926,3763492480676610735434146158311,3050424501049698372593137063657,31289353326164872173290,2525667303217666907345894905580,51428123608934622788671293103544807070970853241792578379486961,51427510547859457189783755191112639324529083852805932383114994,6277787238488460554360276015510373975944770159908240627446,85080734083981415483268999769270228728,3423140386208716540,73112408130840983329384587631895942910,309521759915285021760067328,188758245887610907264672341348112570115,3763488853161210035830299432709,3451279659226024708330572414729178020917350255676877599360930337429258,6277790243337075786543407715696910826811781049148224476939,73112570400034631188710815706995169037,3451268141296627170717122218643712558919838800368156984384423701419793,51428123599958080668837965783711139788792289080274825548044051,421295371660649700758915321215868592631746943704004410093554013972,17525824341162468728607610947966743,25556767106472755577960190534162200,309521759789204022328334106,261155133526676654541412124,222466703393909317098968862,6277847116211790881299566693888491148249207940107201845023,51428246196610387731178749570594396464803459653176657937078049,421300393857010386803946565997359772819979405792706833506740115239,28272990826268621488414851898887996501794277215439673668994028446823126825,493260478438632557954406187,4129890079943263992403891164972,3451292827280049097917650440922149217961682521496339873236233649297198,696982703330798934589699265315005591983919,6277847120962206420509765913005863711815671314665126139701,67798741600669224645452894423341995831,24339485792427016597706669793253177,6277847120961492796663412933065334568830946567096934766398,309520579431796873013663552,93547479203727314449488581177599095229110697793350,309521760167585557207357255,51428123617914088848432360632988246683179696114558627923531594,51427902914614251497172634098670167375075973778264971260893004,295009779797257610433042254,309513494747086293048268623,24989127097901136677734560738088784,85080896432393560500852723380489983825,309522645683402684265076562,631635859755516942799583184777927449515861,81345353558,696981374102783336583550101968689448752983,2466267935355065087440246282073,32617194543530491058011,51428246148714055180540591193998311465595078295585091449427804,3060335274918953139165031372637,309522350427382521722148702,51426750328292212436213512733657915158126031376721492743460704,308303093296051953671116641,6277679483434107963404969816120348552566022287431742396258,2535609513438380704522493204323,2416735833167915194939288622948,305895130138592277502957413,2535609513438380717724418381670,309521760131583148199024489,3050406367162404153156858976106,421299188653489171395685159863590678424097269798484440738000443244,3050387024349290319090063153006,2535602259293131225964594632559,301058097577522590191425392,23041778062448813709110373809428337,2436557382677474330519436203890,3819512132757788531,6277847120229849926409954761844814859063205145007132940155,766338759793682852344965170968812432077373237156550524,302264220284781517201020797,2228552017806835285576793921407,421300193161385380657452704018855967057636172331528706208870864769,6277847120231277195882726208918889009711348543178321336200,421299188653489168836407017609753818262159304714119199787079604107,6277847120231277195882726208918889009711348617945112024973,2228552017807249618943145875342,6277847116211657076828375510149641933939572049938165962640,6277847121327760235804079887541917205740923256471157118865,766338758411036650036066536193597899173174823785764757,2436525943521749829172438275990,51428123584990841464279110594532570162836352788409711947323290,51428246193615405456276906368404249044333104375828340387780507,281713809660911340265543580,4413800345921787809,2228552016921805903403476588451,256318840042486368486102948,282916093842033505268504485,296215310875440560202356648,295010370201167567222085545,421299188604413389279954617879460185023846077317979424711230527404,309521760131528181208061869,257528356446190115056555950,272040779520321841877620656,309522350535468915194992561,37783490022612004640691,67797524626382444011397843746247808949,459410703171492704633395127,51428221679674157765768193209084066225698503143813780581291961,231612230326478019807130340198306536402697396894662469986633223119237010593722,7367954965371262907,3451274723917556313824918404757956018377216797898956946852036264499132,2436545286334863663240038782909,34978125583382422362046,1911583752734730963988171495377,307088411101201899805120466,3451274722511411929387899220755027549263521116445996790933883635275731,478752777568851908727478229,162184964348604985494857252019271505878,93545516754569142877386500757687768524801854314473,275656338476170452218157034,2060175245436675758910058469355,2268149173217337386396398393324,2268149173217337386396398688237,304677201370982397509277678,243021246520722781740603376,2047364698541441415172483304642159219185650,2535573237250959996159244408819,4090301392622498481252409874420,30506011840789780536712614140745717,1822468997524277513190264510455,2297839182273679124903813584888,25475914801685945668672159140976633,253908023169185270478725872963636598779,3763488852275532122114085492732,2535609505025548419637296732157,3723878398533872664346716018687]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2542967884960632063518211287537404047898306283686494476788464331594502052456409916177515435482237453829359487465000055170242118098760807870426551403842699104151676764280843259596113947152705718328073234514932430928995196771812278329981807147374956789658959493470074220633913405932742352921083642826111130255584654894309902931711780917579005148016262830014525518258303028471671607387851899501383176406043308961682627386354935120319196541303896357774511148788130635214808145430591298125142096377310998319857004405198153938498040472221297872880388929550454071872009253937822849945412011375474431185354669278023056455181755865505027815206043684228975566149111510876925414964429831809880457789954521564271394602931404601529770757439888927089889258852953514167307680428977477221874858983935916360170840343897556884561708780322909063906751809150939788297550926419904109793856689291696344672132777974224046222973685973338509703226487614192792936504893107299977341596544169813968584860260315419688933972917480067781836025359188984898015961354923532598138315881152407153392782751379126674164578501120254243300496836924827483962014007821615308409950366427820418666248846356968995810956856588880592328669261411029604617113385242175115133426259118347292084162425234781708001412628554895858555955156284555482365139661510636510001925648680500307399063207710424062137938601507979821645787652633616301082561758844783318106433389577047028159983504469497490908188877542172567079681234169051042617423068978942649578810456315438282983470987093748228607682254366582642741675062274947807514696977029102649263957874593462230284195415479274353824496031051701286365471079695356849895744842753280675097174436234690726662732901607391656484821911448936174863448628298321928620432067469090715685624640519681615848462487420279752722315502004054676633763359408314336037433141066550524602707527144294145047729067536640141262987147557519075922114007582545210233690982689754270005983169484415700183151224433395946428357572322573412210513548229250975734493101928236242668512501208214266172624728678649719784198812359605534839611109853548693233602841667472346745076915359638843628340228938127460732539558663392022854773997471276929227319922327391577361171471950430195183198533084803446218729941303468253899973174887819390207807602458272900978530061526055025350986601493475399289290234538820948355645662578813492623978314006157773206056531676856366215586522353545292725615741036068754378918003775022445438286018271641697178746317375733028917677290096340049062274367870918405434068176948333268883844931391090163948466034520418691677846288934877092599751727528601262758718420926900806345180990849856354931006872157188927334331160762535697516450398406089999643638362581001321848614979466772653212072933145436147262644046638320462739532705268420939819233294254636034670603099735286851089007638379685250904532695852819207975036055660633845146967742470666493243243965705162095727122934150274378245718932228227813086494571324058269073154694349899847808997412415403481556731129376680897067544162082985532567322518750558708893291159161684399917584373954265188355529612345167195570683643296558383174493060269503426745804223111831219140588753882535023779751954344670731110783361613673181450880055318181473443563977726155762628406212787243957278620313391095502405892250171992101990189030834173953754875781984064959107258558530297423592261385381299102536125593881860801442120007150414568935572588286184556725421419318842047557313689671992709074577626937884003249951398482178914136754583253677728282719575395333038297214057170771940811236006594322773308972570792315212797374555434491514995381526607892875745258438193169329240945822450194999831715280893138170274670390929957155723987885743966754461646)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51428270671624902010660657457205545548098619609191051148302342,2535534551182010439466004027400,37634654943364911503385,362693684952237913229596699,51428246196610387552772787982349411334935860259124203591473180,35273525725333334071335,15416473566350498960768513977292841,25475914764209097524518883861436459,5709682301696517132684382637595283649372756017,35422018535405181605939,37635663597914204379195,39881383658228796870685496806610442301,3000880303404967150985767491646,307104350637504599325022273,6277799224630012594274565806891129076550007627151079544899,6277679483434107963412945752061951699746698078473407600710,37783417958408547637319,459410703171512495842433096,297430878387744801109088329,459410555597586292834474058,272040041290279719398938699,372357417537512892522469452,291385954105702490733385807,272040041236183747312162897,459410703171527889005484116,259946208121428378947197016,279289021235282238562310233,233347625940143951204358234,291384329711228145885452381,51428123599950772223998232865346756404263861519967561037813858,454574999820965605759785059,251485055405562098671163492,1267801730861713414372449491045,1238086335987229865071686883430,93546720994809863531036150941947924664153686841447,51428270716530270746893611541558099368861906983044933039331432,6277700436983260815200103713649495267009275335297434294380,3783298311641415384663353432173,3723878398533908750318340184174,51427902776912661257758460164317161912016296426276084526782575,23122858178429835316226752189700208,10304612958345950833597208045688945,10142403270453049909069244167624819,33831970449157917228006705197619316,10142205132339686487468421257009269,33832327020622881016240913838643318,23041778062452503310179474363816055,10304395080899036516592431984482425,51428270710547248419070227720242983355026911026451451257198714,20608176124192823071773857920718971,51427706680341154477770200644207011659619262869497435362072700,10385831800987052239343518724266109,10385831800987052239343518724790398,15091123008167146522075523541244031,10385792185695836269885367168309377,421300393709845909512085002640874105659738632727266848490248378498,10142205168611741242949953351456899,85080896363065285472934564519535351940,85080734083947566003203784101304637573,277154422972770233947747054236986677382,85080734083962073113039159651401111687,249922448552422045979533735536020297864,83085512351595613066579389929799948425,305890702577699229794441354,279812960034517467256709745548062234768,23041728506159402204740819974920337,696982703574217560389443564147258583029908,421295170842407078525650214750068315314281063332023034791822006423,2139417916241367092773257386137,28272977344648978832385707080787187068180316591771858938958418298635983003,3451282950033879713486789532282496803494693303540723209061934940199071,28485195987986680092832,147561995675193789679855651365461629089,2535609513881102575485661976738,1881890118967272017599482239139,281713808976379604833343653,461847149182795861154797735,2416730997464690779602815686824,3451282947020380469954388052760904208270407917239698970394585841703081,51427633159473885881653455294207484700256750365683341076109482,2228535090779487476296339364011,37340497948865331533996,51428221703620860978375997531833092117104208094451771100272813,297424236695074984881854640,249915472354366362556273959669354404019,1822460533715320677875035838644,372367009952535204732901558,309521760131528175302449336,3451274722711984942788386657013936991909519932237727112508146273654971,6277799219879061815399536284357053674208023198279358912700,421292759601591276426559734905168126304479210762954676891786057918,308304569071606643158718655,3783299521305050719057461844164,37340209683300512241862,2535609513438380704520614156487,3451292827882699907365600231356874371905184771993420902118586983028940,766338758411036650036066536193597899173174823785765071,36602663981590121453777,24421288964529243791253746905585881,696981374102704069735262414358925120706779,3763488852275622205095306238172,23041778062448813961316353404704989,3763488851832612035582506211551,4169484819863274087598871451872,2387025266911683102404143880417,276871169560024181851691234,10304424795087642664599623622662376,24502408684908899866776931010025706,309522645737445878182713580,3367308141019678070733075486959,37488252056408373106932,307102579966246305322244342,32322569069099636365559,24502408684908899884795727566805240,17663899846303076964073697593491385225784400122,3773394791769709966293831424256,309522645665377289028507905,51428123614927875627955993245368567648732150834684027150440708,309521760077484977357625605,309521760077484977357625612,84416120086088964778120943507185506618,51428123575998221711359767801990199548547780161445914220075325,297422760703314519340652863,1822452069906183584195434158400,2297839181240535336186712070470,10385851605610567035968202602879304,3793203037191682791815397775748,1355845140529606680952472286009100484778452,279289021235262444668557789,766338759080059005991985230439669447352550902174489054,2535602259293131206179828701663,6277679483434107963404969816120348552566022287431741839843,3451292827280318876986815383391767970363891874934090936854483263986154,279811905220486822755186775288039217644,61151384419650298246720488980674386415,51428221709604614547656221237849430873103330539741704609962480,2047347418577496196752531781234562928318965,692834159143912030236815178848722767504763773149148664727993686527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 722212212344323535962450329685881440176961744897877965203234935114442915169782498459525984176579403857481307742632162982522046208318209939714939044124048667432499836638727262642215213885674270334781426342117544229275620032921772983317039064053556037463683617487204454864352091893548178770399076445259147359182617592209778174100855750714849510128892609323882748251483294515980719725778285745126482878621508341923268181077809295278541737020768914991233812538359543121621983356296422316258235929647523931483655595301981582091711727734482661754789287542006392203321298467312343399730013014887413562380130159515905787880356857651867768807980854710910618824921706487752792794131193898888880418319783755799230369128046695904388080041672181093448524987278482918380707827933036641775975334627385371960802682454545747738394139650124901558408520615209597518473495704350248992483273591201734759889583460308154174851641488988439382151448608370666666477811566642688638680683977037576049500663291548163891941043059894287215753592225612323406816998670193790342340064418199066347089150697677795485696038693797845851748763302391122395954693379590296928484410652728954861722917966195679780506417348233996160504802498319763674556231557878581753930287796415908895030727576819500437735720402099227393998481781109628205377374052910587920394440088528296707451617233706400346840219754575897789281850399277054848680075197928046432662933828236272018865792332156229930659754057581102825425809071056720169340086083805075868331809483154076525877260234514218061289828644222136626978848546412121699199787756540279873187496322913135705707028076564895944821485284437992238233890631845355385428937515315676850672215341021210089859352879716569437878137272931519636248720249693660695077462920984795310538349453480367288003285275258750085134522110525370185323877204048086508754517719238466268116961386465370673711428196919953431473267314214827941141167198960794506321146992637038471339286780411986194778858310228945424452296804174184586335672464579590168749843949567150837399246723163599443268031799119598489149546609172838427675449237247813190069062555611418891150840573825319141319567364019950173376458285063506568915357545321390394441982174376254044782600261359523361272304503148742630056627390800199929941679936350557007630313835322509632318758447652764137546739860798830039289540106618837213917618036940298454159826094179531969653053809104249599802453375766601350372684164372851052335844885458084321039512974666799036415134200475998560189365052564354537608931010768871502895322585208666921100817110926886116597689692225827297652996032527937816558921490995521545811527528873933927295046400668618991068548193718253021285482847039375387973680882611654857904304325564435314261726463213266860327955642012394566502385161676803414900911038318422030279908083841464367216343529948128761186846172250884604805479792238006979040560990896488124063603846117983601625557572743098492020948394024737811311068634451087169005998571067312239174893774072192238987823819817896435532653539406831434863394597434270166993267716653193837370265653091581219654757322373961130781375546841597609037048638921219336034617293189981302542216899416194865957082449106179709185799619234781231061723105359492520621000895426426539731310973523893594253105236135407235433827368622113725151519777843766643968549396923332479026406200153539630542)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [380830377106427428381628937,309521760077504764539869715,168165597824301744315210542436638366235,309522350535468914121021985,3763488853161210035821708483106,168166896056856636431974375341049616936,2535592585820268684139981969961,4248721444857843329249409636906,20528027078147518160488147792009801,1633525522932239758802526739803105067899472,766340221518501846510338675312962878776866003787029091,93547479546852248908002658763006473169338884266667,9168649468946554667889694307883775,2535534551181848309877808077584,421300393955093102247600302608710784293296263911639543940182874951,960744237887994462465027316552,6277847101595525628143805638351986717025486402337206803277,169492229374480452295250998450501032811,11419370019989246246172995662716709250303105903,70000534797267178422856213149242197745288511340598945114982259043437807991423738514960409951014853559,6277859074216938642900511562938136333390775954016567663563,27449854176549203712990,51428221535985161362640990723589212841936722565047501464116198,421300394028509199579250308980143775843089749494469581894555376639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9819354195909239820168664448644198395744549534684994365640146776660640363299222289869563219395741640748307267510078209874004719514957285498287943436175059765266374107570304950068899026736694785788295678101454309581333036172678364781171633824371051725828535380022492893867503785693422604507376617245419934477002764646940087919230677795498582746117649954981130338128510120006862074884075199682666200963333595929673446147688377592190470556227186537772647297320235062940302555317039540839691941325510949533156140237920291292743754444487574131147728438376645967924000516208848970061068619921377586683266627841783815652392362072249873625401501797099803267363715823449265104833630459989675925198871225520046044781491411636394981493013892054554330839770414797455358033684662351391723854976239941920507783524697920254902623710028500769276855052153363416121628988508066454257845343514825911307788661770365496116574120133786801392309858488489991630395347031521538419071811137636078379240293643537540759945215677331023676703517992578976047614703656071365789301040489274553667136199381819557315943284267127751644575159078925540396024174316490203429702409594439658177776898038620336065395148125942801438384955229284081646932507382080766199698527263739619238655988872254430448754759871635873983413737853262411486847635867511309537266131973828769631380488107190358495965012913882924147113893683253738375442179886459508913482329397849456484853386580191978411116001360659054177690142972938707526686029674701617764927084475829846446319622040384720023109899798614466193875221598104735509815107025868950694159678595247701852165453373652793008741788674372706630560048953156975439213810597484719568703065736904535168889494107605877506874674660822806727009660325970043272381672620912425378718013853113773395682142600720951412907508976418342313258278357733611177149673960989353312879579010480603550391164072069421537895280722803075773458231811336995318397874637839395782214252503664901001264080464709281363062784460495079568377017571274862753492679534865675225663402153973481667361204187451366472177389908797258906720765303003433314420171689940409365012853695088064728900299225210089806815484504389734433881690183579838777135642547980054371137257592005045256128441088836002283867421138135027597445833357296255733186667566719353408814022279924637279032095422895952336102123297332622173817087590935281303936492565165687563976128167782037167334926360980747909176691205517509459417064939201373558402853674611887067180738012489774893542906551904663554690978528557543287199088708948386425139675739503359731937298304830020508712834598478624386891492897309966402786415992179005570444108341308108744048984351627921220107583735072981804218024513502396969527448948327436885369023716024903841739556635388284560889694117863948700132029970661597061274556471501800812)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535573237251068067155528162467,2535534551181866324276317559972,4209054166732307195291261738149,459410260377623521054334128,766340949636934159970210457006891640506893450384710844,3451278014323774851713139131263004576596723100225010501999226407787709,421299188334649269449617382345038116290071747924017364703357869248,3451190793944258260943878498893656223338696333219277194365249162484982,28272491988261417669437605582875786511350523523528537343447131278038965497,11419032459223868433409678490193412647375183351,6277859095409381444670173954189542578587889525433367436793,31073909396492041102154636983475706,309521759915375181712629244,19797969280835569518415182232165885,285153156293241825686059582508122119679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12808050922502587120954722072853395909363436271351880001153993033127232108326227633121509862102693596191235575118801014116138439610007881127108911385601966971125117498964995263041796539402228267361740716259253220219197445329908342931135729541118984749824425167531433227438768639446066171159705132981769318451078949989950066733391517904809818287715532157454394771234918660379859146524385937338804980428103497349187277931712909770236413149762525854496179225482067743877425041958578083742292189176778511738195700572441564761441818106542177020494052404107703989153523097970704819410089150221570161423308508025363998992012944782420405988399846258756989487019809943699899115031500175596056389928436004154102850328853244013304280425661473000187063896548726475470374397987069467837754704126444164167540400077538824436843457948688953138003913958548068596263945530166327344719506795726482730731768465346138228532926313392603582377456022523626542247398504491223536054295180631395598872196398573925779638167561654795928745037575622832755122011120963740401702810728301837911718113616645672665933016703840330587030294068072842599596854811104134149733665608059004463397868613770676423733173390225850662114444313953045830606839960642044546438876208360595593401581202313402950475439476280315466238324072251919614369207086817040842760355527049052262999865130957836600226311741316434534709728461821337309325673946810711821374353213496278281983781286586397577808447005362508764313169107746797831560445949918210420380397148358844537685541977902029092840592055322788206529635681500411087194406867766884728512524350365535955711272470670982335903861026806061144567579536685174670770246413206197139383826198473114613863077261114868074561732457041127877524775893688865313630060992509358819372948671387855171957426167237507757239185379288311996059441224825677422320695297438948968177834249569919503853298321017838057392344809543580267675978091169100367708045148750528111202136298121823982959049600060833235782678978639822584800321985993827163223028920195305033564012196328115349909678552931094562023568271657800914055990401734407901453195347742308341190353791891169897228144911954465966131341024328838881293361257541601947055005857049261065434629942872822996699243694446729954299115205414837831605921385860424997244779267008925450888171399908542949364907775577234616294294343158700941423846023143088768182358955498047099276952091751689796696627391659616740201492129608172418055874991673611481734264132644026094895221430663066565056890317299944628784421301033531696158394946977549736459360889443638569728954610974509559591564425324762734461044620326310476615111908922330174234094123098426368509998346807327317901476868669865989088279787152906600809641981474128283246945656637565693652889776409507053163150235050850771309316879977692454841040971164373617905486532189)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3723878398533872686337485446661,2535609513881102575481635446278,299834856075577285537209863,3050387024349236269293706845709,34683914569881133915662,3119711666549271614484414111247,295010370147117773816503826,187009079671652464341149442855584493415058633588061675147468044123217195842913234489318931,19797969284462789789188843414658581,28272411108421215276693918298588161827449834680255178887044953091497664024,421300193161376398268166660837535380979238940873363417232401931802,23204007592449162097017086804532763,233349692191672781339008542,2436499347153718307328715693607,1257864358263297914518566247977,3451291179967637466990836295962909835182270036347814642742549370281515,2822606057120726298712267988527,28272154982345256440962752785449009847601463307874828251831952042602143280,78143640081576836256191311709418344234238614959511896747810353,79549710870303452747290528540216861575525252639274812560547379,80554047147965321669504254847930088202101629510389058082610740,78947109103706331393962292755588925599579426516606265247309365,82160985192224311945046216940271250740544122443968878836063798,79750578125835826531733273801759506836760817953294689583111735,79549710870303452747290528540216861579153653627774366685503032,28272154982345256440962752785449031628331402279120402910746610593100340794,28272154982345256440962752785449031636307743908556304292147744543753838139,28272154982345256440962752785449009846937255017618536005849272892352765500,28272154982345256440962752785449135086800559454381130952209068989855505981,2934918790371606930452137932595538559606258664652999241209680470711619487714418238,231605493615372340764366870818399403844932037221680328000167718008197767962176,56377825827973983313473,30993740473301988494159119545900610,3451258260233710196988727982912810589993091630455922457376592113442372,2525685431496448285460955176521,3451269787805790494782151893861078137268100219926995144442825707789930,631625222361400860412625312357990850502251,5709682301696517112872505862614483629014392435,37488107906035925950072,2139382855178700727314318270073,297429254335577019732663930,85080896283817785163665322033730821755,1822460534305670535827316448892,31732093114755835895421,2386991416988733892787251748479,56048241973015719967489332939727358449558323794998495262416512,3451274720703287807665214697457322509957091252683354183821751345389196,10385792160306032874743317551554193,2535592586410618531096072560274,20771693319791555742423152992591509,79750578125835826531733273801759506836760817953318882865520279,162184315222353895374032518914072780441,305894244460641159907745437,421299992220567070993406381594860627485749297007457975129263742623,6277859094680280881149413761200182269781176932529597750948,309522350427382523064327846,6277865080991121192998957907232105081060241718769154956971,51427510547860553583620695750668769786582240336851012404289196,309522645611279106643566253,37192960000856573124271,37193104151254522699441,421287938689369804643461002744301130473152892021100404086660308660,28272154982345256440962752785448911824344850492714558689003073299032448708,671417286137380357411663639992144736274702485697650178170774003397,2416744297419774144187285806795,299849025210910246934716109,421299188310168263507502361689013348128966406316782061520080510680,51428270716533924500986938798934827351041132919669654612778735,6277847101595525628143805638411415101174713120876773416699,3451261559077628686128856278953660413147086105884755747274926685855487,2307781390870665064049204207363,297422908529473087269969668,31436548934595548847878,4107749086650343180,2228535091960331296396007841549,309521760167611957566512910,3783299521305122723869572931348,6277865080988846495208642215279682261280417403238780149529,2535573237251068084749593452316,231609579772740520722399235277852446505686781857719048396475104388627454926623,459410260377588336681721633,51428123573018585426673686614418803228176377104502950118989605,6277847115846995291342002760539249868745226042592374202150,35126762546024131370791,31731696813386354171688,37340155633507915407145,309521760077484979773546282,309522645737428272843038507,28485069849815329578796,287751354254497071139168045,51428270755450792017720088843983330271801797966018389290164015,461828407164722774384025392,309513495017302269079625521,221258367852090647583956786,6277865080991121192998957907232097825586808562351343050547,309513494891216874286915380,51427657640491154455935684162778376947896591754513186525978421,2812717047605735539791866273590,6277796225627582333712182614627079707955452871151248121655,421298183924802849461472980592521605457705069853238170693093728056,1257864354426267012416873897785,3644649025912980940604503007034,1257893374253856096694876151611,2198842669479695075289219243836,6277865072219836671223224705988236533081765898672064077629,421295371366323744080470376453086633754317458536255919391398862654,1267801728500530172937626361663,10385831759876785952599403114962752,10385851615280202633383372511420225,8276074915343750101992632363327298,51428123552063574950623200573133101798110972147879939270942531,165508440006055502898292060618570374980,658861771611115532760543810088627452714823,6277679483434107963412946320038750080339523726022700080969,766329988865994779853822358687744805707438958046519115,421295973992610269855677920972770031436257460557663261803303837519,9817646992405739255553899744894801,6277838122129510484902221846301072030513247550907912462163,3451291181775271103338207427412631270997550089968815991909163346599765,28272640267968086997956476251458776012343384221288485715519928196392197975,2268149173217337386396398952287,37488107906035926081380,29856974723800339790458168640315237,29856974740725743986920746115440486,766338757518985062029273149216516224732829692496093032,37488252056408374026094,37488252021224001937265,1267801731894731082500184088435,32321992601750800539508,301051014171944261736046454,28272977346294484346103863779831971861727761577079655881063537280036544375,36602375751213432479608,51427902824808628031628322738144377420123909683755229491142521,30994037658714836708172532666965882,64474454409112587928980013229250322299,6277859094679567257303060781259644662397199413914419765116,766338757518985062029273268070849697101425120558620541,766338759124660496389046476722740883897922391977140096,3451292827279852866643556610016503267615922235424310532493076682153857,2535592580064181916615486480258,25477222246514202538200337923612548,3723878398533872721526152503174,3451281304528831984728204233123017892507402488700094460531592652038030,309522645665344290794282895,3451190793743317439639232534481314860836068491437297448490993406353296,304677201370999989695061905,10385851615281973592885236000530324,2159197151871067814095174737815,2535573241235889101223127457688,20771713123199060304879221811945369,2971186666981141018193452113818,1990830050464581201713596866459,2367221859996695764190116355997,10884026937243897532080031589239174628882161568,259947093583189105867464609,20771396152520121184184271115100066,222469359995307095705198501,2297839181240535336194228264870,309521760131525973862293416,298640689669089370341253034,3367308141019678094922330578859,2297893584083135722607916261293,421298183900282914595478553085635041009516552209609516953911074734,3451250036929234045833544953377253061747115813242818823118227567452080,51428123608937180416536622183651663519428106737076976261439412,309522645665350890280361911,231612230191617394968222129094406143993757252797269526513463575126368738254777,51428246148714055314345062385182050314809387931475260485312442,307098446670588099741786044,210376116743724018434482114,307090182313070274271420355,28272977357814220494485555409120261836349333541081432864636853392191692743,1822459324789465032247671529420,2109692848188682590625582424014,24340010752750362258767647353642960,3451269782983921900306050813007443749466368055352773901755679052832721,81756933848534357692519516704634183638,1851340784626054464984206805778353072545751,256317954436414716794019801,766338759436870929168475200704240939714821330029420509,421300392557301506630368559220453718625330652640371266561120837604,766320854123927758468525154082151596320240170020806629,6277775265867047539604235840776672335061707961038286528492,28272653800599575178201979735610557204529613010945627894857511982675173357,15416473547005324375427447540621295,696981373615975810048128034555024592478193,35273525725333334171634,28272154982345256440962752785448944508069940116527586493411286321050296308,24340010752750362294816239072190453,1238062155109366094078000537590,28272909954654133096180262423472633592049054074827622145840016339152314367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 900696447041704989484897548406344942233182463438408933153405982085832641658799103629588791475507400862242951033916843773553485106941128547531180525518588249660453150548868774987213133565788522270670985856331176138311170214650827946465034441134124277964185714778383179634126119283474190552879345383720468868343299163494415691355934376556799445373032456437354831218231418288716895406170655646398733190348185106618688796872259180632947452030659279357105962037297585023876441658883963728361906911439207692216615338843736172988507992675034054784642183264805566068942362836600874771940773564134022958172180904065745301427128822874443891583681129666454830062919289311900630333214551125060931711774309144730054431340347415562147524152242579698114144907317883429637077210124439546889274534146034177668346407255938287885022014071828583439483192457806734412538282909178497110785027589715950887889248274982225954310370783435389378457828414360468714969490212747420979261449516219428925071902480298591822233663115520335321261379041343276502663407567677913993960481900028047414968874701980654715525992705788716263913518393690107266558969983711469608288391408890453431641512936056702377623676604260358754374753448361672491025592696030848521573041364937042073088133514365968195788714937196143585648638232566244750014642057913859403630231015791238385959694826783520303113481288957499101340918558937226747513826287778725256986563954177288856088013120033534211779250824203514009703466249924839048215258584846354766153059039924535921206088838881673144728973935478991449140273923194970834327217193105893450341593756927152751723824825687885863266301493891346972316452018705182599740916816471483937280422559052156914923328216923824747115265422045356793991732370338325834374224906482575380794883065126593577263556215630264344376110860194314602004247799944415790534653126032344025773152056424989358979938400173846937881695482778413696093442365498593939009469064609386546946403151557549587823283436597204929451173169448945153949539504811095297651138212933088049971273258640865370740260622249323249625926469324644900281288477628995376551830216630097991534808766943192819132497653591877213503181392805822797121580355887128149083315223637548271855302019241560278203029486053667689857203988937058025490809330971627997913816154211041681651000958435258082338564628925913327804168505223612287756062530533027209926995378350683943047246575754572275070447032999056251537878649113273673685138650483364878015164008311860193235756009544071028081713462160012228353673931104969481516872075593473604196930934076712428606024745882472066864256326744930669621755229301349092734273010733658374056286039686893810163569994064783168007758132057752971947301195464832418325367187485695437780334600119451645365834752389049566468981913347743345409927392019649866779084494348474235115035566689235829197333350935243282435099637605429046335043102936755375126931800370688746213062515921195354079272962030623571269058811221743208614468288225331487090569644933158569449968665052256616246096674994866074951476636451258056202714855822274686765839599663423949737292285093438207717288623976045874766504946338700568882281961848528208738917381271882610507327578302029750950332545096566103273274515991550758011620506592330968319142160528329361800069867819187840493291996172544286833441865736777065802329885345146790338222632816724135826566761091939302781114043605143004618014856732078614737282342164132367287761194144663248926467081055002742826836536299834985968954909906199158030105688764974197441436843037401405627323236583242021293733562519698824924639485531267975745882356736599312434521384896449544598959955399637675485295277839620547825309381526516605273816020832258281212390267029069591279034944464499509908159518151158556743503869069214509835175677505447096090752185070666836)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [24340010752750362510993420037791746,51428270743460630488749197692753121878980949261626496033136651,2535592586410618522291388588044,36602664190497867603983,2535592580064181918811824889872,199404807841017963975164590217865109522,51428123608934622788671293103544807070970853241792578379489299,1257898212318335824243342090260,2535609509748077049690008297493,6277679483434107968858793337639910788093919967961371025443,85080896363065285325252525538802049061,2297839181092961383599183142951,1257883703437594990024479645739,421299188211977788990188109165235709111021437949700326897602699308,29856974723800339592255804840255533,5709606074459535310808249161839220602975068207,170161711735163219114759245877472534578,51428123456270545945759509613793509982154644501032636211699769,51428123576006990899606050356334519490084731968511548732121147,3783299521305122776650426032189,28272990846015077641061173959920073112601673742319769746058421087789031492,84415795587342339896392486255364317253,290170681885480184268202054,188755243744327666796628100949362483271,766340949771441058383731723043554006773734791848566870,766329988509161076611845195407308634651087372354494556,170161874024088945789219328237215916255,28272707708975181047255256269693712497765589741040839136326278709014601952,1257893376615039324939317616868,309522350517465499452088549,84415389364680805607074517873792262375,328834907061401578908131561,51426750328292212436213512733657895342622626889226988777119978,37634672962157171810540,34805575632566782554999779555320045,2387028896198043255503705383151,93544713905961930206492089818886418575204495565041,307093872112330767941443832,1263279692931679371526087973231215791350009,305893801810840989211926783,51428000964389638713845294079729557627278315166363291462574340,2535607093520453959427827048709,4558181610442858759,270822407454404444525830408,549936186327894802680859423265760572121355,5174099594354032917807671943572576848312836364,28272977366040940694894651487184009892210367127811776965325788287226781971,2416739461568921702282503168276,766340221518327635233189606069002331086876508148900117,24340010744287881575528233357943062,1531978380670176987882696235872948170056172300802226587463326036234507465318123232200608653609,37488324114027913453867,309522350373323932762284333,23041728506160583048569716004266286,51428270755444944093284898093108464037490744418613587183313210,280497946928776286155481405,2476177509301538271429877997887,19797890041791246993900453969011008,2297850062605929531583268168001,598938176717083698697919056325898242924867,598959444283767773065401580432307098526023,309522645737386494085800264,2535592584787088871020418605385,279290349526967332749222219,51428270719529273489364606704179107206772218992678113650319697,309521760167556972321349971,2535609509748077029896919753044,297431910666723633908621657,421300393930567183263910070836641244466061884378147578017150837085,309522645593306498973016414,6277847110000275118172038107783981394895369216400452657503,259947536305046874896703840,28272977344648175363363577585649416087134146000563450745719640815501222242,2535573237250941964166938534244,3451190793743317439639232534481312202055528651340077011188697424896357,3451269787805520769576629482989671595936807892248090427337316544979305,51426750328292212480891239010117013406175643432625571710280047,421300192867152224949320815140799682847864186430949043963721851248,2535573241531253205581731504498,309522350283232149005574515,20771574454571847336571547723538804,6277796217954520315427805864637802010927588647205816672629,309521760077513567076327799,188998372617291610909770971848171776775461919559045806128501284663086362231393529008103805,295012731564574960190136703,33832327020622881016240913838121344,93547479220146613572222955901338537494773077811586,2535609512109260258134918472067,421300393930573169209241168882268477178491622967460446284362981770,231612340997090355457846175540935637927229035382212382686149030508666480402842,6277865082452845837781846131667198015485818065622335398299,2292222449743672630152914331697530260070814,51427902776912661257758460163830285042698292892588157319946658,2228553227175538874366638170532,1990840932863155212413169181095,766320854123927758468525243221087979785307737805988268,1633520198149631798884113446452857670869422,34156647478486546852604745595625903,51428099044096946444123277363000055863307054901894953097929137,1350364060450544451863423821417866643153332,40640933771200137093109715835239590896871417326952739126948959411101934028,40640933771200137093109715835239590896871417406189364859820362357250892268,1043085770617652325846106988335650189784955786048356542303650162912721273039500767985828143615]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1625726380282028457818802825586753489770349726349822754176215383775671446564940706716420416001335774654258408594078232006294988150560151002461873622920000479999096704592486099493560724792220902406220900046662144069969816449730875330283235517761521009241840878503038360820706227982474659942989589366683684887324217143899628502486684493433207631963484748284353134436513615614697403914559972259533123227931696429681895527682094530027432967802111784855655370033756545882582863779276885803220890120470586267080935978071514626049961032748952254958098375398848073026678319090168521750031028372193829955948238494261095839032221073982444239280149258446661689976082382039570576694349906477177798119107855683549114799511341526796647021436864029940392678686257060537183955470354795309986476240682752663227780115918910386841762408536119121752856011773400346733841753857377350565233726915692639828397845603036517649256077538243706548385273669534022786269433409703510791416855839466374461224861163637464744719892504798565981506394683115533545512845571084575060959394481604206995065376615513282421148816289299051303204254217162969239422618050600642305847720947678261513810208999589775798524738748591270705479806651629784945544281935848772703070730070943257276636869335418265577506805432733116403343953665654978272064735491507912399443486888020209058539961096911620888153596067763771431699027825126331186494120677886986801080900321645282969727479319548236046297342266409144732579012347475369921277994487924666502847187664834247865561943741053382768755786038151099870617983065143577390040423387536110999907665591340335566460732008103141659570427049879064230422620156520733279381759586760465484262908538405813229455763687362450616763263643625490384442593845788677880516834255421258462088999966111383244540400669452167740305569496753153780385812964511844972265902277173353313790981596638958132675861521193893192361663645095103238183063796468841496937854975907866856100469014758856989702297944711494581171104957814545047463172408275784176374478420326527343373168693840820187933563715793205578110047521127238338577332680739950649145832765402301522787877123714237556675019575373519162639962611479247737436345414207038387705335591522916420397805067935161045270417508970071321538441290814992047098221081344309011061114866993538938202106142471375987692760162194028592472199848360082407752749594827601286932339892766037124209289448737257750612753756111757462007590314946792044470025959501753493347911181638742333433223610385478635176315691806077104208554425661386133961772175867859570879908431125588063162927971297395089251939702385205280492710164983361920415728518978875492844469429490464078939899801904042359710339187327194810075300509625709312209557777145102959928341774735322432328855635901219141945043587206359345230692783071119478112275061734246368001751187871530924876054771528200812774568446555314865148345321564623626133656468154956174861101148542156996130323540060789818864018311985223785519841409338747497259827708746915705598557154038521684570194239223438774426031253393403307023576839910994211670520711364941075501621013367593031840835288631644537727013754620964089218353143110891649415351165550664588032396993756922865807432695677992)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277844108440172374454629157235163510063464515942491791921,766340951377116492743423782249990401098394621875495501,231612230407347979549305971436170422046473148124705343663408131824092685181524,51427633093616794735821796190362022607490054751051974765355618,6277844125612995035389875281226292835134457406345572688483,33502710378242754945637,6277859074216938642900512455492911915838689926422828851910,1328614573373760725557338478020887441416905,3773316200227051678304953639631,51427927392623748051556384521721542106228381577666885684994775,2535609505025548417440689431308,3109858920971676286937010709311,93544713905961930206492086191665661403997397033873,93544713905961930206492086191665229058433169466334,459410260233473144847770591,308312242935166704253445088,3451282949229920280810499636953375144409304023088822027764476361810943]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 381020357739725480921807485043985634089061655103988908309796788739541728247950287260216392899604935769525322605743894957628442749883155043102271484823957298617715985061029327832038950384027208417238996624207188871011531417866743161117970244968613295565920901127436013123660678083013065638877112713878217125040355008191710913833702891509210032620702729044384786314461677705296837399743287753654232881983541421903703235947092314693497461614652642593259460180835601220523846051553770075306487031164729745120981537284185199284334674151663743038673981048493133693444326500605212736361210793273441359041556123633603871796524739006060925137742588636786538361394017225995359189781008987683603871351747788843922229123146408878964293940664727684328679354929696053755115607745538917394316859253097250917550044547659999870881629130840775880618730827602449952473890684457689400882824743425101821556515063134801998731856850027445127668030760189758072035475734961726920791470546174471374191607171104546951989948938558178379020283552362151595471516849004881658562527209962020729538704334448589572687629107544918390979042881328111145402838663118127988962665334474723118528432166177896187200921584919293593573833819673576043150770904202807904234318806988515027019745195709164622363360154293484163461048818166800847519324976195857775246612901217270950850797608680162614385009068082696804766929787837080934961995006578168874625883797629656898532152784150889716537281901132029622473680295302099046519961302416797436200005975108549893072996658520376803797812376780578665547623102283340421018328167876424428555572346345954280954343477501627710781098531004481813433358914087593097360509484260788079144839990481137536325536653386477380185379511410692371527905518347704701457326638898539004341479380893072750324453078792085949471557622405438303585242903472956133381716727083050874195044917683158885048205318837305926666113488820169830278083693161359764565164168727305846929838287722028231187202390434216850635142335799787050660493611946041896862730817122323797445691437142774686414526251841125047098349271444398718447210088180913385616960170154080856290329986981967907872152338505806474470417378189970736306099809112060490962220519937461487964085381981409823377663345844789438888744915344865591287825167757502957116924629047503032592757336313020722753774859111504971333994398973144645083234286634718622476397299755301582067125427764527119654959443454465366327837094327568901430045920033898120351119852745162308692396760132040664671235857506350620485258191449800683350687843591904876977288506009989240159078778639446408212548022709725234030100037127350552291658178984400231892017499430487117149516414486163715570555524388015461464518271228917938767442004047496179165366676362397751342097558111961739007777948234093977785073519348709642922190703077351089781330235739332242822061640125661)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1339506269518620857514470033349606493692936,11419032459223868433409678490193412647375053846,85080409535713575534448354480558089260,3109852876785516261938224768052,11419032459223868433409678490193469824128427487,30107896884559181424096,27451890063096927397345,275661653156333624854226402,34535655960183509001699,304677201370999989695063524,3451190793743317436640961033380006084912288001449563995584955083269605,81960117936691938160603471678728605474472263555671330316002790,78746241848173957609519547494046280269427857568105744645400039,81357516170094816807275235894100669498526437433002783002764776,9539018564645609894554603480153606473906080927674792027625,10029417137722694329229274528841705412664077446773544723946,9735177993876443668424471899628846049409279535314293106155,3451190793743317436640961033380008743692798129775439808440748363359724,304677201370947185488078317,3451190793743317436640961033380008744666472645087439488787566472635886,3451190793743317436640961033380021372900458917771134149439583616935407,9735177993876443668424471899628846049409279535317246453232,34978377824552023926257,34977837320018503050738,1263279692931679371525645197321452721186291,3451190793743317436640961033379998108895256361880808898121494912181748,51428270743477439363270272318925933158732373896066790988359157,3451190793743317436640961033379994119182721007411445152466195471017462,1328614573373760725557338369930098065712631,51427927392623748051556384522695206708345413376706949579974136,163510703383652418382148109888631776761,168830211812359599713306550735436981757,208709403989753970632235279031873644030,51427657637490691416073044000620926971962580333659145595430399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1169950752427222530013606907017473904927581048902763312585569323088631530364592829287622604405918571249633462161512943343290547980677557252278863834875943879135553878475063635613590535158471992094309951704287898737750784854706079260738704906461008670568635510594512585705496589679482620316442813358671494047120926420565454897506976306448361799684802208656688608839244584645425467514850078017042964022275655393268749749994102152059085715102188784061946784256067161952830715691345697598084959719098163726746980804246493575708349389685131258363005248940664546038844088304990374442093964039280879928039515675908621628497058103767628286295226302027652534586714416144217778191878541591091653257983306942128752246643676138790727705684099940246544974813497328255179433292085890936268643476671124427157067019484041084997549919053789287758060100231202847358588429036791582926778275320813647639221602971062527319459657381728576394762143229676754661819719858398030107177338897736545311352991377325849691272130017939927479209502987814788263056361959307206975028653824716530982673113810290333001750287247555217874271396683616523878399080554926346297354049520922667652112022428951381341713302443409210399796673436751047506721393911402980671796090954511298056051952414918131247011943667968274937323209344813076823810143117821311581696157145622401073896261308506071718997663487275977081011892601604930130780757502307831116772741959538465827079648837489422136940173781735669818783977611804192595846345304605105066744391366246130492073775612382019488462257432723396012746547013114233857505698558330162267587043528708649079632968465841190585171191371334025895918958742068795433763418062979792711121872006165471727299528762339748045001020784218682255363691901470082847687025463605031053462813253102540811098439189237002813019327312112040110872058509771604427070130279235543078476686478267731650317023320642404646930839011881936741136113007952985539434176578624590156135663594527955956416777043592286597507753740979644502425542748364336837970641389301176926331220934506106768047254540261843264145509073122625862222217084642601794204016739330637738431045511767253966190465528092712066137473926331100439711147687086221406620579103322477073637994149796721072741870432623310799516775157199593152402547850907215183415156577231367391759308994939483921345001087988634189534462556618112055538106975997376920147121547351545011892887160877182392768960502344411179961294193199782891612514757374774491133978406624706383048277224367540605560522426130864729859355312045427464813382596303473970664780983630651105927235171952333335403351677171556415177081188629841058706246636126227088109478212699575812597845538652667783912100743897369106619079140737974445054170255437287657917884595809016065481501983018930584245134066764053987615638788319733751646477571857326452064234468538185214441734695073363104580910843177123395067443785592653814372281806588054459876734662934491189842566238830128283933988610459958390921117704)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [279557613401824667548455611727043918762354601407753742686995718775592490804771,15659694097567212688447393966237227,3109777922941762106782305297964,766340584396031725657921022676890149679239352288716392,3451190793743317436640961033380012732593967774248791635928652874786411,10004897209068840107495540976407300472958039971623920379501,9612578350607172559755804137456821321951642756344918222446,9710658065222589446690738347194441110293609936913505363567,9833257708491860555359406109366465844983109066688193537648,9637098279261026781489537689891226269479910459048692459121,9710658065222589446690738347194441110736529983852464481906,421287938689369804277461063645020598595309850455119214038768297587,421287938689369804277461063645020598714169024058489290622925973108,421287938689369804277461063645020274027247055741763760876484175478,421287938689369804277461063645022140246638051485734135902271612535,358266453902784049127458243725041328076935871987606587072675363633790706427512,3451190793743317436640961033380006084912228558567013544281634558256763,3451190793743317436640961033380018714768936377947777182137802843268733,3451190793743317436640961033380022702290595132435269894019244019328639,22828256795856013713519219098582091481330578041109838894953221622623506328492883486337,421287938689369804277461063645019300382425380609316061721223374466,2416734624242149630103517406854,287758586387105632583100039,696982702843813119293798148591810379392648,3109777922941762106782305396361,2535607094258431808755455010477,93546141175434701734834463758242178593082718988035,3109834742898240070094595467019,664272391165903886098524758687232152708877,696962762638974773157689732799422651574031,309513494891214673652786960,170161874024088945641519272661634492178,766340949771441058383650514176976738253748819623061270,766325238628839751177279765128186378411668710628960096,170160738040838450701179124436231825250,28272896464806968707908005090284136163577845803004675281795818152128325517,421294165672380003043006156397052180526810150770999834457501247398,15543189206981113030830113080239602197782752521476600175412868953408305065588220110847]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 44702273292686365106750386908997691305277294037146666598757093788199226222989154827590492163150719611615003434777581702078763127170184545517633313172527571292670297288263599088871238683123638079027867009237116830836761204164871862507709592030766926789895920709448401800767177123816698940515337471299758525291630543574360632327250419126938531841344676617840245683806771461349553417679957993381861309665247511851966401403134720680454738210792967663642163051461652601112725404484318222242732026873948280712300102558254785247090070188528314487647663872521580943912918043733239098740115707376956763703988086746048981931275010234993145106030281250176680557336947588673607020311243619175180764327906507710057272285475173501100296389471120881208531719324186688756563979887999345452468146620994158747158090110889880311857452772672405437269074007811730641776095741991849865990792281790063814093191079463481776790917720611556826552979094323145630167965302063192484677918111020449400766663513963180057427798675991770379261353863089521131581775989401502175549748361856956920840407211135193036855106124644891332896075357516449376390069759165366190853879547854432771507263395969256224333307351908707414782635752822562712961051931685753117985578316937965059516633301748980698660441529725004659644130830174381700788838912855753225422273721716670399682904900186702770248132908717139314539892324443632626598965750634139817833385918277308732900927210724573460746822113789616252427457781592884707697976651620227267455439343321410148442988960730124002872173744131082008317800772094253921667487929344930130391882094051656983562265856825363111791619594668253740202864439630636115422378823379762695166315671947715284756120830651969860928400035350274659678249347524095495652722199490627470078544185396880371100374920388539523457083840763703339192866300196404543702097922429851159805395200054982923288920139645113641347634620764472332215226310667977798158336542160371680144972052398914425834625446178593049475539092645864474749027354483110888611637213750070098008930083821793389530466523090186747891631741467241991409868787704160324497063963012070988512136297312625166908698110714201055919385980603081032823469739168435205768595224253409762248085318764896627616815698077844639927804287857317108322127390410938606903893796796479950936755116647200854058364584185473728184956099701721048627578127378980440140976892212506503934164263770585773317368730777731321608535583259432726253724218253740163596240261123548412557050585973187617331843066608473188521511527731714754727132765962820561912452565218433922563890722849249034065942424735377243928903214439780281996035453603426160019390180968433264951899461060005714748724809007645930784397486126855582532937897361362634892151824854647405840644976789110168331353963500137274487008454173479799483450310312107958423893857739054328225632469682515258460883673787740506091840725230214104930140516295815889955661796406059586981544223247536404560567778543940179962)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277679483434107963404969572731433305646726169241461368865,6277844108440172374454629157235163510063626671917356197930,664272391165903889725302217531119676827691,1137977347553899399700356156388746272843823,5754283756201420349483019900390897754418227252,2822600010720362419547904813109,228514431472867653446969400,170160981479276131796170146674503886952,75110144357079076757814538012160076181,51428246235517751740700495262474233324630077719477471040416188,28272977366038530042596051388967279698069308877018630123999676783375329736,421300193161427284832175248215341396877744456415541797491683273173,421300193161361432126024983058927245695630717956171385569178724835,37340443892466804992485,2535607093520399896434646854119,20771653705709264943968912407669225,2535607094258269659375781161451,3451291182377872851969088974609780345312460874228531026488559224138239]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 997230059468110965981670823873788076711973908226440925489788785468151200472300372492550401579517984798318861103773774732926516092789117067047243615226134873667214537153238544116154381387398911725726239156141868608227369455195461506603522181945658113082795242156498116719776570829079904634039754770546990015829084330897416857346354952055798423301891634229137566524977874425935329238181366974619636300311129930388563200373498958559435181724610813982877370212027706375346200183905273935296469190564436218582427029274208443125552242720821537891138285049083676668984257376574964070549821308041647890900282431983757912570586292753079428776702763698431821539244946158898750839930378590596702293547998673945161724490893920383320464740870291213452645290407459693886680045409090475047561172119583165388819955927544933986875163498588273335729412848962116335723204602427591351081390732789324059530014094651574102208203876597698651751178030400351489424082718831864196051431077463345242391627904675374419667515087424325509054775665701719255848348806522510663964173260198290245842681029755652100675039713805824311386521854114438811762195791696808650195709504082844350936340688412681464841243775304851491162231631850709529035441166636961860815435970498605408987483464059174947531371247188999749298609913104510116957796083439685786837171464199133611425657105334416225516905016092521543264737503112320320849584817092558718515409431193983097649254966836078069688493910267266845902554377433049531550191833371078332718142407900215597617107068911199223819241972574713396803599536185589774052359697923192998717628090993224869162563623204286763279981783213798951776053714493331921206183210001363013916192408105851408581649877063006632478777539507483084742002043128599744831949546322250967651305193910861232982059551796889868663597637793721792136861309192892831959589202731973071141290621464467260131877191339292857099435769281263532068066436562771747219088793957438409406637548422937076920104583341574085298209372693096887697007130527627029389451384079459642243458512898497098842554390110590444583960424438956607267799076479848173057490930082643185470282035509626362720030337084136458005153542254527851644032211164643911125264205723415420903873098452779154223995678305775791080427306085071179719858318547585111961784120894463956902150474916599081186523381802721735387170661384141213094321387341459514802925902920706858257994546572424062081041875611570243265777815149917190604015968880752619711109086913004022294223933858461104415603824069422268297228912830411116598224321796916338535949780065481043360282292311368147188480767977228745952668039782801294457628325091306330588525214738510679060280110406138762265897365845711858184981567148874943815741784445960696788262460512015441392959703435453684964675104292516420705445922594594742595101045756521450542709822650419194772600813814724)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277862089296600554284728425594999183807287858220062124980,421287938689369804277461063645020842093180742693752370405352549301,77103905656923706592079835640368343992,6277862067372291896589688044084673736044477386641949240250,2535602258554342601146195553212,4576211425201859519,766338759659878381153781432126853595874639485932579796,766338759659878381153781432126853595874639485932579807,24339891873029890508270741239016417,309521760167592153471822819,51428270743477073943259449196135135954453053482005310316391396,6277790239317188058546674649449965322420732729390508977125,6277790239317188058546674649449965322420732698604183399398,6277790239317188058546674649449965323453804453907911846887,6277790239317188058546674649449965322420732707400276421608,6277790239317188058546674649449965322420732720594415954921,6277790239317188058546674649449965322420732738186601999338,51427657640486404575614358728294115923688936988340467885091819,34683500108955326229484,34683752310534458977261,34093276356190658505710,30256281531265033841647,34093528557769791253488,32322316867520503622641,309522645665344293210205170,36749391376205698673651,6277865080988846495208642215269778740966134361039587159028,276876482852898336198142965,379611415068972046080715766,3644649025913052998198540938231,2812710998254018736017188760568,2535602256783509215467315276793,34156647478486546852598143961934842,9980015230933755707253020429003771,10385851606819492837555239128574972,10304612958345951031786379854621693,67130557571836499440585700758889475070,631601295689509834648487966415843242847231]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 76617103308705054221587863958424265999455741418678814221924982542112864390699347374871573102206408973841288557215409104565931486191911277179140823635456262650407891538141184383626252512474215946265691648076932653887794912935776476500132180571772150073356778773291173472632482794086811952030803812845342142872244994981204762696772213696907096234374960727822590654752314966791671433780057360113462290762197019871252262782426875721837095154444746309179079654821650871652485699943811292358365664040332224323743075206397222483205587861155807928686824663811925067748098610433337577380773916033874268296102325429118254080841485785069324660668752716099396754110558788039940599346627131472702693448116453508004991936776472155443265521084328404773678532198204125948686644975820930258586312386748495090934985998622850748550876821142393451357995802298523940224802288730325803907770628179495474594257637875500423706113655099013161934810746474203979435849804589968582831703262734920118323344653800471216051920628637005714439634291246258152749040608283217794693039453265744363934265768967034898728556937966109568930588459297296501115214567972601924845720769856371937136555774054280717014205288961633446109538718870146985719058348680812644975285187568338922737275494008278087369819851101174435241564918612734961696617175810640147386232982908072192353917773141795886345787574266957455017711577303325094913978229346631129983155731600099594508830351283561763011623028542074131100010952580157615743804806125382876372691391770956588757597446555784346520967367598756957347592343924936281756351538277081090904051455065570546597464428617909868571700404354200605183557314832184347236921983037113307460641180722297762162075222074253643684253231299676538390721439205614748105734689907238880444666547107316460110959185912037393609264634125892510136863765398870603877058977030521986968085046074120598087745343769034694863662499403926094053690857195530440125999638883606490831091003188798489108535162152004323139378363903387897758790448508255344577276241000310447884200670104440785366976481035928686092228323437503849859326670855654522643665132402815682004434598699308184348333394242074803257398477752076532795147722824474174494283814298327414765569005641848319421321629685051085908639677788445331382798969106239223631165799854484232933292475285629878896674731430891623912963444036684565578707275217325204309254373886844178328607843254747661317878390613413453715317743720477802047441315815460872017134070682125771369822677022297126614220644216170618430583339862536189364665041812388738643712724076879407767078735532444057128108957095153074267162345612837087581246251288228012017435933273833845344137726013280033910519992134146486015434717748268671685161421706341047991265394498221057130272749449134178335867185050320591491783551941435800154087997679238916513818832635120229687203805161765955089629798639925633558063949291725627977215640284863163442662211665884669412070)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [17243083730707042634625766116464474616693838076310547466832087479116796717683819293699,291380788206617160766237716,3451251683438299296175750638558029085560820430903639786119849982733359,2535602251470738802859873709140,3763488851832612033385630968925,6277679483434107963404969816150062741319600301348698369154,51427363338482276464880310049740816241279421828282623431453830,10304662521891426229021343541243018,15543226250495362983067949709395384470976302624232177427233811951945719120639844330703,73112570400034631041100810131044084944,588077058089870051169119714449497123007755,28272990814741049432738760623026768006386472391406099411880722913364978965,28272977357804779635386838663380967866033619903097565171092264534968544555,1897361963521537880417994257362310639250964890042804674255418950660914494955760957,1897312203807598601949669456290523722947082626208997058754012348745740777118149966,421296375212193853406248394437193854912657636418118680145733004637,93547211562161029392378130639611159832523335937426,7870416797987819178001300456385977,6277679483434107963404969816120348552566022296229983464934,6277865080988846495208642296478652573117737608093948620263,1257849847316485728441354595818,766340952447857157932354264119531007749733628845141486,2535607095439077371511445433840,10304583293725074879822020492635633,1283459994957069892242025053007355120614551149300205357221347389099170573110015851392128167423]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 958124401207389353510707802495746928055487676466051087852099230729241353716541724526900239198340644536658925084059065463703731081131219990664358653870728561906879048497325037984431374766432376762048369182696268599915094726887259312154273793989568219733031248894197510590310384792788079611594863104470963563076966204535083868360705093301617543920337692209611045515205349568741028826523435816377000562258906221059925578531169961715742658966336456675219824888899564671197961448100839300850288537435299400885260667622901601723552657616406206171157045407894599508248485481949564138897522886386365887544174647843158464574473410964691885609907593183268872992511083572261069378976495308415972048462891986900411401224437564177572659032032755161666821245521671745516607019237416108504709735702949920848910776576376548797480078193340306013075826505777791746465058421916518591330015220955751618894930901970548727098682159559217080363877041918652930873443670036562296130928058780853538509266827162414770592285896913381680112918970896002558073772025154233470302868775988319182439786700956505744210066943660981131517046390186949747877601712170550709345625242027568226011862456157004466090111264120712430562168518844249547012235373645687062633835276026461136779190214440147394097403656530858503371253339849698413202564690923340011638591395340090331591772758850914804574112552111667910269143080097685348047158511021026938209739365846110920448866174697504549946318457206382082897045283493453226704865910044393198434460302923455869476303769927995256070592385852129347238072383806874475129250476727264771795039289095028242227038091785470599402476249033988767787882504042182633110874395141382893443042423026108487512871542125627648811771828214893197772911075992605966312686144457815025945414852008623477954913291111520511217521156813729223841669182681496410291677410013164695575918335989189642069183947777670781866481119810803283424941496375515740087280445517848642613404040590695626525544363395347716217616828705032248822866675925085937119207416082308575121698515288816991656441925335777492061769600907419680348019274424638776715521706934324528509798719437810755114811489477138140993956996892577730357914527841424195582236931594607050439813618370262823807874071951954273888828434749947120899377269612250728859692720262632094585023087622917393963865677568435766848422744010421362650044424265967047972587238520465195738417665232058252477091047097257998043487887835493011285632782696555077452210766170647286728400591684186842647230075296941959375234297587645827404102631141022001347205312707113403193321282824776517075160502796998036871828120773354961014065534781863503867816422676584253848666830764822708007097534863490117966139205236584005831001927249254654405246441842974323233376863572068984994507176590283120745890949258892760400664332585639694209706595672040619687049400728614069611777669786481056362348534255308973582870925919594761683986)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [421295371047564671945874718608168856897581456178934080306868039297,766318296317640132251583229506878485420657017508769445,3451190793743317436640961033380006084912228557356907042939102998703783,3783299521305122719464814522025,2535592586705838485071222582955,24340010744287881557513834848464556,1257883702847082989287178284726,85745509786488281267997203489847029438,34535655960184314310335,19311171596153290128352622249684674,766331816322898932928060870294185220022062075522494171,93547122446337720876808011800690047112137386929890,6277862089294994878850368652267489331927455617929667063523,6277859091757099336641625147593269802941711809522347454186,766333278002964003490706999172965338461144256668413687,588077058089850242918679794960739932811001,22068380863840977312006823049834243,23041659202071155018391145358700292,3451190793743317436640961033380012732593947950281135217612025364721413,51428221658716955171175075020800176937049340985598819807178504,51426750328292212480891235686560196586124900298899585295101710,51426921979766507088894556669561905438176368113164621947776783,421297580415724053397386360792774945745070286763980977493694131984,10304662541230402149902887970320146,28272977366038530042596051388967279698069308877018630123981646991703060245,51426750328292212436213510739815901642276422713478864793153308,421299991926306969213274982228637406215842350169585693925060292381,766338759169392657873704773588345644984374450346962718,3451291179967539375303599466061218195047946266948272546417330227687199,766338759303180795511276307391313712639107894508695329,6277772283673937836800515002238145564443824217039421484835,51428221679669773037946752495395864245884012147084496031100710,766335836299906133705439900021648280073068582643609383,6277862078334535447475809436634267652872551877534861930280,27451565562001939148586,4787213231199713579520076787789625,309522350517443509487972168,19797890041791246993900455308963660,766338758411036650036066546114045093446290474188320591,297423793991242603572080464,766340221518452861802915921636120241634312935215378266,6277847115116021595895653592256574628528899204484705988450,421292157171476153965323634683984174572376411330224656952168198054,35273525723131891068839,421296577035843346936215538570363417855428742126043242690210344902,766325604004249083903009316056648555644529661976162248,2693845784153945568554172952523,81091670744159159619976816494625861583,93546810197790657653528709829347582052803387240400,51428123614927877055225466016815651643329993251235232136736724,4129890080385985850172920410069,276876482798848541182439382,93544713905961930206591137111287445308414916734935,6277862067372291896589688044084673736044423380829816139737,766340221518327635233189615989449525359992158551453659,51428049968321774496635540443384463612815078253988474846097374,34075567362503164062262327970934751,6277838122129510484902221927569371818778087983777366585313,2416734624242149627904492613603,321258459658803450081233640039439797596134,766332913118111172777373661983410018765795389735350247,228514431472867653446971369,3451190793743317436640961033380012732675037979451516625561384220274667,93547211720097247318855778343945056051391198834668,766340221607590508382589594017278146800279481742700525,766338759793944191861459861921315692467782371507613678,418008781601079123881646238105883847726105499058829722627471749117,51428123599952233725635563768183780941544798958851478986862590,307092837184903274889719807]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2282074158117503337953091153215852656769993007323817068972848045506715227739168024433587472063630391600193640308521573579524137257160912002262280205611463074067573952700011536117810761498454541910323886952513232789159022719910312255597605955036770269671822619507089031165996283758792970413842022810548366452121906484853422556960732671003683833310269936735704814270478164821856032411731124805899920231291878112613078301607264222383227728986243394469637717291783144813098091548326035283599728494674948810335636735835317194373193312960640394723550092216130030386390624841411176922911011388995360773524760901912335666250291278519701412197003763404415354818031547700411365024219597249852727610019369736141581628738025821361426239329650208276482200944096572173641436959994859222251988622665218849435901420403692655785910490552271627506723288676814125060891112372856461939165596144040359173299169418825985886409979672330580264322411958170162295309396364982792815438416126926836001490445344638366588993036750333256123670647553480659633799613697810736582379437394970432290669392889888347187503902120710033593841961082203953982754466539446501191018937325089685279807463623870567775479744618673632631360541512745766010204727012732265184443619743740656626323600676800191261461929632691754224016195482171870024400713013800360634160069621775134005317062007129439205747067742528912502323640604128895075573543527072947422178035115777859174262456557230569290785131204518097586468673452246536580024651871290817996132075301557458095870681784993287775144052089632700211020403361601541477985946346480140129056164201612309284016106734382982696265383851797728017982595216552933348512418722975017532321478406953709181905806409910219601699971678054483759422270097558066700114716281088673875892709194437216961036572340443974797981885719054556313097235099879771493105510745831496422941403605126861959585603680073291069016793053615106327249574860130635749147837862834871512060543200167589512805617988762272836801730975305624038336356828678839922967648936215344383430607541455218591998201376060912640840149808933464043112497787428737633535832637874520156157164255486322626665168377802248938903065336820936546887312207211024510110749711972562938036863527916392714576049999680325646414199979852838716482841600729409501595993785170984863174813420288867262430612009467771352673565654466098752460969205613585846233921299807273373142281513244829057190264303597767948801159982449082475163540985885373960174518009106930666815805973047780166216083116680269809103059762896210413654613101424695745860414159663036369813207540676528446172270916340056627701362838083000620212315541827132597073021167136067430201125194857229157261407726886739975975443426866148127923033387518766012273644654882294741466450212998783807186654292598027517339620669200097275525100736465862191440134318273260712433949033426070820680757354915646733199573327947643515954603908443856839371083427360861403422813460725138411093127455188722196567528099188862182515560132161914584361093737593319509588487609689870113458271127911285709204006477598056035743418395342552438713050966667788148742381826147025908943722760831977752173970927491129760830713)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277745334313515002711805279429139773735271704130322083851,766338757518985062029273149215307298913050136577224845,421298183900288907117567019120325405767294353846809001744624169104,93547211611204231204745257472276489723310494888084,2287990063768978781201242534037,93547479220146613572222955900895761547629031764120,228514431472867653446971546,33650104145056227569820,6277775271713767750889148902194087623969984084720599085218,51428246193615403672195510420385985929466981027318068445360292,51428246193613942170558179517467782244634264744298412512817317,51427878379718357590963727631775533483415458125632339208220838,6277817185389633583938812198972922535242741002180343804071,51427633057697468861324834941852286906214834433311819806716073,51427853865776745194068037702644513802731402181909111295619242,51427804813938047062785828112105836734229438187117866433032363,51428221706609633030979714785700470258802472286589097558323372,6277865077335092401881384919760566658732650820775244640430,6277865077336965686258127060506338100867193294325892427951,6277859090295508360214322639111420878613803273798230126768,6277859090295240751271940271633722449994531493460158361777,93544713905961930206571330070658879180036065636530,766332911869269441659658766057409795497487145400447156,6277817186120473605585057780567331094473973105454333997238,6277817186119403169815528310656537379996885984102046937271,766318296317640132252232335938837538837460344926286008,766340951644725435125791259948418577594183835436101817,28272842543269737694708557669006453463270648391637650752354022550870077626,51428221643752273282162223116185629257178933805612962300735675,51428270755448963222787558076133583603991858091268749391212732,3451264850890089721088305236408494490586930215209947623666999067324606,3451291178963252071644139671147509449643989671383017210414292264202431,51428221643747523401840897681701467280263680066184451345264833,51427804813935489434920499031998910945413506189574937823850691,51428270689595160946294403484793689292208791794577968857526468,51428221643749716546348482042872159779758725652600549834928325,51427535058802432799437157845148374046997963944856709137608902,766318296362257958197234558780852812954230591067697351,28272734691963934147667868760779410713204189447022467430382222182853292232,421298184071967323464554430206019315192756144840194240757672358089,51428221643750081029706226761808323729929859381083478401921226,51427142692052023978193060381692875279730933114092503344525515,6277859090294750134877572597924608664192533229507026792652,51428221670691767587673423881704670188116828715544393106763981,6277814192598317694870449609988814197377828600054120100046,28272977328185697628134039120899353214847856281780840173902245203660943567,51428221631774902791674748188447775536754987640456220520132816,421287938689369804643461013637989575636044123323393874774868799697,51427878379719453717191725808964186247039995337897081157628114,51426946499695160943116290402952080566294092649515435991412947,766332912449088816821454967737338470586344544555938004,421299992220591011121199687902097569176566963264187967931715858647,6277808194960973498177599031617181937931386687020946862302,3451289536270836372797796252889301487406919106508587067569987632148706,421290349194524887941101782355354105389685829417170288105219338467,93547479220146613572222955901338537494773077815524,1328616569487384284585354351132468401582313,6277799224630547926496864526692062220871111149054311444714,305894244352561382026785003,3451289532655103179554820297583013926480079029322329084389528924762355,51428049896484949892319002030648293951519798059584341428056308,499305107032317927720136952,20446540870703805225507399933047033,51428221643752640084841028613443522546281396762200537843544318,51428049917438133535940649723187687882524304175027505711198463,6277679483434107968858793337639909579168100280764428890416,9168718792378057743943612610031991,93547434618656216510976672829459216237711880270200,37783490024808610640250,421300394028613961478249646246273980805022193348702756044287684987,2416744297862550051749718405502,275660765694750343681978751,30993978218240102020496085880811905,51428221703622689282692133931927930717742945864814929397592450,6277679483434107963409622682032875328807234396004547998086,766340949771441058383650454744974224976925427057996168,6277679483434107963409623168919644539904383991734173348241,28272748132439533598233296475744638297705188012495028721863003302255833493,421295370875916191537326180710886141725645141298361731293589713304,224885882910272572060250522,766329989401212664618557314084601601474878766233072065,2535573241236087290393057341891,25680462072491843957189,10170152595875590182269063092287167709735039433,766318296317640132252151206300422932155830526618808778,1043088753646281690694866412116517460240222761307144626023303293013800958320938393499820536300,173312764259221740385997819148637973564877786811778125839384990897720031121316148537643471337123056073494766600505410703988503039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19611310803494709897807186223121530520105875404818542132336982185024859147018086252754522861696370505322883556104007041651435560492141242406659241867997424890521134563116842621913595686991521097427244963173825596020057846169187432582073455358745301432797220406938785413082330657610318215256474601224070276787302826319156267820967216168824413587423367304674099508261878581977901398837687885765409576795090271777043808976882496496458022864020828017615201692104824974376808516336625940421246132138317823706673946503723578379193374495880967552791367954818721275868592312656636705085272341575654461446773901948851247217227735523193497004241571547382291102014591452055110803546578353212840058431224072408653930448087321862218937198627095351955603844272182886920990836301547633642703700912301796574642420101593449467462846503558280943480150738718306109251225690890966238157402632506513914699146288943088086154371897876669873737831354442661128421990115353615827233705661903104829802091295383421500169489302384231245363450726444755448416935682512578314039162729339547526162653224198812150834937561384572930643590032466683392530976357981186387733992647789817382001997214359260186886817982161775039867138943104130345571866868960212030445237362550963670125892703848408779632659651012556903612535897566563882199139472837226694812849088865413335755224338559175417851622317245257919957255350872007705390442663771191192308077419038323241633669811300382584561117380145194119015501482318905905281666340858199945931966478561813789583146746480049285917489425334601116150799255866675446988933217548901424072290947807765351851544782779083076766777550862572548115690209787172594474174213245600041673642456004619671744715891481294809839426347051894237279226128589242164208626115569821988806971022744213793882339591069525368260577088292750682072089965370953362190868425815016434976892249577185462623424982482452613890322968788684379412043095213455537287248576636270801908536340783225359779834749609540808026946052392793919786630274057861615313269496211106219624063167666078385998764539580423515534485801768985109258046404633288552404601009003821005146846978611183800466635226707346907782699547423667632353992972562674421393430836061981462407234538255210185614175207670936775852801189798872567643166832740519963777860161181604991085104649531479088356787545598252359398536424405884014427577103121796109258182179585337119933157048366587945631221867811255637518484499611486944244207355343879257846756570258293187207624757050290115502141390458512619003721861092498528447427295749152570731545472185215639338988534844153918327668819216598349248962362440689394652754507221833285261707196830397032741196148743332817662722824234476519232100614284593410636522437172980175117313256398491658478755050362162340336241568208795580058151649051053322863166719361921218672667903309850598626987128324508240127126193021628748855316247336671468235606640722938586795112893476978826788232096908150331725897687192317542364042741568427810499105132439029138458252849356198193945547247200600512394350573322554701404036960760449983582871591286131271505430696690055770329996246769858861631592765360371808966857476849918524821799005032293021935762733440527638237830408152811464)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [691494980519578966802372186125661133746756,164836929127182720034002120415770063479,93544713905961930206492086191665715447194000470752,231610352997525467147736299829604296238843596925983251453353678967025666798305,766340221518501862463752536774858967577783109837828835,51428221643747523401840897681701467271800756534966684055155428,6277859087371836063196560884009805141633057783641185628905,23041411575373391781799358620021561,1263254437762058349035416018315208904061757,127329077423441099772288425929643720845424634650454073394685837932233787711096619998262080,93544713905961930206541619509716030121608207577926,6277772283674250161570828415807663351286999302554665792329,93544713905961930206492086191666075933077356852043,6277772283674250047233294430962127064204439341327577428812,93547211611204231204745257472276489606762262344527,766318296317640132917333171098621479598754940631561041,766329624471916239843812866484148628436111089936544594,766318296317640132252151206300422932155764555921142612,51427510458054199590210712450568615119029328961297316487639893,628634168995729839272876082568388000319997883426782589007225041750,11419032459223868433409678490193412647375811548,6277814191503440422940924121077512860146444690545500926941,766329259007336593431185233089290060237076179677787102,6277727376843075540204786145821718541256726139763923792863,37783490024808343319520,93547390322061478910301465584595011118981736477665,37340155633507913839586,288967363785980987213788131,6277808193499115027143454054981913253558882066065238963172,504136972703367413351166949,51427633126548811308221328782188235617755549103230916633211878,6277700436983260815200103794828651283187372237684357903335,51427044579409776359997771513072361426248649158328519969125352,6277775275732718847587543682269088628193581201882365735913,6277838130898654113358830539262038703601318872411882828778,93544713905961930206492086191666093945276843078635,19959802654301111958844889001014252,51426750328292212436262522700145295033017022387048948463743981,421294969141402132538143927376104265636389528527237038344099083246,93547122408223437082252691329403399160650796545007,766339489429464257869893115734442876586447397637764080,766340221607530616027312098635145204177452361986782193,766338027749420965378729926917324414122240849657377778,766318296406859448594295864495926467574342958135555059,93544713916852960033483374641001965699791567893492,6277769289057261351742023847873055614230896121177179599861,6277775276829647902412867973354947538588608838424856015862,6277775276829469496451279728369815252842427651532808172535,6277817170041993091252041313793192574317874898711854101496,6277817185387938705523658303152846540489818225618529465337,6277814187482705135955559294100606465136494531535711941626,51428148134848491223177853524745869756717585890667975599895547,51428148134854337229727177136418684496048451022746599330067452,6277769288691841340918901057075851334615280071739207758845,51427878379704838522396119643352749263757524593950907931472894,51427878367732217109381362937428163114145734096929508539413503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3274726097356811405858259847240956026030402567274832446530946486420915851525830943635029522761014625626902005788699819489875580459876387589004652077164893790143320101785268262679248603511951087999052959324780339123672444640373489998979340577355405294684448048411809276650714260338783520656588765066563560362339213095240485640685642502081755390436619696138329322471082328438148602688358690734436823855513652777634299670794207277001609140439077498548589677135773009367992257562147403119616248581581101724732336903525133305075552845849845035550965249970797955931480562342945235032596494146949827245218987442156360989056157100973118641213328368956342566726174289682655631592340110548203535335329263358401937114094387437899691820090581420438146683034060884988217146294424981235057702991087065192916059268071112054538309669805877268198069383439236617412207351815578674864456365587041229606231928341601516372016390730516012321736596144589708695774226668256329068805699005280751426897286496026367455430248371636623026657362867833522627820217067669660576723707970333260497936981880101639223862620320320317445988407598730930763628535031576047336891907297749638482715721531604714139452031406891651039913177340653231816329597249292762559622521605445361637779684583919751961558587034032505961882071976688207888202253599752840512389054312094373957409753482353558206598358453611206364308806447891177044144121241257666356345302378744108067390543167153264463482812075840453115326385517707589164737452820075152611787062554903947131625720419238050572938464648189534160648882420917415307092656656350682580939689621588944425463706191666639436762339509424617175650565353777320483598057259490539374864818580559694693304375153600678425482459705888178194821709303388996741479175391756946362110704469408515987405117092224921152751223416731846321335557513671665725890105638454535854237702534240784385884024150109708811846702020010110757961489060065110780230470040356962513243106750845425854138361248151612305580151730613120722943386611397871331043813636547274248005196018248876175709966371924878332351018183853414715068425316082674961682347814847340513650279601733388617173360165219793256368289538734026941134631231662216619653612287793460064695017776585204687696539204458432413028688266487502348236731986309334425959422695157761762796974773482220844979901604664009393203748485899854128974608032851087040275994467289442894255912259173621103670364832388752073913544793209065822132629673259077929293150479619438207060798579346952575674101258469497218359682969324610412340764150036588227935672139419209750894332814259139437862825778587038788611071812059909244188877534004860965658094168485493252367635789295604141544872548311908804577476986060416447254398930262552596949039740312941776812771008662672770412119121972778174281398255929081133557276101692983661686047804255363848467038771622510306817823579615526372706189472143593754395681395527479944456456402273733943809199358785793570810031974338670891572739550305058357611399164035860625494316664962388598365251222577676805088125857162354825769060405564799337889976947306176279862074480)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451251678215505441073776072383585255353891175266599768978196927001601,766318296317640132251583170082125983845423802505147394,766318296317640132251583170082116539040400469176792067,766318296317640132251583170082115948636486122395776004,766318296317640132251583170082120671111072979578893317,766318296317640132251583170082125983845436998255293447,766318296317640132251583170082125984458005712414880776,7700023915606543264524587047573235464484318716058347156489,470665730144193220268757399720147974359725827016992456239019930634,766318296317640132251583170082115063048629007982048267,766318296317640132251583170082115063084684190058787852,766318296317640132251583170082121556446684531172881421,766318296317640132251583170082125984421959323209872399,766318296317640132251583170082120671002968992040989712,766318296317640132251583170082115948636486121858642961,628634167647029000315634441245653623174866749837034415883153749010,3855693661341230860441660618507452208632468955255575136935814864876563,628634167647029000315634441245653623174866749394366621102472868886,51426750328292212436213508745730261550872933992432726551999511,3451190793743317436640961033380011399876981540080802536417483758810136,4745371901357201973665672116379100020943812579699664901790527723713561,3451190793743317436640961033380022703101960840012544495030475078382620,2104868619471074540359590590388729811608134530799627376322276303603120196716475421,3855693661341230860441660618507452205954873982177937981085102826370080,3451190793743317436640961033380024032816367993731029432810842561754145,51426750328292212436213508745730261541201527327416107957531682,421287938689369804277461063645022302624770418079122734383008494627,51426750328292212436213508745729588034113816820122589889868836,28272154982345256440962752785448775711398325635010734164553918952316875813,28272154982345256440962752785449145944596035271603996120843162630916289577,467374721029550808184447461355033273013029783086845465788949247018,231605493615372340764366870818399448533548013386912245303766436767135053689902,766329988509161076611763996444251385212135850812814384,766337662820026536623612838834086073937627175791801396,496993803061332516943236906641065582597905925895694466629375669301,421294367103668731377974170379838303712122123156191745093848708151,447628666341696335678587831164345066883906265870163119095721243706,51428221643751907906752890390456078335970754734858048317600830,25256592911138175052168546482111490114633675798353649090010726316835586223029918020679,411052636774753270959322186,23041659202071154730147572651275342,421287938689369804277461063645022302624770418079122734383008494675,190490342326520970836237118592612239247862205446608543446731563463342572597870746250294369,421287938689369804277461063645022302327630958875256206977661449317,421295370875913197285757490592238952618691603439331848001582183529,766331816813477213011940024087499735372422920575300714,2287990063768978781193726243992,6277793224799211679564574629103007359078216456518897677523,275662536672268805509133524,496993803061332516943236906641065582122526069592252158472318661869,231612119844614925087343308446169034388716331642555220414951114217536880030993,6277679483799617193551745505493128531700906402314523161906,304677201370947185488082229,6277679483799617193551745505493128531701969269420916127156,658861771935386468185754054917455279076792,6277775265867092157429515742223782941392470924419809588717,28272154982345256440977723312229681799071152334522534140736820910771156463,8544958626931200248790691546821618408061019741608669114635521198316966505138185728574867029014015]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 232079123643701526275962465771952570903917188589735643802393206308663636555253376780541352126398705173834810947506506034409687229390148989736055182770215950016262935890864859056835686881177143502101064133689458884475970330527100249885234524814328525162282942688917454583680389008608400197123002130924294125433864560971940679306657588265868984598603859958645451565405335837636877355984219598459085977182981928124204629263546278352130425693762543661757710590388817102947246846088778418398570291123998202213398793439974394637096660466582496074229150397705858967269593824096822176028472328853518921601046226592192064426571942773530122339329627096589826940626919226766864462231912932480823176907118049857353160489705858311938122636339834305507652432433131160122519348893432642527838185236693727538845989670557849786352741147247432128440710195676167945382375469906702718167156870174841860308313933048602327622970207504321000362402301346467871730826445329843845372808573392037468235331606399268648528759737218837878187905466697876144097961863770442406543860029324753904296908000869353025511973061607777166401629113761976858850786337354412949910979446677477836860419371436926719349403851418455478530627503038465290620439475538291985711375145769606932230863381315686873150370782391006192101984740170411229744785317061088241473090559818611679799701456491308511441059093532239431790484194325747395332610348436725375773248603759939719267432400447353595840109320787577043953296372289511623142539207541365983340841080884289782339655328553955092904436735769726038606276538252740069387928997511983174348837576409774070084417868419156708157659990097980651716634906679161431274926642728090671981428416305104583557391157724926366162081025030992178743907392185364413517062222367229629926924254370472452694648429147616465561320955087004019842602766024961665785424911558564018534542575657179666023769240160940025843649802121816891040946402241377399465766163042296995732648635880873131760227571444203307022144701685917756417048818606385612242614567499777352702989787876677226807818454179138783662410659274478820608583300777625664357722986385486417623946053510012966307893870988694328930789610527106931310736300590329353352244654784755712795776428537714769945378162652409744025575767799415731085043112272696938704731600466032430789021589949401776616987795264015337437887816684306965561594675587455718524627024868469055548961938052403456849731672364466673955803475813705389630988721409727895934959498063112519136617597606172229104547420242206862856499628926987705167596826835898432988149314612596663794150164936227385577824553179461605901061130461632310446796129759676971348713090985005881162339463904358022432932041506938361544945333789358216028212817623348526628141463106616012248093034220357668002076746103838251555627868670726296614713902174756398265680070664118186808736745891831828877925236301265501668933993428878800361626343335223790885596830555039844270697379499891359360691730936989660030167032309163655893196998624521109557491798127189657529653999581760643919387062683646365225501197073105468270)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766318296362257958197234618212855031029081419495683720,28272963787327891864809710799854328136122720240492398938578956901445187251,10170152571281382853817159777621700499999340213,231611567623968102873157711056753579813633533541834554691908583889185559983895,8544978998285003130659800033132280316463430195433769774901757529923496351535841427214606933571368,93544713911408442162748359225587971820352430847831,1897358343914901208963739505345169197423455971746500159441273403463136463744841560,93544713905961930206492086191665751475989945169756,766318296317640132251583170082125542150386747978987394,766318296317640132251583170082125541051508438900586477,51427853844822100093426884387169631592454991110496516723619832,231611125979654435710904734008293128092529628185047332169534295433725814945791]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 40359380085077950232431289692618682916077656541956719527885414870655741734354385731553953268130882575035559924985493896024958841114832648980584400676086908672557814239153373254845005492100713361489422100219269412883959375656871251225357590482420049139460514600302707225002872217742483223895809247368645221909082993783521610572223769084707220007003364547962407332852362484453021719304008589659796708265625907379230576188617980093680148448361819869653370897122781019230024980261565133943205703895702143414909438325051771479900492551563785898580100232194376443873881447932509570181800607654924261002001572618112822517429709414070239114794472714699155085633656357070543304904983573376391437534753730455308649439258721107911796599472793902376591917442617524799707740896306037047607483746742297296085672169878543348473167601875815022724797265109287201196128913612687739357470131964094767728295970240711360836688871233768515161555976020571184965742097383555141512895738520237677560917343912033110735376741448704505126553938044973084465869032353433998698601188311854205243305929722615489374756433348780120053858803612669178097598658058476003738899646439369837831327057810537985453184963610345602607499917268319999193500374218820831687617350995459455813768111562257812546912163814372112613811246891126937020804781744524787409975350461717471178167887268365085981820141539431353380312190131238157276863311986541699791775623560652176243466237538893491760332427149748266497654665032382059541494624753259137185016913463495703038449523390726561568159061575090627619457968739688665495676960057323742895852828782338092124764763319232661827036708404387520277676456367096754127417799267385842900337693706691180482984263342131114292513610420584198707353173994630448375268753308611050629998530251785826627324976778277874775320834482766122428669103637869485115128164535712807728367362190096829429063125706002369982614016026777318560717850166563961647636339908893610752609008389335153578372074763126891972541970955522623636727203119945830135139004590932783088139345113476792997832741448951711036020854109104094201936062045039283782445934607242044596886852838742622632676093736305137207884825845375072459123881135839356795147899389690365969205923969106740353085613282650794983280390724518642692038888184209129753393626653092344194998358562129388012417414625079958114417271366328662229456703807681207781251296423271664255240974195983785259314999499542066466779331637338334672153132934955243181181906831269467578550548137324458495904325791532652473333879064028021020062326049161689781788328608356729554337193554915895844678590605217748949259973322196984322570386042952518232091015080039656274026420981054876844752992249683475354468429494888046840599026820818977676313237222498907902902284013737727974226708736313079649484)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393924860745101127125204893822438067321254]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 423 s20 14336 (Replay.Compact.unpack 423 14336 2156075873772018691670349871333126289781125333966642066314936133575128606653316808397162077611168838842121507489928784409421304653840634578736251627862001209132886429464218644964184593445879685981035041514021741300111335967576339051886884083778724990049074570988468127781395333855932034292211503268899330929202988670417466747042477505943764175774935117969213364606508354122479481077834408492096897263590331037516691925949478745196000518392551426216788599593347659121347496460273234658846229052954750373066615067081913625754723390313261297281621560028910476675024188769015513229963756124669665553025322623076083354146479409983670507163082885507671010599493131194439072418644219994267697987730854874735553822718584991251730207167294586257351816441277171633960139707980006587498045734188310934223708353207058281472382612906935721010935393153589425518665436352623965910218479855430706409413496545355666622634472092721839709327725185642754299362155581921325066217855979796409889395441967682034010196874089165719953842766640080779700548444530453452375856854584460862134518369566346083964560339022015371264720267193957232889567503279904576820667042248096189943749772460493413351473998029843980910756120810104801717428257732015435400508764825026248743521035367472166700492689875599730313058215155010913444470951346668291662069925384973957172082277052314158807701099499776795815463474357501332342365349888805339812873152205456338721234888561351802895417151945075411016382004095828223656207409933361238683339424291428803068861221567079415327918756968880533185273011186842032562498636174863079069404621750246757883043366561367821718486854618219339442930299820783893798715121787600323360930869825410455153376140048580476587302229665786403232133694726670564869755701817590560220349487996644806248685253658747488544133898326402962020401782620618103844945624174804362126159271452710196885489169628749068798376136747034640144502395176069511732021977338322521767271891903905265706190209497974566359504877001421531069876388665796670565346209385647799087438112581836803576285869395254531898875829468852098495923323499201683894593588676638401724800550337964665659052500696696660466374171135899761466400143483116250544088972962658624648430909212909433525109667608218111217084105882708676659254089236343057093323649961459466876)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437020166623718548621519961407634508375432917300237068926976 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14758
  rw [show get s21 14758 = 115792089237316195437020166623718548621519961407634508375432917300237068926976 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have bit9 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437020166623718548621519961407634508375432917300237068926976 : Nat).testBit i → i=45 ∨ i=53 ∨ i=153 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437020166623718548621519961407634508375432917300237068926976 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437020166623718548621519961407634508375432917300237068926976 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437020166623718548621519961407634508375432917300237068926976 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=153 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
