import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 41232558546947) (leaf 41233498071043))) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 112709673787525))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 25840603766799))) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46732801155093))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 47830433718291) (leaf 47830836387863))) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307817394327) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (leaf 51129237069837) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 52229017165839))) (.fork (.fork (leaf 52228882915343) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (leaf 35736342749209) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 106113677861009) (leaf 23642117529603)) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 29140078370853)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 99517145063587) (leaf 125905424130211))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125905424130181) (leaf 6641602578041397330052))) (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 56628003282983)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824393) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (leaf 58827026571307) (.fork (leaf 90068884532267569981440010) (leaf 102816082649251)))) (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 97318524510375) (.fork (leaf 97318524477583) (leaf 96218744414351)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 62125695688749))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688745) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 62126769446953) (leaf 106114751783081))) (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139101174472891) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (leaf 139101174472885) (.fork (leaf 9298023808193998979228) (leaf 1564735)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216607263) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228420168508112928) (leaf 141300197728441))) (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 7121298999747529801888)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (leaf 15503909063) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132727140427) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130305886871693) (.fork (leaf 1712209) (leaf 114912724066449)))) (.fork (.fork (leaf 8855446076609906966728) (.fork (leaf 8855446076609906966672) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 51133398212635))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 51133398294557))) (.fork (leaf 68725718605853) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 139103053766869))) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)))) (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 130307497681093)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))) (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66528037642343))) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 136904835916005) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 8855486620552901755048))) (.fork (.fork (leaf 1925227) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (leaf 139104127639781) (.fork (leaf 132507057823949) (leaf 139104127590605))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 131407411994799) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 141303419314385)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701)))) (.fork (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956283609))) (.fork (.fork (leaf 141303956283577) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 69827243696235))) (.fork (leaf 69827243696219) (.fork (leaf 139105067229419) (leaf 139105067229371)))) (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224653501) (leaf 141304224522429)))) (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358887647))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002305)) (.fork (leaf 141304358969585) (leaf 141304358969537))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141303956250817))) (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3358995) (leaf 3408153))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3440925))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3211559))) (.fork (leaf 3227943) (.fork (leaf 3326247) (leaf 3408169)))) (.fork (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3244331))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (leaf 3522869) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3522881))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3342661))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3539285) (.fork (leaf 3178845) (leaf 3391845))) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3408231)))) (.fork (.fork (leaf 3457387) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 12886007872) (leaf 14227767303))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 16643981319))) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 12886040640) (leaf 14227767307))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16643981323) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (.fork (leaf 83572547584016) (leaf 95667175669776))) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 85772107743256) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 105563317338136)) (.fork (leaf 10201194520) (leaf 116558433779736))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369446043676)))) (.fork (.fork (leaf 95667980976156) (.fork (leaf 105563585773596) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 138548935098396))))) (.fork (.fork (.fork (leaf 92369580261406) (.fork (leaf 95668115193886) (leaf 105563719991326))) (.fork (leaf 123155906297886) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (leaf 139648580960286) (.fork (leaf 95668786282536) (leaf 105564391079976))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 136350717116456) (leaf 138549740404776))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105564793733166) (.fork (leaf 123156980039726) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 123158187999296) (leaf 125357211287616)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 31 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,151735020720139,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,332092513292310,340888606314519,340889143185432,464034445496345,393666775060506,464035519238171,94568470122524,376077273894941,376077810765854,499223113076767,499224186818592,57720213538,62015639587,160547220000805,230919187501094,178140479787047,459649822396457,477242008440874,512426380529707,477244156055597,512428528144430,512430675628079,512426378563632,24430153777,398961164933269543421546547,58794086452,63089053749,55033827382,63089512503,63086891064,34536232497912903700538,204530908565563,486040249208892,521224621297725,459650894303294,486039175204927,521223547293760,450852653797441,521227842523202,486039173369923,521223545458756,32174977212080062009413,477245766996038,490440443531335,543217001664584,477245765029961,490439906529354,472846644777035,490439904563276,543216462696525,204533591281742,490441517404239,486042931925072,490440980271185,490440978436178,481642737930323,552013629591636,34536448719079703908437,525629111111766,543221297156183,512434432610392,525628574109785,508035312357466,525628572143708,525630184984669,521231601340510,552018464051295,521231599505504,525629647851617,525629646016610,516831405510755,552017925083236,31947657317,33021399142,33021464680,31947067497,31946543210,31945494635,33020809324,33020285037,33019236462,26576785519,22281818224,66311590001,67385331826,65773604980,65772556405,67385397366,66311000183,66310475896,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,274910391472257,266113223659651,266113222611076,274909317206149,274909316681862,274909315633287,257312834621576,257308539654281,556419732115594,547622564827275,547622564302988,556418657849485,556418657325198,556418656276623,538822176313488,538817880297617,279308438048914,266113761120403,266113760596116,279307900653717,279307900129430,547623101239447,547623100190872,560817239724187,543220758712476,543216463745181,279309511921822,274910928015519,274910927491232,279308974526625,279308974002338,556420268658851,556420267085988,560818315169957,560818314645670,560818313597095,552017925607592,552013630640297,33649887875507965694123,295012731564574974149791917,311907879299243541086212274,23909610725211147210931,10469216436,36780085430,38390698168,40538181818,44833149116,3490025662,7248122048,11543089346,37853958340,38390829254,41612054728,45907022026,116561923903691,116561923379404,398071264547022,398071264022735,411266478346448,402469311058129,402469310533842,411265404080339,411265403556052,391706724319651455163306197,31289353326164871090390,394124871286943072905269463,33945864629959086248152,191337842970841,200133935993050,472847183614171,481643276636380,468448598135005,226526510551262,222127925072095,508035851194592,516831944216801,503637265715426,516832481087715,508035312226532,516831405248741,25962752079892577304348280902127847,101210296553,37635807919851809476843,257527913381994995692802287,111947714800,86177911026,110876397811,3733767402735228284338795843829,114094936310,473913975381508598435877111,494455678061052546466844921,295012731600610359648588027,113021456636,116241895678,1911609144309427916660282003712,116243075330,301056917940763964056211716,24989077512599129068293972283920645,2416744296976998214624686018823,2060145021258005580073207730440,228513546299462681098326284,461828554846805749273661710,85080409585223917500413821525277937935,278084965896596592349352209,3268312835528038054057002471699,102823137557,113023684886,297423793991242605182685464,28042366043830084112666,229723062631056051436032283,478750269027835068952154398,3819501137640591648,308304126367774272855937314,2525627403204806843238224007459,113022505252,27747218134252147839270,470287788290532664729211176,67797605706495997883648211980384342317,24015571433298488652639064568369455,233350725533615477018628401,27009186215327559356722,105505788211,111948763446,301056475002715806500065593,111950074172,4129922732009881355041239863613,102284038462,284130628156466261864091967,37634727005355653271873,114095001924,37339687195366940021062,295012731672674566863458631,3723878399419406515654096589128,2357267556681259363553881133385,308304126367774272855413066,302259054529800367040696653,297430878405763610013012302,24339961177118580650671964993720656,2436495720376259463441191571793,36749283289814641971541,308303240906033336071000406,1822452069906183584195434549591,114094805336,101209903449,3763492480381408740881655828826,302266581756288516842918235,101212262749,29856974740725743986936139547644254,696982703330798953933988280747377105998179,5397395638355251557166957296275062692178432356,3179170265135377921183987667301,308312391481982579375968614,356638134624984820550340968,301058836456188620449812842,24989077542822864908519858592584043,70456386216624323759461067773664432495,372358007887384040822149489,297423351269384840449134964,3050356800613450062417428124023,3050356800613450082208637423992,30992789678531565876414272769593721,30992789678531565930457468298039674,1938453072505124126963317885601132298506620,479948568225676996370370942,301058541254246842370396545,297423793991242607867564419,24989077512599129068293976579412356,479958604479581744309408134,400169500385016218778800519,70457359891139638563532955323616924042,631607277945756658586032111525664624611724,115168022925,116242682254,3773381483992360453135567294863,3060338910847023991884305273232,504130922225378620865122706,1938453072505124126963317885607733932200339,30830530399284500837764636974944663,10304662541229516724192954207572382,308312981777792938081489311,302259497341767518455140768,30506011848043778176258149627236769,3783299521304960605267365433763,114097164708,4209150892753042071183292895653,115168154022,4129908222390964493305439719855,296214868171627981108875696,195868859424670205243167153,227305210955793596409876914,27585315141253940271372237661835700,3723878398533908723922275439030,3723878398533908688737902825913,295006385145928715806052795,102283252157,2436495720376259463445486866878,115169989055,3060318349957280364977865232832,301050571432061101766021569,3763492480381408725488492253635,25962752096817538850997489246409158,111947452871,113021063624,3763492480381408776077034000842,301050571450086497807176139,2476177510334501825987165655500,305885979634683029876969935,461828554846790343225610704,696967412583903376551116235834102146798034,372366714822651027402133971,372367305118461386107785684,116241764821,295005647150034184015811030,36749283289818937463257,67797605706496000835523644320311874013,305892768703118472924631519,34831632655246777520609,111949287906,285340734711801393967174116,301057360662648111433388517,2436545287220325404174139560422,84416120135595684984141948115236295147,3723878399124258614864468775406,32470161148251430588912,454574999821002989960434162,29856974723800339718409370964759027,37192743583977506771445,696981374102783361978372380764608531010039,114096771576,2436495720376259463439580762617,28337117550869238256123,302267467254038449236808189,166173459780912401258740079934561128959]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1304549734769305412206524686241259430517930637258748981967359469913934588917182932407829320055034383451487125365095529514486835135393637536682443178319504940237281253997246356742078411195206362354612587385318649417736534801257077678529430399184517150961813989063480939579606202538795212261240970013767520232697830282194914339569082625336157751467243220129346280436369570213349968508682287921313454060014404601622558092350771758626803270799207551096649764354873755547080869099697177573449824246522253545567799293600091525048224201300691105220701178506217521016891419614261154866735084443456911382441943470746395474544185165719779958469313803447939530879222785717739461109798384608183422202981418384252530875357018196918530105208975197267841353432322071795684068516698580177215976978285096961071106475897594863557121515204662810611508438519184714822168519828491178004072319261513338050200851557765754694840834983482964367005073915604351186123904413086252037437890876465161344108406097560598550928536768130846725850259337679443936241751693137532971939035797941815220363185892342482994866142831885556278058330465938989463730179567825648490686212579700056315386974838865731059474412800538623837851202283570779833471850419782447119928594089964887827568820772703792492360509482410240216558290534469268299445152395333062791415468868134099674954103689808411251330003597786666124775791185321457225945370317709180853555267808908246709851956168041598237653557186880227784495948384144109802434129252555936973371244228196630880693723422269845279249663809152115663334220059458685055798069662952337502163860670116109830691808563852092647252664273247510980424473711740479687900683485495066808780451887353828057866798494030924221987346089442422182183781371140570136067968730001099481777565112102368566561040702694372475638804634648110967357529823935987207260037501800196916402121099565178480553090774766778364714969504024905868626448246716461735845934621043440291514227992232575534842080383262290908278783778589387447932177696655379272808163808930329042386902811010966796283763791968527684822303260607261834259654104847366637251951544463344817871818038984758638048525148160191239570917488086495921928284054282479465363090460936299500599960498318678763339313057630896726311394454384087735822759162288815719199203063705415928704238505236744288558429475763372349514132310870146143462325473625468886386152052635638737187584247774525414300335326950476591753448579669207530386123002381846508274031122484043622094691484322599345739633515715772009774205199345612751475238991790171562743060484422166336552235258388304412508624890015448286780697120207897039007134088487020413068925930123775945586432684104681990780957257406736448743996150227658804933006014038057494616699485366109717685059790449265817094075948197157430781397287835331231191916010220849597372407457200268935355592743144531062852920373789119419559213009531211355912218628350263455873011984733856163894391442196710324735120664842018778949508787476631292799536724729712107596940199467522742820575394437250513298425273233699184828750808479676223475570150835408332960628795901200797485371717148499046408230253270648370052610194222324839598352558438851763136292371108126571237356434287894552580310891140505583799255853199221716453100940116443473334922410074488723950490367371797771064550876274748521752200195656432073640943545381786744666647887499988460499756747610984781747989913651821903177561607965087553770394203888078559663892396876944549983882481174512757860886779514716765952529704050490537905884635880215191393092161973726420932188956849696680347142223254849912137046747758256680820066503071967963415087404314202019927794858217075162659640187744374985592416657076399498858021294934701978223464582342645024578366534467785978221736851345223401307826384008207278591106200960500470417189367283526798279015120119237446881823573219252354008593119587191443036359942408333009414025288037497552394122250814884163780133914397930435831207075588227252871139268896374025699522196231039283981651314525861673891157989577853625705954694314779580275716481511789283431791096422284892138126486250313550360490013851903628355630834065202266025054363496856597965427797186436791843382240361555965658448819500850292148464235496310725415308613276984389227423285286660903286140891506568348402109341928402475549698)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20284846164662158320711406885868032,23909718829193849737730,166172485690399667443894345174160052741,33059484033738884518407,2476113429001218344082526769677,32321614270791040504336,270822406859806126935872018,34240472037204135481878,301058836672403184003355159,32026394321216353145369,459410703171527897864081947,3723878398533872701722326569500,680637185043761743939122031412482794525213,30506011840789780536690616122511902,1911606726310358863196350616096,2416724951802412891149093474849,2466254644255463713359843562018,2515784337298990773616312848932,2515784337298990760408751542821,2515784337298918702814713614886,2377133843235266734448454930983,308312538803685196372644392,278085998932265919352672809,290175257038349032362086954,270832296512713941433979435,2466258271770918555125734707756,307100218765186210024395309,290175257038349017329701422,2278080503696078498078355624495,2387030108518604211642667373106,2466254644255463845301238895156,30108185147923100734005,32173968282603196322358,33945143970446965805623,34535439789602838221368,31583672463447323906617,30108185147923906335290,36750039967126250623547,31436639013189729227324,340930363831959589640278589,285340291935918021595533888,233350725623694065024930369,308303240906033340366492226,279289906697023172663087683,3763492480381408787059264885316,493256788495342665231176261,493257378863210619048628806,4120007120223468589941995541063,4090253029095270880087980479049,4209143638755366494641562391115,113023029836,475112864947218479671546446,475123491568991181428036176,282921702282790831819592274,282921702282790829672108627,282921702282790825914012244,282921702282790833967075925,282921702282790828598366806,282921702282790836114559575,30255578934535570723416,34682797512225863111257,33059700232912230158940,33059411971749752869471,33059700202125904581218,454574852247070182097588836,2505885652097600298778958631526,18662035465722109012355287631270503,2060145022143449308805405610601,2416735833167861145145346495082,763345239154424281661693725914047674535341554433790577,34240472021809630515827,20447046011897116604632826269274741,308312981777792936201654902,37192960029468036305528,167502525477800362327216208234809528955,302267467019816075650634367,2416739461273719753907621892738,27156778182317086839428,20852813059522141571217234651484805,2812866950717532497529962893960,308312391481982578569745033,2436525944407211570107343934090,264782796933714012697236108,34978161647371867460237,2416739461273719729718365950606,28337333651061303841426,166173297343346817027320409715485774483,277154422952952319775224271699651990167,250569863037254002317148130494045098648,37191446432920582394522,279811905220486822755186768686405522077,696978715322273223973710376501422668944031,102285611681,277153449228916991009379161167478526627,31583672470044662272676,84416120135595684984069883924128600742,24339961177118137820708011818652328,460609592719251970575700649,4159633292952730481638818845356,279289906678997778231399086,270832296566757136962425519,37191933081186291552945,32173968282603196486322,82955899571,24795162489736195117748,34535493832798366831285,33649887725956128477881,305890702469599640033039034,3060328028448395935792596390588,270822406859797336212017853,26043881727984345999176293940335299,3050424501049698372588841571016,22717170333585195676965467746669257,3763492480381246525530747343565,26043881727981984815934859117728474,4040787420632753455921579234012,3733781917667456045622029193950,2069121502376488532258625379062502541660897,2307797110301061415532424598243,2436553755900015493231129432804,270832296512590794252620519,37045314008291889779434,2436495720228595432264582238955,28337495925805704811245,32911838036754411623151,295010370201160965587342066,75529227005228871135702049142757231277619619600500240580481780,85080409585200949090504828480282989309,265995560126495510560412414,1350403942564537833399225782042702287704834,1361255759516408360197053730528824851632902,18174891159040117457306144616747786,1350403944430539332438731522341208832807693,24096770406033785638477357816877842,36455018197933184127764,1285060426603059700621434340163621928047382,696978714185903634628921937929201616294679,298637737613475652794585881,34831632655242214118171,2436495720228595419067758449436,277154422952952319775224271699652514593,1339506269843228550109280225200330029142821,18662035482645004055269689734992678,2357267556533577324573147829031,1372184672503439754331684607323863545418539,20447154954256206821151155791467310,25714123101295973877070237177899863084182332897270429345059652,85080409585228759254296400410623382344,1372184672503469469728330842999769879417673,10527198677187561034098093502017245674793341772,303468423089315756156588877,28042438110221288936271,680641837260320210849177688211651086848850,3060342529211758617482721497940,696981373615926269470915442552304879702872,10142403264407387126731452154549081,295009779833293012843762522,37192905966481298559836,10385811996363685016678019982037854,85080734113695610434880810926968804193,85080734133492979066594167933251490663,2416720116099134423836301366120,85080734113695610434880810926969328491,259947093583189105867264877,2436561009897618968197820126063,24015403004543931401038843736167280,30992789678531565876414268742538097,29856974740725743986936139279143794,31288488311733822854004,10348765486363578996136925444242838507454731127,2287990063768852693607158780793,1238086335986491268133580739450,301058541308287839143498620,163512731624609156033699744005774742398,1361292982525234388692270779564035243086721,229723062631075845329589123,36602375944750834127749,305895130084535885419647879,3892234614885201898028365321097,4143813095423579018,3763492480676610735434146157451,3050424501049698372593137062797,24988522910625383073479552463049614,270832296512707344364213135,3050424501049698372587767829392,24989077562165678022353925388407701,3423140386208715671,85080571794990405781694210867874370460,10304662541230549831941871387677600,17525824341162468728607610947965859,261155133526676654541411237,222466703393909317098967975,20203587756301701877242603798270888,31288920883831541240746,233349840089919731243094955,34241282748907394601901,696975391846130435672271264922239427548079,2227012519653604516969650643044061765899184,20284568800803837126079475362960307,30506011840789780536712614946050996,2377133843235320777643983377333,36602447894566155883448,28336937211149866537914,295009779797257610433041340,270822407868680621777785790,24989127097901136677734560738087871,301058836456188616423281600,3773352469772257303688146195393,36749337333015270101954,307100218765177398093681603,29856974740725743914871948171449284,305895129976429699126924229,2218584419258772070832314258375,44214974365898902536844484252674918008472383722441,2416735833167915194939288622026,85075865751010491825319086883372405707,4120019202840080170391631827916,3050406367162404153156858975181,1355848464654430051053393725353941399507919,3050387024349290319090063021008,3050387024349290319090063152082,203121970107112593835693011,25962742118343085810029934066701269,23041728506159402168703226862932951,166173459731331928607828339608989144026,2476144864466783296991169680347,297423794045288006176936925,238184952586128548187149278,25962742176372263129407868882031584,479174071467806077403963278084087413871587,31584627239762734584804,34979170576848733148133,2476144861367676229619079418857,4961216046645559013333707061500437705383795203728139156757246922331125,2080010538117978362873132813987379904910327,31288416254140858668024,1742394604828461926033329764587769622434809,14273696602754760098085593745319068513672270842,307100218206544116048729083,748379827763641399067341153699146651391428348085277695]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38045380164957383597871551194796693047239740139007948828302537458311155303180741496940180730475642829711439016961822704694643066883316705999066773036027635539097262139734621657919521716471132161733330792004694840221385632376321547284432326558320444406133692700049635065716790080688561785666609786379291190528582945678562746487334832356928020849201792957545432881138357670861438787770012676772700987107216351682011546392472833188715072820728710487705320623331260659195040094846921435139707220445179956834030727403444626161019866727969540802419274625910642731999389169658663354397253711919635289861265159620282707442039366820533199366281263676213647793034334167190690654596846766585937118658892100623451540560544912772255801544916657703569223405884186399709812038010430821492901334452283789589637022120942949648082851742595817859728470787256362029010865552748463888596704801365800133171336131368963100675324267497894733424114960768884867257991474234220706711658228060458412193108605209901906000904358991163750241430441989511517532109180413397353426484675778958694479469790072992619654160298739135992915612000250474807723633105095913364741524374342631941534457066443373510682890101925769750594180476144933684515218508178580637197966531645534832433068086388814239278308414756168688342942329766871708180520263905978755564082565008020045162460993637058474923730940784286214686118708272267420630522968624662005787446966803895958867019610566058745255990593055508942235728462021604421235409345208079315010177098960554787538658062169280277009991633980299514591540008643440474594055295867445712920486815453821255733744859060463878134656322605036202156541637590789393168121388986342161382373090003756886553843745061258352093239534653818043578703975469823517402908329453926100844209213322849057263848017225775868227219501454578179179601383426030256033833268192131510699765127155955732463306447309396246037561662659763525818013848356394585374142753624157365935943737411405808393655428417164797529479611814131732594543380763368907025239554317179038213486839647396071067676287707050223506703872309810457370665222441635486787994187411611679190672207409634826924569147116983286176873007942026384595662932431841785129583664049110128894679373160049946929871988741974046787858169379868517963693418988305041971670638625093686171381656419553299668749898352818931794361571698292465922071337470766902494658203706149627245171031592624891704508164251462105190690623169334631846239422530859077109555274998726533044232104886387824210357859828503747802784895312285796820523640631097875247261651160931958836267502364912269064648355387703564835596292985619369055917255382550758543618261899846222449050651909150942057693856353484151925750612633386848006172387425671022831485708214013773683182168901240491528320808605173079205522911337641147721325081631567000303348902145036726002183533624647298037743395869273248814679890519145531313376552393414067693427610267123319691153869643432736334218128278333868912732119893448065026806140985196193311677909809254182046170998147203778101886852521708730082643946537093278866753423422221282094500206585236109952942617021897939452315615073606028604993208752189584683271210918458608511263516788375135712651333563310185357434452204796482003498028085129993242963385272184435322065540502036975726199302911805767056913717861530336914654964463901629346602024781707520024516532718536075800652397910703423014454655786421031090638005918941161898326099747651890612174529303778469897552391400368938713204382064138146969426726257866975080027053124901651230248905698437993816633762651038950585422892103679392722967759132854571972356707157049540572856569708205946265809430073991360576105309173116400386652884214823622982248354610783922581341138037456754526479432747328208488671917561352044699296170029652563141239239938546792044031224680754552414214224570186102694426022232800454526964)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25680714304861597832282,422945697718742502735676194915290324444318264661721629584572683499,2466258271032868549236211324141,165508034338064849650767211257847092465,302267762492004611255801074,301057360662648111432373491,256318840042486368486102260,296215310875440560202355959,295005647204103770776638712,295010370201167567222084857,3723878398533872664338930373883,232138552528373193413137662,1328619227943772044800943143244340621481215,34978125583382422361344,1911583752734730963988171494657,1328614575402378063219024355055203444069634,25962752079892577376412470936081667,2525695103493445145635467236612,33832128924828120125821589575046405,33832327020619486815331351280915720,270830672082147017692714250,1355847134777367443424022051067576982705419,2436499348039234091454317663500,19797899940475415060339222150616337,2377133843235158531507286447379,36601078573765005841691,2268149173217337386396398687517,299846662568207817819985183,243021246520722781740602657,30506011840789780536712614140744994,1911609144309572031850236908838,411053226980487224038823209,24339961177119318538453712347698474,769333011451739296624560496185724380200899699667277142,249922448552426884191353136115234936154,1125472090146976587334541048940471128627731409701836126,1260164081043365354423320582969061690717506918068458857,1725635716052277872317190557748895400794567013075860139967214126306668,77466366885723369278095657106457959172635198100889,92085665475806835748377663921159138877670012360093,3138913080782296884302281876512461060319730860338083730888,4209140012420629508509377402315,4152246498888494486022717703576191641770915015822025234774257463760372,139265806535462756201416628207137410348422340614727421017667232183159123791867086607947263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 156589624125317839210591095277271306381971131290865935985745827446168056264844752882024604816171510677080542044867981364887127328373995163459635517452788605968577772054445295953135839318854915644912083591870058777673610391334438396369507254587978456994479892286410693336248926652835883412784014118888836570990906194824230522592571712505851170425622926162976076306216536594419436174493750437524195194266901619502617600648210334035887585763531137979951251368172121119777828305794927314162172935259700914311976807083828516695900718055333098508104114565595801083145686490499374828038759457804284830452738965599007641666878783039935477212964228295558251009120416036970380920110955106992501807266308235046451062303471561151134771909746059592176076413886782142730722250142418345629265202510967974139764679636846243855281388893791805217986654918481567913905666615907243192090479000055174443280836155166336128075337971767615726783754845775996166445701658491751101705593763211608660269607121923708501680890613343584557094883961653558378802086718352194255822922513893877615201460957590825677293378429552654053859845586554145721949142477286256475293189377013771895398371202197002973699686477463154282750105944454159879345505791847345439263129221760330619939309220176584146838974389283899244249812268791209840195207287689811611739390378967449774267441997595440321889246520431968923251536081621804645744192948540400073099842707566093690289531152073946910978403646396439727750589433122332202400056174850157430070930672630069063410046481126528324345086796089923250077707241036661973006106733351228657338975859518037491130762350626263604304761845969592929635449992237527293982417414541821545391025943407530632539358092004658738004823779285030847027084505198982041155241018372366350612913151482121958181619832655059701250300245897582621027231686186400213434780447609372294778096042541669465136120775128590457917063485549427917909364687191744161847038912294417314090728070745410749214670447771490876098729143518783035739637510582719078375967030585884485679152659648070576655624327200635334768687498201848731155399860657459977319332596626215931645963390756660566826206500969912088892832432993338238118457183168820906646729226786679359055519067410215018647867984221916598634051582075969287313171465660035982122494334939491792634533998843083119994647784635968111211383872479312747916507312589180356872445838833999992303466208173542404000660347399133676561419496679961796041431056710930538245114386924148915230433275657745172003184002299745727554936093276494838927841998733900568932449738324676106965850383263287648661109812200691978934691714063396235019622635421245733712668454512782626653658477247690033670938728441492883866821453594935945624547211034764051649602178997796612570088396913061702802072024878568866373465016469277485957863051078875666638236199252226502439810495448772916102737005135588206940179529045636377636956702249178562299518)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302376029812648317969005134063485053373508160441680303759,3723878398533818590357076350609,20284826335851861729320266833139349,2515784337298918702813908309654,3050430544645670673623737472664,32616690140372225660572,37192960029470452225694,35422018535405181605536,3050406367162404153155515979426,290177470917781278524708517,33945143977044304172714,326708294928299440483630191592222973531819,3927605124642084527,281713662015006717988837041,33649113238778796218034,37340443892473248224947,310728324407598009252058805,37634745028553745962678,276876482798848542256010935,151133585935835589569189561,459410555597586292834473658,372357417537512892522469051,513811036672437910421018302,233347625940143951204357823,264782796915679820830971584,454574999820965605759784641,251485055405562098671163074,2486073775323033812326495164099,1238086335987229865071686883012,1257893376615922043660958734025,3050430545678742395942117086922,148889763337483618511541374335103014605,3783298311641415384663353431758,2268167311384726566704895465167,3723878398533908750318340183761,10304702164989707639656968252462802,10385792185696870026159227760056019,33832327020622881016240913838642900,10385831800987052239343518724789974,20284846158609854566378692655388375,10385792185695836269885367168308953,93181791801851533230707890896156936105187095877339,85077488393296385530404268844738582239,28042347963452552648420,2515784337299044816811841296103,297424236695074984881854186,2476177510334213606610425714412,2416740668871193653455987447535,148891142481907081130438997451664791285,308304569071606643158718198,268410017024282097609381625,3783299521305050719057461843707,1911606725719918924455430035197,3763492480381246611295070230273,37634727007558166058757,36601799341020408354567,37487243104964090763024,275668146464145609403307795,163512407106055497606972960848680130324,20203696714369596246749858442811159,165508845664166818332801149649414002459,3050424501049698372592063321885,279811905220486822755186775288039216930,1388518230497150404074282573836340148836131,3842681952546502449131768649509,11374686884430817906574604009720086525067138860,2525699947904559663630645040941,162184639830051325739460424228714714926,148891548189517856869650852836988163887,34683914569881133913905,3050356800613450073412544403250,295010370147117773816502068,4129870738606141918798341379893,270822703088643395168540470,84415795567535306647334745246839347002,297424236767143569740568379,233349692191672781339006782,2436499347153718307328715691839,1219639801461725568618362338677072339277632,4040907103255643448901519152962,3922064859484246942511203227459,3852740217284265647116852270916,4050810622093069914147356022597,33103111012842330805586381530142535,18243686632785183631301331182840001929073071944,31886166436622197328287637802227529,1219642459917756752531955574270348377593674,1219642460404594018650067730360819909859149,9991414486126762988577899677854356640821876558,308312980876996044913448785,9991392703402495216107856816504548772945270610,297423351251339651318585174,233349840089919732853708631,297429254335577019732662104,2466273990020326920764349257561,32616690140372225726298,1822468994720084232015351912284,32210684955213952749725834528626528,1312277697746221803431768597129181189379938,33103111012843806617198461245134710,37635645818847963879291,36601366995456180787085,304674101200849984653268884,169496042794412135451975578510227937179,85080734143402544896157597950016788385,10385831793732464303987615941826466,15659882301934312215355111972313015,502931884887518183662229434,30830530399284500387288126004828091,20203617472908306842134669341759422,23041619587989897652028568477505471,696981372966463282975253967034955984934848,1604554069186609381551642417089,9991392705396337180066201741695275783457740740,1350403942564537838235371818403174439131079,162183666145628870042725544627421124553,84046336040184457571495168404220382091097624549324,295009337021345646195939277,233350430385732287898359760,35126762546024131368913,28337225650434301663186,37340155633507915405267,27747164064665387046869,36601799376204780443606,28485069849815329576919,36750166096499361028056,372356974671531139325007833,308303093242002159461668826,20203617472908307652782596899739611,154208622669629719811162433307982960604,162184477521242387992888737862333241309,169496042943008461643355336139082831838,3169280050826692272139925952479,152879394663942489155251978155487926240,10142205125085246017967721440155617,10304662541229516724192953669785570,8276074915343750101992632363325411,1355837829207692684450948514249036063053797,85080409446521439331226377345578440678,85080734143377149040987331453011138535,71786750255154611560057517348058437608,165507060623906447930478862236442957803,10385435594884369820824174739757037,10385792168765562006875540051236847,670513207203207272049334460317470664167842678764148722,83680960505623833050060566899057293238419839784947,10884026937243897532069148304969246812118620150,307100217071628213858342903,270824178756111695747913721,31288488529444641347579,165507060425827577097703070830127224829,308312391463996776758843390,210375525024800368884127743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1059229798939088443781960112575469044836532018242960738087330509113401794496216730306240275892684518151647269449286090387463596454782848572797846434138721328018642226491982316048361547183382332832308024675824212121657205491491747133899206240348901210144367497127158030178249518855697037572894236304521695048885067762387380216976709546094627613831036659624603355776764895062441991266880723797546469697775886073911471998929193187670808493248736479553606595333382859190008944900336641837070319972927347126710265368744339095105260782421022078242830810209847996935970854239993588559140249839232680856983098740860212801492687969543204410063770112875798754577600851240601692124434485345672171057251187610617471336827795589592805575823391390536951684649691669397219599495258817316690736700351880030328680441123499902255138510439034790609035499078047816992786764537450739838032913509475461181050791206679206217625908236309600544855478860163092051077225242971151633983527509902107412227742138732831655871076046481229302762778665568103526173221749123967982287901589768134570119562090134615882218918388100810279473413505303790202506086501344644985394347888546428207318937892552976233320002060923116184305188238943416347471158240105549043147604663676186796632393863095310196119469574971600337027807331347504105213951699084337968809040963268695802961189651416342492458504029908445382007323278230721641162736074964079864749031187185891633959756971407309230973972032773201388420126465112904018271028025036319076877124798741330964561809456025227468324442006993801852686529914174445606032590194770177377632105917010201409993191089120894041834190539387173682320426821308531912806262549438425787004289338303336621990495673478927871371298001501288936925352604631491421529752651726387762691518409382395154330758992243407743656546007044590421893472412283396422355315227889992161858021670095547177033601014638997085654618263502804185373210711971338513919682346722183620672536116864719293774122731638521707125686476964600523778461103854913913106575289839732723847316799295818714497424800192048570130187560147405860892846587065402486043554440440833629329236621309047082460724901479548026538473066473084267209465620503510294807266793830205993906039521349045569249078095604210089025188021346522150778803197969539642334222362683949009614209242566044161757019907923802566596647943394760999341323936453091928792534381497872942816270794461819480632885451366527805393338299397046208880935500776507266910944845331628897371888293417766505532661961921002085871321396154732196009876353647403520287883236718279391698715041519211885787758278512699207830623601233483887979836487615207245452765418552787056372771091015402573675525750842881219528043296961416619987610020812826011186887981653941672455405550317714532068626280868782878963781463801216168863531462121414299288403026475922493135762433326528199188064775763848006802938072484471741085063217282357082010386909497726326362587217322801901346249764498149829249451032380138960860833887335740161002941407561560470645520761866196950361934975653519393586522141430317213551019816327254753631232094610227050111881174341115551533944661825095567409135828662988295530463307982767820411235001849279339224617131081500975319323369545184650395402117797445953931084944156022303725080818671138268531517555052533766896298593081509131782714173844342339630172832852410155172920076125152981635340602185812397879061559067433104201710389282640197144533410582603925268158098822250451796082411966739148080561132186312442726909111378818250702368240752553264378346333451925075369764768056070542858937703331609202496250101301102904505)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [270824177747237209496000512,301051014171944261736044546,110348280337824833009084591246181799307020939499525,1350391977564850358819770592486573798496265,29856974740725743986942751649830922,696982703330828668123036808334367241246732,270821817014423907131365389,75531580927359107111470339749834530282552173145838664204556302,85080409486188720408187519901994620947,3723878398533872721526152501269,1911609144309572031849968474136,10214961015172395257287711134606906556708558876,9991735757215710572579885560824861949812545572,2515784337299044803604279990310,304684285605361614123309100,295005647204103772118816813,10884026937243897532080031589239174628882159665,164843095772086630362388716330688976946,259947093583189105867462713,166173459780896683451999504693614680122,222469359995307095705196603,6253291268232508172060714952493857343538343618070367443013,35130401237668093882621646827690054,1372184672503469469728330842995368071174357,6302331123711689275591619507467112025743212277939729504578,15416493386689754300513593473177925,275658111003032741124413767,28337225564670246951246,24340010752750362258767647353641296,6302292199173028295689462031169946211487047787925852297667,257528946796050267701942725,270827720530973847981824455,2525695110135119783458046679496,422944692769391782117409243345725001771516143093302336580601944564,11107056167300524226391893820147528080099908088,28383337868228401148776656920757892360670202796062102803690309914381949439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 40138980684633783048682003212298614581743412563654995217966581713018209127114609449546368726082355720811932634030167210581870154097050003065741868552224055565033692479288056074232138560970906659090585597960024777796870269854549016849559838111008776636488476179310410093884372571090840187467427670922597457760260229827432210257601271976054277675256715649918020896786431567018489099988495585767991760511932975769351700718572892547844704639729802464578205891854565690884349767666045029441302698737203250221273371142326064247601538847218932947918312430340817554693300320028659516176234306179855905347543134425620271029342019366568705648723781710882021021333411246023050133382947022642087910764538821691884667654553055410216574610146013171577663674670447798881144469662037006364408552920749731450327363406518257327635339708215674287837365449002491517320689021812477624024337218011597063263994693375607006261430607185827647924620833260919936994015915311542239057524262551688396505766238414444091106588875442252482708779694225975245577423092745547497663524540382282158701885834565576599099867040432019116393694475461967170397288542687212553714081324637163129391719986023413931528394608981628358566117198420397385019862664001149197392323703064884436734429609417565828020852628075032444813451918172937056199862702497094545250032255593541013499468965876365751184421200214932464376776576190604926601664594355882440447855587003923842956663562681204512247723540085253243183246292018186335356268439694634636308775775173843631134472074482277820301770594047593593417492218800038791106074464840942940791126934295403418451685287047079626105645311750151406386392945622826856524622037569648896440932750753383059445660052932853067222653696672092492146823461489408317664593589446577033378445471028321608473386442601713398797831394238005239635192532136748791319046217551209543511356516712774823650540615391691019729781907974153295824426198603757254950545836816767161876517313736386553367706818988132232329715115016572432353670977063969900926994988122459107677117651830554445745069290134096155868325366062381433542711533136276829366898586365060461613815966953015934226961339992150481924235920106698589916172627573732302515005119074093287568674232690131940087183963221991696221053863965652975542455103072552066256467040550963750837680538005830852670350624380848302253934912086649170817123148312163050646798407382857020101621332118481853482367173064799207775156288756209920763120236481279199568194682389334133793086950762509043053736480369688575521668481121238275374506632461610278689742037867261124228465149534410624030405178653958841818691736455739956908922281192700174797185844735315506423239495538320172411871485974231861350269756120915044526466705545813494631860407670131009683517740809079129930988538257918781610416240000055153892148548721529272642889721070247449329442045169760957099328563187729592709987182670823732324657817412802521687199488647374002841650275150370964414)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [19797929666752245684287226529290771,2416739461273719729719708129812,304677643768475413676464665,3783299521305122776650426030619,5709682303027043301730011855023843929941482014,93911471950605933303973954702871159336418191776335,1388519555343670300890445727959153225669203,2139382854588531024339027532372,2297893587181972508024955378264,4558181610442857050,17039446328262478748656704012184616183400798818,5709671410667825758235521492866316734339258980,3723878398533872699523302988389,167502525319324692124102191981284432489,297423793991242609478179435,2525699947904433569438148827756,6253330185464374719851721525252409845453057590394205772401,308310325320554328553396860,85080409535653122159773757138315385469,32026880723170248694404,31140950614475461433989,20690147664607154918396022307560071,10385435594884369820824174471322248,169497016033159251158911066434086279821,2069065681615862216261681366424219862047374,10385792165138046678268707366705808,164842446061467382567094106761662470824,2466271569954772120498770582185,168167626144572493417363002993234942635,6302385000509162933720512789360298515814258588621949278893,308304569089632041884654254,279289906697023172663286448,279290349526967332749220529,2287946543324916370087401495223,3723878399419406447471489751736,166173459780907564964967657078699662013,2268149173217463502580470618821,305892915628477941418531534,1911609144309554017451727428303,33832327020622881016240913838119634,19960000754931576289883107172817622,10437995696396116156355597898018304840124340962,769334107221182602192982971792071771483561041595898701,33502710378242754943822,3060342538362442688308166007631,1388511582571873732433523913906373094546256,37634745028553745439569,304677644146900954252745557,30107896884559181421398,304684728561435147316403031,34535439787401395215192,275661653156333624854223705,290170534095339424681728858,166172485690399667443894345171471866716,494483718517220448504257376,1372184672503439754331684571270876461701986,35422018535405177445224,3931968378322015716519266917225,34978161645170424453994,34977837320018503048043,19797741476888418943878138688871276,1306838495002627783660961901197088123165549,15416493386689754300491601089567598,152879394663942493582524599041308760953,3763492480381300654498920668026,15659694097567212688447393966234496,18174049280013524910199632086309764,473931979691994501288827781,479976608790067647162358662,493274792877886163195927431,478767683042510613099453320,3892354301345483072300735437707,18174088894095372410236381601864588,148883353224433887244878010851344948110,18174088901349813023955638622100367,148883677812319442459611589875015785360,148883353254144447744212604359740103570,117295497826632614929014035418172553484089854925717,34535439787402737392535,28337333772007582899099,2495977296375096620244014635932,3922064860517498811016921127842,75109576449606548619027552336482540455,30586943388243852857990029369285544,5675491713105292240445770251575199599501003266284243087656995529726891,85080409535653122159773765935213779884,81851050350684299706368176701489917945588503681968,37340443892466804988852,9991430827656635594325974257597646646652214198,270827720639192190902377399,3464721777316361571234412472192642733420167727333474798775791772113851,1399389981974309174273473845499899944115146,278085998932265922842336203,278085998932265919084239820,278085998932265927137303501,37634672962161467300815,276876482852898336198138832,301058836402119036642302929,10385792173607021534202577307343826,34156647478486546852598143961930707,1383075704683111317761767409239613202504660,9991425383138764978190279905722329986252446677,164842852383184686497463024529152023511,1350403942564537838235371602210602991918040,77100497796108037216498384104569215961,85080734004695224972493117330371517402,11330085398021927395750488196834879748116061147,168166327713786392679983757371591007196,10973240797101630611707111811769702385456683997,137394892387804252629210441093038106893413123922910,301058836456188620181380063,310730536251288860942670818,18199477147675789149066196204565298098476063717,60667403964079707679295537217209744470990774363281471981984742,84415876746694950044855696171990293479,1219656417623127742301928944805168282573800,152879394535203983199877190949582937067,960884718195796166881855937786662156997187983644072959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 43083750424476006561357430227603894418982381637815221692942603515382311881982747319968892884503603809487803712022743745355746319264855955871555198271262539174243917101562874912886898317848266310693390112358516683152643229823379273309457297398053319484662589212767321693604630074331068568870300298064544285571845893851894563211254723864832217743501219529883171105911515862516668637467730025680582428031833423202670941091465802874788453744997570389694640941543228123580209666539121330361661101636964548816178346566767759075345882875933641250260427449529625186564580400066725567358742062803008495065766040303584947530379123123814471490783431563611459027777629044324044213610156979095818753708722620415607298253500768022223122722478103571443421199112190527585998180300781017927967842027181786824595275430959011433680684536142841746768091973243725169048680207131091938790427050171704984212932175868851192030671702632708073205218474874966114409400084435286364469793442959084700378770009109754482963697276382208228955516510646145156338128441556795936954789428055896765356047207315112760493948042650637453179698928511185321223176437314129813981403830389431764206970380066388935962479332717360046787232370805366512538343468149055788067930213787194164775212762542180054195652467829560208914671768240052594050314264704463924283406448854848646757567064279228531967973957317556386537568955033578753779472202240539294110616487838845401505657286375317590603446094820302457796963124558455493935149838164729582426599055062956546544321580330070495546261144721648775418346024259140950989708608361031090198874510872160936485071839628507533950862702334705561305023974325504316945161645439119114127202588518637500867728488015071028886090220978220071886169032329310098419721744180805334886358073276718092247741489830461620588674390085936448899789095011917243578749898857492212367682085461001096560748431702132742732117581004774011590026531320643483682280644493799644743695546647924612233965315824733841591573434489343777233770450105841193889253921525599408848268939804921785669567111938570470651084181653958196863506854335924437478674635462653405119934061115460014698258630943345233436704109640334093907170357988892024938208016128209646404509314089837428532141355327336177686056609189893887410649855369448747845666459934281813388091017280977392347896016339316674395841634094078948209839141480165661549198259551272299376138519622368539706454219965948653674250173436968107527201378124972671786394006396151954100438906495743636826856873888593607016090781919383383525579481509627645396897106454508292292449921430823571497261196149967582005167901067578439595456565283449501080218028884936557918937003076019056125896616289406151616504884786380255482526216066103266779990073512566981887664239715627939194361885847337171488689280270841752859938099414703579422604914682704504488733523831072262418139673283133628704653439105137528114011477093781775926211041454589035338081481044239868544367762274192738993580760252241125864431712915199377277602539216046313937941703172999777670994144771679111413654553429093339606723412957937076436749431489487238735435965098536482005606237814889790646395259183594987723328275725429446148398862420029204720443154919095604614363760237782808297735067417718433228118608376478295143279854838826085039064434590635866937735998739714377383431252257664000722568457123927083947538633593836898347475445160028284537185729286355825466916075550407382013081986026047208)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3783299521305122719464814517250,305895129976414305964137475,20284737160649179937807856760134661,270822407724565425111735308,270822407868786183215553549,33946044791536365870096,36454801954769975909395,34536340610692238285849,2218646080084139323429351332896,305893211515054832913226786,85080896392775852466333774888106892327,137391145339932530054314701869792332393646353685545,2505873561215982576619159034924,162184964378319173657995175469142514741,301056917940785956435008567,25680894418056071519289,301056475128840785321008186,301056917850691961575447612,32174923050122514111552,37192094951266923748418,33060583054991453854787,9168649468946111891971136759831620,1241477694046077295467733743464463631457350,1372170049047750791884204135826368354393162,32470161148235592408140,297423793991242603572075603,270830819764247585304353879,302259940063625287484906585,670523804472805783194568103538605407810261024521362526,30586745259802043801457001245645920,11151712112846476792593413095096084874974010465,20690216989249354899680421005204604,19960040339997728289533482445872254,1399409922909314256465945662142681466838147,277162211427961561520933230434925321376,18743095767405553096919518754413731,148890412166589200519432618232817654957,2060180081139954184440602860719,2109704938332592719011907378352,2218648496459570586449060306100,85080896432389933723465926091082079429,264782796915679820830579911,84416120056309486946716135049552239824,20284826335856732030056890752539863,1388517565883211935151508540808385117560028,9991414494103023389288190496353792325464136933,275661653156300639505390822,2505861466644367417996347448556,310731423892980938812464365,310731423965091317998460142,310731423965038532850392303,2515783127635229325220782284016,304684285785468187633425649,2515783127635121128878562614514,2515783127044825318519856962803,2367224277701481612386088525044,310731128745075759459638517,270830230225145308426280182,232139881090439204602027255,299847992139194518105267448,288966330534105872612728057,34979134528229899410682,20203696699860567391509100359097595,169495961664773720845293882708874763516,2515783128077842986647591853309,1263255766827695813455123735332400299154686,1388500946232839143442793576127651352943871,11330030948852777501975431098997302541732027649,2495973667679122206547114368258,1399409924938080157815483147394946203950339,92816460988564684419770935255932333031529246629124,2367224278144203470155117763845,4129911850349087022102288145670,2278080503696096644423360716113,93912854798258063822936954617290533746514001829222,2307798319964931036060517932391,2367219441555481296100360461674,249919852403992775761147759165726039404,117295497826632615821440057978846052137768911510894,36750094003724708781423,297423794045288006177463664,148889763337484828175392929877219876212,29856974740725743968921741038099829,1355837164593457107506502449154634235780470,169496854308734180184722846211938196855,2079954714274128687559286910703887532924280,90623361077012246438267976423028110691477413174650,14318298074540114265726193020344982571427601789,1339500285964151280646942970601408136486273,1219700288800460900145262386216334011669890,9991784763194027127839955893184083771923012995,5983533138731650150976999916610035439428366147864883109261,9168649464109965747533065617317262,1388518230497120693512306707070204016336272,165507547560234365110072369459382721939,3464772801015628692994446197404486660264021711248843603218502706961876,165507466381065050747959701753490841058,769334107622568768585651175982654881082756445991509496,6253330186560590183498464512546476750061347802511410470399]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 644431774062941612723711425466194287369159531077748428439825413045252182008357232833309363659202259073039716971762215467717668622620224308208571276018553720216355816225220268098301848429994021213906832528267069143569746401429714044170138546263652886181877265422714053095474601820200051369794781862532601722345225274517526449889013691910482171661444870036442301433091310512297430145327653977468373861242073338559972824814049473679724252184467944023290476500884624090736416712639978390154913292392235540980728022781608909789729099631311740448941953773309081815041945755997532653322140277177798966484603268624798725960953511360296860411962364300660590395435897490682580071806523873744165683395775933498702944500131851594061091684596250937756800827054975506324177896925874574315106623412035868097207716386292395326773006316013176410733723535525951367595429490206561812444812402854081268227802898240949918635400417911909727055645076788082285554541524538346287283255087566552142331152622597173809823402595364787064765752678127246864108316444153960511133638914798636895158544692549069105477192634492995025475779574290169682877311910234358550314119016494209117694173287922634666963279652211942872365086795982454227061556571273717379648257439538101562325160690450057897440773356813817132850013815788140184247242318441900502117208180502334272247543833755147468482160133068647406471857759894276014691970489096127799538168067523412550521787804004927959396087754072817478320526706200304453905815450871881958214648949258920349424993933513409021800184581776016018559000765718218116703607122525916799997106299722818876878488658301190248980363480711204644669597172428262587835337683495262475356707734049398699920297580654897399782498501318714938516870048962569913095196712065314848421479822163313207734466486654161667395787671862134070112156761928732262780875033265724711016179226767553840816907579819482066575945055967443917197285557150661948201262111508030091825878607575276687556884950134677471509214392913406557629032285132751001394553684138655999525622383835780992783897483560011077003611880662125958722892416021918331433712752406343345569476662194229162091422688337569201605590887810838907813698967681436594522407442751778407630857092949289755846838406688822289288562937803818106189528512772381196301608724474257742514071641265616144489939658258563301163559933797093152217178076038543866471597174635350092349907419435046895348933047005900689045669329815225872282921209164046495514061953748043994403412350704475269358328814081547316535596438463788319875450673903168627615969643793668135638026294701714307162836743214208960948829821319408888160689449287319839247341083561406235936195339206127400106716964501483105706423331503135928106950456700677702806198905230532140964933077340008016685655775329911450247803357058674154661637667218965378808156488212881915598811808375495725898691179858490666798462480045456648855833829822878104688599882411789544882562141853261198374978991434852212222008207989940766127505076947232300461369994743749464145512294354895379314243808069018651441603122626715524703303275559074261457557151521441307086741983010996450437037534701048821299912809301250256225460651402317888720488170325918234932624550983881223449278252174514255044109565483806865595340786987944570179503122328534176382593910427546754603941610716145065928692573852719246894388244374)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93912854934395601633990599092258616945773125213914,17850659869129711178021373298777943,93912854798274014883642611753734899227174018391962,1372130168962691717502977802244880023625683,51629137942134380314239982483863531556908553601371573182701558,422945898021964843899629345840535780065162020972093790500370685951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2182679896173753652408539513742562575064827611191478144690706477166601468187691883064009681646045711511796349255282035888923252303755821866155529322330421823206417831677939572608817369986265195415342833350310899677054345341018814779175311559993135864438412486261486105244124997009572398095040057839218089871632313692521703805196282951121425620757367509503690149359604833903833250400686674944134793501575861911362415619195436596131171862587042880104368244204082849480301565764994471079769256180433423808529543767776352327388405414580780011386029921125043441675555929176586157885808764208678261681136713825276485792845331985776230106721490071159668496694343406834584760406623436559867421854817552221648430144604416385860265930241539259360232064626055868638763647905625335024316128167271938650393139886849238067097003925070574936479624988997908065748447638224918414828414495881495998071121174771361075439017446711360451651199326400630430293791235629561994614340142830004459888072066631865174684846343733256671410655437090718425797801463059276934539773895549481235429598024826638131371790281717491460745775907458163884055495405309952792413254509831612556095629923052897314142011045231997220504943995601668679153430835488505512458745820108044185740496759346217164391480728399875185286108791668519698282248570349812572057496282086045047816493006106675927343857142053421035401070280772006420237342885890690749263888982802151626976152108856277590415201962198926515143475695999794438927719613965318936426813859707922573931536026532540988785355554515336742170346292487801311891305309950968320170168543463939083608831034932964249998354913842082217032711513357283890695676596056761509037214968811090368688629049098674520306861206626138590746471448302381598199177429412758916601451699484522757115369320420846083623682714662334998851845765188828351661923735790240848785418385572007428103510402036819816123410481526409914085742844023299279018416837066165760664941879168713564693118448194570791915920995525665348903284696172921474545517407875951932460566771466978440770420400129599588701118478551313868574428797382152167962192658385869032588434355244613728220733058729007971326126587083900461536918443532174775567915730958389489250131491034694120459411831713294247361256770478187314340480411672515374598049718075727764465632466485337488126499108119826194704589991360325984039620182238502745620797376734391913151302332757783669539577414515388816939351569167239066691920831364105343295297213018765251494631746820651529123597640722395243377189372055261971268624814012003913906557059426835557283931997870104550676277160071662353737589878177174911609317147563437868187676201842746219481069784729431659043892032241017366829049131132429416153105638147803718478101295152063373999561971403023294810685353286919031801939113110252293189071181883276542848)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6302385000509653517445779396843910636683312046637084745741,696978712644440504751394697443645699268639,93912854798274679497640504211671351130704158564453,93912854907173012280315522015188648351231668298109,93912854798258063822907236802792766932141374611920,28383418782628418315922148947237933059015051168323831807801955356526420439,93912854798258063823035989820433364168505931768288,92085665562927095100882455875772325805735640441317,28383418785919829116035757875387616538240893903531441143617385604851343871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 23473777788794722665534278078458238473057476679380012013970669569904450924991041153254324265128405429565511233408143123579929330691123312068960645314930214173657419140829001008300811700929533909135327241537540079245307561092477116742378236449605537255742189744031557073703224951953503295302173748388430851472541979132630352833675488205943409271721999779611203692507922472310593537957073056080517650468960932930346203379122710719069849406125881485408243317038303441698670541809625612170227144563926664627917044354850912084152089864796971590854718073126440351282891305216081794546111633877700491450221920681910050031615955534755735292168125277284795358413789556583617029335976488672642635451533705411665733170011272444108430157037519864228435196140827411990814991748693565364921539938998706330104129057301064846186215561548802691533666073718321794869798851257753907137212514770431649237033539741817584136883856200392781998658982233395574829705775499618952643594128123149834239196779368898862931139898828333561025889508604036874037350766236021715277044814836214694806217339068082250935460337911197230751744226346412613884963038237089915186296856699859197109601396019019243998896086627732345887862776920575517960118942337003125905007682416770155549243047714402101880610881336662888882353940642400955116929273535813483838704982230497991593395875355210008811238296643787679164254126876766507387464989226721760707771829147674593697450610698456596780703043540125879510252252317100868716291881302471043981195453810335185406320257818059571548983974250061447798421610954749274819943829108368226672164706103898554545757281326477096329969602066996858431207975695003748457180257579693913825342807017180055398853910206674927006833895032454092658464436757629522445362970631011070510957863452140690553541738729779465667017936882489308052998995515148907964760300962802980555528890740524276248851799945473213307936511158128432549333112092633356187133471306560682463470009689714871433856093767520385724943052913161858681523407259359046652939549081698325639918398876958151921074850462426020983710833352345614515524258243715166690805527235288811815042564637518366949094664471668108062325143973782420678296494436219075064494342147894266550760137738042783262699670416321841199507894145393423411966659254505094569876202740243049736215316685038464060294396224118725295171326440775367622258770599751025746256959371265103293864710253362876746112667811128801393214517318635492971100198913567985723775895368005362782192466607769187281964517392482973557723826255521106886259730231752799140476101201063731981830296704679841603575575963706983332206008981893550936332926619152017755580415460885295101020257441141550996682469271850140360410385022572339189763757764332350544044683315009286986924325557470336849984297270413431417287239724384398641963445897902479093620112261081)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11463802728345450813023429425002761593539699273,165507466381037244421000818565120533239,11463802728345450813007710880032131035975557906,1350395305665283495510594019418558080525078,10259562489618963952979018711408003514136273704,148889763198806523947300785467272733507,2505861470333932431912945591116,25680462072491843953487,1219700287826726941953368910035745538220880,49820793185950045498406238728193544294253886742899843072795476,2505861467382237180944729514844,422945496140301274480764499766906446994785926119881197825551672163,299846662153944836856619895,168167139396458611939515873552445219704,6302292201365459288324473776452589392923139540363270071179,1219655089612185472322857329147210707542937,148889763337488455100515798346967819162,11463802731668845588470693794219640653713154971,769333375935118804795905743739413326961340247686161366,769333375756511393386040430430787236536270207069889499,467374923368106820592224545580865454232081831813219687718338864106,696982703249649497591926591853854290748395,1904750940584034252052861579587693027195860002647071321444187898082152655096816639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 822317940767734940355562842072975920084448007413229681726834242123224269304822489178800644648969768255454627364901054548563348415889569658778761606206893554584883154617742834964120553322116714028370653770286397247206552871409202490066556769620385620591113787250569996858681824355162334187996343496774646444771842688973254521413254477445970177781650267692801236921397861946757594513417579150178419210171966098040906132298422401344137058345204215094368931272581596310820829226105666774014072269208906112095034548749507865965261090077004158962267827816899591616843483959870099514903826236840311170621631235007340236229033060427812481331871086184621123572948028012737973716672197303881782412613663489998218143784016860013283888293358080041760874805537341445174266652203432797866304307634118800031560399389640363998331032139146808683366954779745159454312156995692688641926800658848069576564605945634257763345152743193824153403528729960376599806065909123982143487513649745984290853745380256143906171075097190441764867315285051326132804802630215830673512665222080128014041688135984998669679276356843046048392926202482074815988990075687577267344944052467024771012134342375981019192842002079382440435610778742304554692106866943178827025002027431698888692968678794014277056094728034787570673737792784226889781248918381950269505506025853848577454077123215229211253863518646473299099906566195809616099111279271901441413184145910316920891550109200571554827487618445073068326943877500857323323956664009542880055963015320460291885149752796611057337083052240124082087097802914727739482067349439042731486600058814583727382302941639450338336197139293809457566300650194577486783815483765684813955116993223389142714142770344003642157152506253325088382259519647137411710164632812862171533593167717007890562530382846247493153756399174881104788551339569682035120443950038158387833605540708911604477276521880020066113255210526166382955075781411395659164589493953828951294919399912630220127768177712033109272044147743935482640672461754196893543519851605500047997612754533338214997435703318876923545662764703373493905686413338922847432246784561835855396663852187660089076340101974602224133022217715177878872651040340772654040660173696665580688496978385272666374531490591889926933207468250942001679329629296245862395232505623628060122472986230351243703735229393576195039113030552293140068141020123165464193317146134812451494373944431373161886649729967339334696542383621528008392773639766427885851631024851527931422952260892621444226558510938201933438595299785581449879278172577325167277462048829772577426570530336797906278705937448305269813218606595306923301428482131762806572208049049701278966967959155247915359906711924269779373450260384357730101152116119722728409512836262328916078341448998177880259459642339590344128681959878028894169900926134164218928459152258200844604255600676413367658236175100443496)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11463802728345450842770258142440327066359866494,769322779602031801957272577190094809147165393055818880,93911471950605933060466233485563747924902984197250,51628549445876427985135038186190658331275945182871311995020420,769322779602031801957272577196139438245238538929349766,11463802728345450813007710879906019249144931463,769322779735836273148456316045353747881128707965232265,19311161739786691305044111369708703,93911472081277022604717267232507042461066089374881,148889763337488455100515749968456197282,20528116175999315512684530439201957,10304662541236600490123030164841638,10304702155310773802318553034826919,2367224277701481509031995516073,2367219441111858615051764114602,310731128745075742011335851,1257898212319074416781253977261,769322778219363803629959883734523872046826702836769968,769322778219363803629959883734528595007795720021779633,769322778219363803628823900390933378608310481236501682,769322778219363803628823900390933378572255299160024243,769322778219363803628823900435664371911901102823941300,76737593905565958685408027206408048720002638164501137462830262,628634369274396333550862558874895465498907765416428470127969084599,628634369274396333550862558874895465449369610777986305719711212728,422939670082563667266200682393529682543339270343718036583669343424,282921702336853810235843777,2297839181092961383601331020995,3464721777316361562244715722531630187674169731657457592715731467543756,20203548142216017778746079478555854,2085399228412830994331794122781898568410322,11463802731668845588470693794219640653713155283,28485069869609223136468,422944090069443703464182299721040037326326125774787350466099848467,51628377704606376474870743937654163612709060571398121469683141,51628377704606376430220252879188285736122577790573806739170802,1047162329672126101322891309098577211051959656510726681144818181440078938108356004332709520895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2614338212695507802475885871971040816249719563855400920411372077346113002461969173543018913768337289570684235606009279539693222921968010990041045711648092046910358625703372177941354100174329008624107911023272909379003318663641196265211075648139085785134225679767948413250761337500510227453114696315847957589615965875670579645199236955872280389504960177082972135560907427649074161979265798119056188814662062653955503889500796333890202504725361181132386148771270864846696809395740955869042904872297102229404398861617598323988980497783113564353375708979096665670013397214658290163608418851253295979342359964846728879958352242170113211008890581887664758174079097018309257565567430175926120773171230828486865081024042200966782728544044809151540199105840213871307881303751397825951705291396612842715805737966542570726423789520976479197893131107398361016627197792060960031653252807730277260213670647466445400745524128345557789702980626373175082749204076536353571394255826731653924374671946353222241713055913337197368734952145346095068594333097910538997863082749871657000101093664872921563659108108873738283261207075440637684690876423329444639178723296040580389811125094836610827978919248618161997865686150907132720871424104372440061656178007693226828355418499174388409953712767606622556213643359519413281295160759099681274746215775913132365703863919196842089981296121041413588661248151920296843832455509448693385519622785793699001881936188314991547536426013868867043340009914736520346652266974237238714582103650674569331839463691197194022320748234464282526317279428829364781339686428315425392409301842526914820565393753356475768079681595343060278008354549850599993652790939516521919063269439386798934696524494332132449862258225104024728095636198722100152436765725760596485326858301333405683755152911691023690012775468360224095484920796667049384615208014898891267311367131261161297450465118354516496164338668960436234036913331415233453722469340736468804830967218707544382271953819301481547778499665041998541608299818621148245120377223649185300920234496539733119152709020482952541975729743802293324945437100570215629626123553077528983180577135938683321724820588541845189653830373816419073168094919438406138842485352153599343956121682003237666083212137425011325328984733507647702227149909025678555482133909484714496834126149299971863614815865231860270373315775534906421188431407924602907388769361453668196841312277477021080220247340738765356919906293841406855186664278707119941299682320432026263142662182404081638076014678545804043412518442621712369421714802466734680284436524681292463227981322424213644096871470813021020845464406115981845820537566845096219847845517694020511780935961151267329938946933623631682475262351528252719268752832127185606669167645433567495844987828518426858571718336983993296234460307763296476683533767167681973454849382551083418881664414127556709663912583268083981900103401175180957209497512184304526783483730992993901710295407592499880870159915176625713258394245050116043457040)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1399389981487481788697230332019777740384072]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 329 s11 9728 (Replay.Compact.unpack 329 9728 73058265187663870203445529158981854415309924331890327935324605990268712923986553026726809445124274662072438269926884160115616034947562823607421413144820119421408936003960348756939134574939653550006649601998903606301128086985969696521498698221596731280150665275051018026570925373740104529283784519057228499356464056186314691228292297382732757283715621302717476668694884476370995240563460112238470892772251389346795299583155608564409007497064840993074353031773292394313212829365872211021561094622828450705565671581035807485865982920318304223081910866547276889547898040938811496088860156870577853468253950436683234468893180191687861938486124799387997016887533760803460386796468655217781458721690940556770936691836321603365265991050410017642499317231271073573592506483297741842002308627034288108737028659650666523750697049443271088331752317531525641176472781047329110297354985075366590477896996918025890817121150696925923803128460072878733134913548383697839617044097662410598068203901037869386897997730411153340725864778718753650244156129476926325717212246354805778119188298724078532752084205729066589770928516281657325332383810106878312722457138752298202463384479066224762821387704532167152441523926860122158346328453262052118434026433446685662025490357291429324390304004372524524878632472389334088039402112895451631842115816085384920415517237803971577669736730043476282540280817074930835565486931944082136370457146107569135264851639106342014247089427013336004710372788159704917258764582275230772821613713886722825031518487209356070645880651732029216498722206321327246085194469976758810217056690630844781948384168957294790083513137385433079986807906233337794698230488264808483262929484646360216824210083828818634617976312751882448386740749918256135517469789980140735494219385502395407009232595270537744)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514501029205691935530629527017671390084642475377621316141056 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10056
  rw [show get s12 10056 = 231584178501592337514501029205691935530629527017671390084642475377621316141056 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337514501029205691935530629527017671390084642475377621316141056 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=96 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514501029205691935530629527017671390084642475377621316141056 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514501029205691935530629527017671390084642475377621316141056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514501029205691935530629527017671390084642475377621316141056 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=96 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
